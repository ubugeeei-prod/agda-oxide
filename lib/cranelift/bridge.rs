//! Cranelift builder commands, not a language runtime. Each call owns a module;
//! no OCaml pointers or symbol tables survive that call.

mod dump;

use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, UserFuncName, Value, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::write::write_function;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::panic::{AssertUnwindSafe, catch_unwind};

const MAX_WORDS: usize = 1_000_000;
const MAX_FUNCTION_PARAMS: usize = 64;
const MAX_BLOCK_PARAMS: usize = 65;
const MAX_UNARY_LOOPS: usize = 8;
const SUB: i64 = 2;
const AND: i64 = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Object,
    Dump,
    Unary,
    UnaryObject,
    UnaryDump,
}

impl Mode {
    fn unary(self) -> bool {
        matches!(self, Self::Unary | Self::UnaryObject | Self::UnaryDump)
    }
}

struct Reader<'a> {
    words: &'a [i64],
    at: usize,
}

impl Reader<'_> {
    fn word(&mut self) -> Result<i64, String> {
        let value = *self
            .words
            .get(self.at)
            .ok_or("truncated Cranelift commands")?;
        self.at += 1;
        Ok(value)
    }

    fn count(&mut self, limit: usize) -> Result<usize, String> {
        let value = usize::try_from(self.word()?).map_err(|_| "negative command index")?;
        if value > limit {
            return Err("Cranelift command index exceeds its limit".into());
        }
        Ok(value)
    }
}

struct Block {
    parameters: Vec<usize>,
    instructions: Vec<Instruction>,
}

enum Instruction {
    Constant(usize, i64),
    Binary(i64, usize, usize, usize),
    Compare(usize, IntCC, usize, usize),
    Select {
        destination: usize,
        condition: usize,
        yes: usize,
        no: usize,
    },
    Call(usize, usize, Vec<usize>),
    // A word at a masked offset from the arena base (decision 1338).
    Load(usize, usize, usize),
    // A word written at a masked offset when the condition is nonzero, or
    // at the reserved scratch word at offset 0 otherwise.
    Store(usize, usize, usize, usize),
    Jump(usize, Vec<usize>),
    Branch(usize, usize, usize),
    Return(usize),
}

struct Function {
    arity: usize,
    values: usize,
    blocks: Vec<Block>,
}

struct Program {
    functions: Vec<Function>,
    entry: usize,
}

impl Block {
    // The reader assigns each value exactly once. Look up only local
    // producers so a similar constant in a dominating block cannot qualify.
    fn producer(&self, value: usize) -> Option<&Instruction> {
        self.instructions.iter().find(|op| match op {
            Instruction::Constant(id, _)
            | Instruction::Binary(_, id, ..)
            | Instruction::Load(id, ..)
            | Instruction::Select {
                destination: id, ..
            }
            | Instruction::Compare(id, ..) => *id == value,
            _ => false,
        })
    }
}

impl Function {
    fn unary_shape(&self) -> bool {
        use Instruction::*;
        if self.values > 2048
            || self
                .blocks
                .iter()
                .any(|block| block.instructions.iter().any(|op| matches!(op, Call(..))))
        {
            return false;
        }
        // The reader requires exactly one terminator, at the end of each block.
        if let [only] = self.blocks.as_slice() {
            return matches!(only.instructions.last(), Some(Return(_)));
        }
        let mut remaining = MAX_UNARY_LOOPS;
        let Some((last, _)) = self.stages(0, None, &mut remaining) else {
            return false;
        };
        last + 1 == self.blocks.len()
            && matches!(self.blocks[last].instructions.last(), Some(Return(_)))
    }

    // Read a sequence from its first jump up to the caller's guard or a
    // final return. Every nested stage consumes one of the same eight slots.
    // Only the outermost entry can introduce a fresh fuel constant.
    fn stages(
        &self,
        mut start: usize,
        mut incoming: Option<usize>,
        remaining: &mut usize,
    ) -> Option<(usize, usize)> {
        use Instruction::*;
        let blocks = &self.blocks;
        loop {
            *remaining = remaining.checked_sub(1)?;
            let id = start + 1;
            let header = blocks.get(id)?;
            let Jump(entry, initial) = blocks[start].instructions.last()? else {
                return None;
            };
            let fuel = *header.parameters.first()?;
            let arity = header.parameters.len();
            if *entry != id || initial.len() != arity {
                return None;
            }
            match incoming {
                None if matches!(
                    blocks[start].producer(initial[0]),
                    Some(Constant(_, 1..=4096))
                ) => {}
                Some(previous) if initial[0] == previous => {}
                _ => return None,
            }
            // A child's success block doubles as the parent's guard.
            // Use the child's final fuel there and on the parent backedge.
            let (guard, left) = if matches!(header.instructions.last(), Some(Jump(..))) {
                self.stages(id, Some(fuel), remaining)?
            } else {
                (id, fuel)
            };
            let exit = guard + 2;
            let done = blocks.get(exit)?;
            if !done.parameters.is_empty() {
                return None;
            }
            Self::backedge(id, arity, guard, &blocks[guard], &blocks[guard + 1], left)?;
            match done.instructions.last()? {
                Return(_) => return Some((exit, left)),
                Branch(_, error, success)
                    if *error == exit + 1
                        && *success == exit + 2
                        && blocks.get(*error)?.parameters.is_empty()
                        && matches!(blocks[*error].instructions.last(), Some(Return(_)))
                        && blocks.get(*success)?.parameters.is_empty() =>
                {
                    start = *success;
                    if !matches!(blocks[start].instructions.last(), Some(Jump(..))) {
                        return Some((start, left));
                    }
                    incoming = Some(left);
                }
                _ => return None,
            }
        }
    }

    fn backedge(
        id: usize,
        arity: usize,
        guard: usize,
        header: &Block,
        body: &Block,
        fuel: usize,
    ) -> Option<()> {
        use Instruction::*;
        let Branch(test, repeat, exit) = header.instructions.last()? else {
            return None;
        };
        let Jump(back, next) = body.instructions.last()? else {
            return None;
        };
        if *back != id
            || *repeat != guard + 1
            || *exit != guard + 2
            || next.len() != arity
            || !body.parameters.is_empty()
        {
            return None;
        }
        // Only keep & (fuel != 0) can reach the backedge. No other
        // argument controls fuel, and the decrement cannot wrap.
        let Binary(AND, _, _, nonzero) = header.producer(*test)? else {
            return None;
        };
        let Compare(_, IntCC::NotEqual, left, zero) = header.producer(*nonzero)? else {
            return None;
        };
        let Binary(SUB, _, old, one) = body.producer(next[0])? else {
            return None;
        };
        (*left == fuel
            && *old == fuel
            && matches!(header.producer(*zero), Some(Constant(_, 0)))
            && matches!(body.producer(*one), Some(Constant(_, 1))))
        .then_some(())
    }
}

impl Program {
    // [arena] is the byte size of the arena a unary entry receives as its
    // second argument, or 0 when it has none.
    fn read(words: &[i64], mode: Mode, arena: usize) -> Result<Self, String> {
        if words.len() > MAX_WORDS {
            return Err("Cranelift command buffer limit exceeded".into());
        }
        let mut r = Reader { words, at: 0 };
        if r.word()? != 1 {
            return Err("unsupported Cranelift command ABI".into());
        }
        let count = r.count(4096)?;
        let entry = r.count(count)?;
        if count == 0 || entry >= count || r.count(MAX_WORDS)? != words.len() {
            return Err("invalid Cranelift module header".into());
        }
        let mut functions = Vec::with_capacity(count);
        for _ in 0..count {
            let arity = r.count(MAX_FUNCTION_PARAMS)?;
            let values = r.count(words.len())?;
            let block_count = r.count(4096)?;
            if block_count == 0 || r.word()? != 0 {
                return Err("invalid Cranelift function header".into());
            }
            let mut blocks = Vec::with_capacity(block_count);
            let mut defined = vec![false; values];
            for _ in 0..block_count {
                let parameter_count = r.count(MAX_BLOCK_PARAMS)?;
                let instruction_count = r.count(words.len())?;
                let mut parameters = Vec::with_capacity(parameter_count);
                for _ in 0..parameter_count {
                    let id = r.count(values)?;
                    define(&mut defined, id)?;
                    parameters.push(id);
                }
                // Do not reserve an untrusted claimed instruction count.
                let mut instructions = Vec::new();
                let mut terminated = false;
                for _ in 0..instruction_count {
                    if terminated {
                        return Err("instruction follows a Cranelift terminator".into());
                    }
                    let opcode = r.word()?;
                    let instruction = match opcode {
                        0..=8 | 12..=17 | 19 => {
                            let destination = r.count(values)?;
                            define(&mut defined, destination)?;
                            match opcode {
                                17 => Instruction::Load(
                                    destination,
                                    r.count(values)?,
                                    r.count(values)?,
                                ),
                                0 => Instruction::Constant(destination, r.word()?),
                                1..=6 | 12..=16 => Instruction::Binary(
                                    opcode,
                                    destination,
                                    r.count(values)?,
                                    r.count(values)?,
                                ),
                                7 => {
                                    let condition = match r.word()? {
                                        0 => IntCC::Equal,
                                        1 => IntCC::NotEqual,
                                        2 => IntCC::SignedLessThan,
                                        3 => IntCC::UnsignedLessThan,
                                        _ => return Err("unknown Cranelift comparison".into()),
                                    };
                                    Instruction::Compare(
                                        destination,
                                        condition,
                                        r.count(values)?,
                                        r.count(values)?,
                                    )
                                }
                                19 => Instruction::Select {
                                    destination,
                                    condition: r.count(values)?,
                                    yes: r.count(values)?,
                                    no: r.count(values)?,
                                },
                                8 => {
                                    let callee = r.count(count)?;
                                    if callee >= count {
                                        return Err("unknown Cranelift callee".into());
                                    }
                                    Instruction::Call(
                                        destination,
                                        callee,
                                        arguments(&mut r, values, MAX_FUNCTION_PARAMS)?,
                                    )
                                }
                                _ => unreachable!(),
                            }
                        }
                        9 => {
                            let target = r.count(block_count)?;
                            Instruction::Jump(target, arguments(&mut r, values, MAX_BLOCK_PARAMS)?)
                        }
                        10 => Instruction::Branch(
                            r.count(values)?,
                            r.count(block_count)?,
                            r.count(block_count)?,
                        ),
                        11 => Instruction::Return(r.count(values)?),
                        18 => Instruction::Store(
                            r.count(values)?,
                            r.count(values)?,
                            r.count(values)?,
                            r.count(values)?,
                        ),
                        _ => return Err("unknown Cranelift builder command".into()),
                    };
                    terminated = matches!(
                        instruction,
                        Instruction::Jump(..) | Instruction::Branch(..) | Instruction::Return(..)
                    );
                    instructions.push(instruction);
                }
                if !terminated {
                    return Err("Cranelift block has no terminator".into());
                }
                blocks.push(Block {
                    parameters,
                    instructions,
                });
            }
            if blocks[0].parameters.len() != arity || defined.contains(&false) {
                return Err("invalid Cranelift parameters or value definitions".into());
            }
            functions.push(Function {
                arity,
                values,
                blocks,
            });
        }
        let arity = usize::from(mode.unary()) + usize::from(arena > 0);
        if r.at != words.len() || functions[entry].arity != arity {
            return Err("invalid Cranelift entry or trailing commands".into());
        }
        // Memory operations need an arena entry and must address it through
        // the entry's second parameter, which no other value can replace.
        for function in &functions {
            let base = (arena > 0 && function.arity == 2).then(|| function.blocks[0].parameters[1]);
            for block in &function.blocks {
                for op in &block.instructions {
                    if let Instruction::Load(_, address, _) | Instruction::Store(address, ..) = op {
                        if base != Some(*address) {
                            return Err("Cranelift memory access outside the arena".into());
                        }
                    }
                }
            }
        }
        if mode.unary() && (count != 1 || !functions[0].unary_shape()) {
            return Err(
                "native unary entry requires one straight-line or bounded-loop function".into(),
            );
        }
        Ok(Self { functions, entry })
    }
}

fn define(defined: &mut [bool], id: usize) -> Result<(), String> {
    let entry = defined.get_mut(id).ok_or("Cranelift value out of range")?;
    if *entry {
        return Err("duplicate Cranelift value definition".into());
    }
    *entry = true;
    Ok(())
}

fn arguments(r: &mut Reader<'_>, values: usize, max: usize) -> Result<Vec<usize>, String> {
    let count = r.count(max)?;
    (0..count).map(|_| r.count(values)).collect()
}

fn build<M: Module>(
    module: &mut M,
    program: &Program,
    arena_mask: i64,
    mut verified: impl FnMut(&mut M, FuncId, &mut Context) -> Result<(), String>,
) -> Result<Vec<FuncId>, String> {
    let mut ids = Vec::with_capacity(program.functions.len());
    for (index, function) in program.functions.iter().enumerate() {
        let mut signature = module.make_signature();
        signature
            .params
            .resize(function.arity, AbiParam::new(types::I64));
        signature.returns.push(AbiParam::new(types::I64));
        let name = if index == program.entry {
            if function.arity == 1 {
                "agx_entry_nat".into()
            } else if function.arity == 2 {
                "agx_entry_data".into()
            } else {
                "agx_entry".into()
            }
        } else {
            format!("agx_f{index}")
        };
        let linkage = if index == program.entry {
            Linkage::Export
        } else {
            Linkage::Local
        };
        ids.push(
            module
                .declare_function(&name, linkage, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    let mut frontend = FunctionBuilderContext::new();
    for (index, function) in program.functions.iter().enumerate() {
        context.func.signature = module
            .declarations()
            .get_function_decl(ids[index])
            .signature
            .clone();
        context.func.name = UserFuncName::user(0, ids[index].as_u32());
        {
            let mut b = FunctionBuilder::new(&mut context.func, &mut frontend);
            let blocks: Vec<_> = function.blocks.iter().map(|_| b.create_block()).collect();
            let mut values = vec![None; function.values];
            let mut constants: Vec<Option<i64>> = vec![None; function.values];
            for (block, body) in blocks.iter().zip(&function.blocks) {
                for id in &body.parameters {
                    values[*id] = Some(b.append_block_param(*block, types::I64));
                }
            }
            for (block, body) in blocks.iter().zip(&function.blocks) {
                b.switch_to_block(*block);
                for instruction in &body.instructions {
                    let get = |id: usize| -> Result<Value, String> {
                        values
                            .get(id)
                            .copied()
                            .flatten()
                            .ok_or("Cranelift value used before definition".into())
                    };
                    let result = match instruction {
                        Instruction::Constant(id, value) => {
                            constants[*id] = Some(*value);
                            Some((*id, b.ins().iconst(types::I64, *value)))
                        }
                        Instruction::Binary(op, id, left, right) => {
                            let constant = constants.get(*right).copied().flatten();
                            let (left, right) = (get(*left)?, get(*right)?);
                            let value = match *op {
                                1 => b.ins().iadd(left, right),
                                SUB => b.ins().isub(left, right),
                                3 => b.ins().imul(left, right),
                                AND => b.ins().band(left, right),
                                5 => b.ins().bor(left, right),
                                6 => b.ins().bxor(left, right),
                                12 => b.ins().umulhi(left, right),
                                // Total unsigned division. A zero divisor
                                // yields a zero quotient or the dividend.
                                // Only a nonzero constant divisor reaches
                                // the hardware instruction, whose lowering
                                // has no trap site. Any other divisor uses
                                // restoring division.
                                13 | 14 => match constant {
                                    Some(0) => {
                                        if *op == 13 {
                                            b.ins().iconst(types::I64, 0)
                                        } else {
                                            left
                                        }
                                    }
                                    Some(_) if *op == 13 => b.ins().udiv(left, right),
                                    Some(_) => b.ins().urem(left, right),
                                    None => {
                                        let (quotient, remainder) = restoring(&mut b, left, right);
                                        if *op == 13 {
                                            let zero = b.ins().icmp_imm_u(IntCC::Equal, right, 0);
                                            let none = b.ins().iconst(types::I64, 0);
                                            b.ins().select(zero, none, quotient)
                                        } else {
                                            remainder
                                        }
                                    }
                                },
                                // Exact for a natural dividend below 2^62
                                // and a divisor from 1 to 2^62. No operand
                                // can trap.
                                15 => estimated(&mut b, left, right).0,
                                16 => estimated(&mut b, left, right).1,
                                _ => unreachable!(),
                            };
                            Some((*id, value))
                        }
                        // Mask the offset to an aligned word inside the arena
                        // before every access, so no access can leave it.
                        Instruction::Load(id, base, offset) => {
                            let (base, offset) = (get(*base)?, get(*offset)?);
                            let masked = b.ins().band_imm_u(offset, arena_mask);
                            let address = b.ins().iadd(base, masked);
                            let flags = b
                                .func
                                .dfg
                                .mem_flags
                                .insert_unchecked(MemFlagsData::trusted());
                            Some((
                                *id,
                                b.ins()
                                    .load(types::I64, MemFlagsData::trusted(), address, 0),
                            ))
                        }
                        Instruction::Store(base, condition, offset, stored) => {
                            let (base, offset) = (get(*base)?, get(*offset)?);
                            let (condition, stored) = (get(*condition)?, get(*stored)?);
                            let masked = b.ins().band_imm_u(offset, arena_mask);
                            let scratch = b.ins().iconst(types::I64, 0);
                            let chosen = b.ins().select(condition, masked, scratch);
                            let address = b.ins().iadd(base, chosen);
                            let flags = b
                                .func
                                .dfg
                                .mem_flags
                                .insert_unchecked(MemFlagsData::trusted());
                            b.ins().store(MemFlagsData::trusted(), stored, address, 0);
                            None
                        }
                        Instruction::Compare(id, condition, left, right) => {
                            let comparison = b.ins().icmp(*condition, get(*left)?, get(*right)?);
                            Some((*id, b.ins().uextend(types::I64, comparison)))
                        }
                        Instruction::Select {
                            destination,
                            condition,
                            yes,
                            no,
                        } => Some((
                            *destination,
                            b.ins().select(get(*condition)?, get(*yes)?, get(*no)?),
                        )),
                        Instruction::Call(id, callee, arguments) => {
                            if arguments.len() != program.functions[*callee].arity {
                                return Err("Cranelift call arity mismatch".into());
                            }
                            let arguments: Vec<_> = arguments
                                .iter()
                                .map(|id| get(*id))
                                .collect::<Result<_, _>>()?;
                            let reference = module.declare_func_in_func(ids[*callee], b.func);
                            let call = b.ins().call(reference, &arguments);
                            Some((*id, b.inst_results(call)[0]))
                        }
                        Instruction::Jump(target, arguments) => {
                            let destination =
                                *blocks.get(*target).ok_or("unknown Cranelift jump target")?;
                            if arguments.len() != function.blocks[*target].parameters.len() {
                                return Err("Cranelift jump arity mismatch".into());
                            }
                            let arguments: Vec<_> = arguments
                                .iter()
                                .map(|id| get(*id).map(Into::into))
                                .collect::<Result<_, _>>()?;
                            b.ins().jump(destination, &arguments);
                            None
                        }
                        Instruction::Branch(condition, yes, no) => {
                            let yes_block =
                                *blocks.get(*yes).ok_or("unknown Cranelift branch target")?;
                            let no_block =
                                *blocks.get(*no).ok_or("unknown Cranelift branch target")?;
                            if !function.blocks[*yes].parameters.is_empty()
                                || !function.blocks[*no].parameters.is_empty()
                            {
                                return Err("Cranelift conditional target arity mismatch".into());
                            }
                            b.ins()
                                .brif(get(*condition)?, yes_block, &[], no_block, &[]);
                            None
                        }
                        Instruction::Return(value) => {
                            b.ins().return_(&[get(*value)?]);
                            None
                        }
                    };
                    if let Some((id, value)) = result {
                        values[id] = Some(value);
                    }
                }
            }
            b.seal_all_blocks();
            b.finalize(module.target_config());
        }
        cranelift_codegen::verify_function(&context.func, module.isa())
            .map_err(|e| e.to_string())?;
        verified(module, ids[index], &mut context)?;
        module.clear_context(&mut context);
    }
    Ok(ids)
}

// Divide two unsigned words in 64 unrolled steps without a trap site.
// Each step keeps remainder < divisor, counting the bit shifted out. A
// zero divisor gives an all-ones quotient and the dividend as remainder.
fn restoring(b: &mut FunctionBuilder, dividend: Value, divisor: Value) -> (Value, Value) {
    let mut quotient = b.ins().iconst(types::I64, 0);
    let mut remainder = quotient;
    for bit in (0..64).rev() {
        let carry = b.ins().ushr_imm_u(remainder, 63);
        let doubled = b.ins().ishl_imm_u(remainder, 1);
        let next = b.ins().ushr_imm_u(dividend, bit);
        let next = b.ins().band_imm_u(next, 1);
        let shifted = b.ins().bor(doubled, next);
        let fits = b
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, shifted, divisor);
        let fits = b.ins().uextend(types::I64, fits);
        let take = b.ins().bor(fits, carry);
        let reduced = b.ins().isub(shifted, divisor);
        remainder = b.ins().select(take, reduced, shifted);
        let digit = b.ins().ishl_imm_u(take, bit);
        quotient = b.ins().bor(quotient, digit);
    }
    (quotient, remainder)
}

// Estimate the quotient in floating point, refine it once and correct the
// remainder. Decision 1306 bounds each step for a dividend below 2^62 and
// a divisor from 1 to 2^62. Conversions saturate, so no operand traps.
fn estimated(b: &mut FunctionBuilder, dividend: Value, divisor: Value) -> (Value, Value) {
    let real = |b: &mut FunctionBuilder, word| b.ins().fcvt_from_sint(types::F64, word);
    let scale = real(b, divisor);
    let first = real(b, dividend);
    let first = b.ins().fdiv(first, scale);
    let first = b.ins().fcvt_to_sint_sat(types::I64, first);
    let product = b.ins().imul(first, divisor);
    let remainder = b.ins().isub(dividend, product);
    let second = real(b, remainder);
    let second = b.ins().fdiv(second, scale);
    let second = b.ins().fcvt_to_sint_sat(types::I64, second);
    let mut quotient = b.ins().iadd(first, second);
    let product = b.ins().imul(second, divisor);
    let mut remainder = b.ins().isub(remainder, product);
    let zero = b.ins().iconst(types::I64, 0);
    for _ in 0..2 {
        let below = b.ins().icmp(IntCC::SignedLessThan, remainder, zero);
        let back = b.ins().select(below, divisor, zero);
        remainder = b.ins().iadd(remainder, back);
        let below = b.ins().uextend(types::I64, below);
        quotient = b.ins().isub(quotient, below);
    }
    let above = b
        .ins()
        .icmp(IntCC::SignedGreaterThanOrEqual, remainder, divisor);
    let back = b.ins().select(above, divisor, zero);
    remainder = b.ins().isub(remainder, back);
    let above = b.ins().uextend(types::I64, above);
    quotient = b.ins().iadd(quotient, above);
    (quotient, remainder)
}

fn define_function<M: Module>(
    module: &mut M,
    id: FuncId,
    context: &mut Context,
) -> Result<(), String> {
    module
        .define_function(id, context)
        .map_err(|e| e.to_string())
}

fn object_module(isa: OwnedTargetIsa) -> Result<ObjectModule, String> {
    let builder =
        ObjectBuilder::new(isa, "agx", default_libcall_names()).map_err(|e| e.to_string())?;
    Ok(ObjectModule::new(builder))
}

fn compile(words: &[i64], mode: Mode) -> Result<Vec<u8>, String> {
    compile_with(words, mode, 0)
}

// The arena holds 16 bytes to 1 GiB, a power of two.
const MAX_ARENA_LOG: u32 = 30;

fn compile_with(words: &[i64], mode: Mode, arena: usize) -> Result<Vec<u8>, String> {
    if mode.unary() && words.len() > 16_384 {
        return Err("native unary command buffer limit exceeded".into());
    }
    if arena > 0 && (!mode.unary() || !arena.is_power_of_two() || arena < 16) {
        return Err("invalid Cranelift arena".into());
    }
    let program = Program::read(words, mode, arena)?;
    let arena_mask = arena as i64 - 8;
    let mut flags = settings::builder();
    flags.set("opt_level", "speed").map_err(|e| e.to_string())?;
    flags.set("is_pic", "true").map_err(|e| e.to_string())?;
    flags
        .set("use_colocated_libcalls", "false")
        .map_err(|e| e.to_string())?;
    let isa = cranelift_native::builder()
        .map_err(str::to_owned)?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())?;
    match mode {
        Mode::Unary => {
            // The object module supplies the same native ABI as the AOT path.
            // Only publish a verified, self-contained leaf. No loader runs.
            let mut module = object_module(isa)?;
            let mut bytes = Vec::new();
            build(&mut module, &program, arena_mask, |module, _, context| {
                let code = context
                    .compile(module.isa(), &mut Default::default())
                    .map_err(|error| error.inner.to_string())?;
                if !code.buffer.relocs().is_empty()
                    || !code.buffer.traps().is_empty()
                    || !(1..=65_536).contains(&code.code_buffer().len())
                {
                    return Err("unsupported native unary code layout".into());
                }
                bytes.extend_from_slice(code.code_buffer());
                Ok(())
            })?;
            Ok(bytes)
        }
        Mode::Object | Mode::UnaryObject => {
            let mut module = object_module(isa)?;
            build(&mut module, &program, arena_mask, define_function)?;
            module.finish().emit().map_err(|e| e.to_string())
        }
        Mode::Dump | Mode::UnaryDump => {
            let mut module = object_module(isa)?;
            let mut dump = dump::Dump::default();
            build(&mut module, &program, arena_mask, |_, _, context| {
                write_function(&mut dump, &context.func)
                    .map_err(|_| "Cranelift dump exceeds the byte limit".into())
            })?;
            Ok(dump.finish())
        }
    }
}

#[repr(C)]
pub struct Output {
    status: i32,
    data: *mut u8,
    length: usize,
    capacity: usize,
}

impl Output {
    fn new(status: i32, mut bytes: Vec<u8>) -> Self {
        let output = Self {
            status,
            data: bytes.as_mut_ptr(),
            length: bytes.len(),
            capacity: bytes.capacity(),
        };
        std::mem::forget(bytes);
        output
    }
}

/// # Safety
/// `words` points to `length` immutable initialized I64 words for this call.
/// The caller must release the returned buffer exactly once with `agx_aot_free_v2`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn agx_aot_build_v2(words: *const i64, length: usize, mode: i32) -> Output {
    let result = catch_unwind(AssertUnwindSafe(|| {
        if words.is_null() || length > MAX_WORDS {
            return Err("invalid Cranelift FFI arguments".into());
        }
        // Bits 8 to 13 carry log2 of an arena size, or 0 for none.
        let raw = mode;
        let log = (raw >> 8) & 0x3f;
        let mode = match raw & 0xff {
            1 => Mode::Object,
            2 => Mode::Dump,
            3 => Mode::Unary,
            4 => Mode::UnaryObject,
            5 => Mode::UnaryDump,
            _ => return Err("invalid Cranelift FFI arguments".into()),
        };
        if !(0..0x4000).contains(&raw) || (log != 0 && !(4..=MAX_ARENA_LOG as i32).contains(&log)) {
            return Err("invalid Cranelift FFI arguments".into());
        }
        let arena = if log == 0 { 0 } else { 1usize << log };
        compile_with(
            unsafe { std::slice::from_raw_parts(words, length) },
            mode,
            arena,
        )
    }));
    match result {
        Ok(Ok(bytes)) => Output::new(0, bytes),
        Ok(Err(message)) => Output::new(1, message.into_bytes()),
        Err(_) => Output::new(2, b"Cranelift backend panicked".to_vec()),
    }
}

/// # Safety
/// `output` is an unmodified live result of `agx_aot_build_v2`, consumed once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn agx_aot_free_v2(output: Output) {
    unsafe {
        drop(Vec::from_raw_parts(
            output.data,
            output.length,
            output.capacity,
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn constant() -> Vec<i64> {
        vec![1, 1, 0, 15, 0, 1, 1, 0, 0, 2, 0, 0, 42, 11, 0]
    }

    #[test]
    fn truncated_commands_never_reach_codegen() {
        let words = constant();
        for end in 0..words.len() {
            for mode in [Mode::Object, Mode::Dump] {
                assert!(compile(&words[..end], mode).is_err());
            }
        }
    }

    #[test]
    fn foreign_abi_rejects_unknown_modes_and_null_inputs() {
        let words = constant();
        for mode in [-1, 0, 6, i32::MAX] {
            let output = unsafe { agx_aot_build_v2(words.as_ptr(), words.len(), mode) };
            assert_ne!(output.status, 0);
            unsafe {
                agx_aot_free_v2(output);
            }
        }
        let output = unsafe { agx_aot_build_v2(std::ptr::null(), 0, 0) };
        assert_ne!(output.status, 0);
        unsafe {
            agx_aot_free_v2(output);
        }
    }

    #[test]
    fn duplicate_values_and_out_of_range_operands_are_rejected() {
        let mut words = constant();
        words[11] = 1;
        assert!(compile(&words, Mode::Object).is_err());
        let mut words = constant();
        words[14] = 1;
        assert!(compile(&words, Mode::Object).is_err());
    }

    #[test]
    fn host_object_contains_code() {
        assert!(!compile(&constant(), Mode::Object).unwrap().is_empty());
    }

    // First state component is fuel, second is a countdown from the input.
    // Values 11 and 12 are deliberately unused copies of the guard constants.
    fn countdown(fuel: i64) -> Vec<i64> {
        let mut words = vec![1, 1, 0, 0, 1, 13, 4, 0];
        words.extend([1, 4, 0, 0, 1, fuel, 0, 11, 0, 0, 12, 1, 9, 1, 2, 1, 0]);
        words.extend([2, 5, 2, 3, 0, 4, 0]);
        words.extend([7, 5, 1, 3, 4, 7, 6, 1, 2, 4, 4, 7, 5, 6, 10, 7, 2, 3]);
        words.extend([0, 4, 0, 8, 1, 2, 9, 2, 8, 2, 10, 3, 8, 9, 1, 2, 9, 10]);
        words.extend([0, 1, 11, 3]);
        words[3] = words.len() as i64;
        words
    }

    const UNARY: [Mode; 3] = [Mode::Unary, Mode::UnaryObject, Mode::UnaryDump];

    #[test]
    fn unary_loop_bounds_are_inclusive_and_independent_of_state() {
        for mode in UNARY {
            for fuel in [1, 4096] {
                assert!(!compile(&countdown(fuel), mode).unwrap().is_empty());
            }
            for fuel in [i64::MIN, -1, 0, 4097, i64::MAX] {
                assert!(Program::read(&countdown(fuel), mode, 0).is_err());
            }
            let words = countdown(7);
            for end in 0..words.len() {
                let mut truncated = words[..end].to_vec();
                if end >= 4 {
                    truncated[3] = end as i64;
                }
                assert!(Program::read(&truncated, mode, 0).is_err());
            }
        }
    }

    #[test]
    fn single_loop_guard_requires_two_terminal_arms() {
        let guarded = |yes, no, first: &[i64], second: &[i64]| {
            let mut words = countdown(7);
            words.truncate(words.len() - 4);
            words[6] = 6;
            words.extend([0, 1, 10, 5, yes, no]);
            words.extend(first);
            words.extend(second);
            words[3] = words.len() as i64;
            words
        };
        let done = [0, 1, 11, 3];
        let jump = [0, 1, 9, 1, 2, 2, 3];
        for mode in UNARY {
            assert!(
                !compile(&guarded(4, 5, &done, &done), mode)
                    .unwrap()
                    .is_empty()
            );
            for words in [
                guarded(1, 5, &done, &done),
                guarded(4, 3, &done, &done),
                guarded(4, 5, &jump, &done),
                guarded(4, 5, &done, &jump),
            ] {
                assert!(Program::read(&words, mode, 0).is_err());
            }
        }
    }

    // Repeat the input countdown, carrying the prior header's fuel.
    // Each new start also defines an unused constant to test fuel resets.
    fn countdowns(count: usize, guarded: bool) -> Vec<i64> {
        let mut words = countdown(4096);
        let mut fuel = 2;
        for _ in 1..count {
            let h = words[6] + 2;
            let f = words[5];
            words.truncate(words.len() - 4);
            words.extend([0, 1, 10, fuel + 3, h - 2, h - 1]);
            words.extend([0, 1, 11, fuel + 1]);
            words.extend([0, 2, 0, f + 9, 4096, 9, h, 2, fuel, 0]);
            words.extend([2, 5, f, f + 1, 0, f + 2, 0]);
            words.extend([7, f + 3, 1, f + 1, f + 2]);
            words.extend([7, f + 4, 1, f, f + 2]);
            words.extend([AND, f + 5, f + 3, f + 4, 10, f + 5, h + 1, h + 2]);
            words.extend([0, 4, 0, f + 6, 1]);
            words.extend([SUB, f + 7, f, f + 6, SUB, f + 8, f + 1, f + 6]);
            words.extend([9, h, 2, f + 7, f + 8]);
            words.extend([0, 1, 11, f + 1]);
            words[5] += 10;
            words[6] += 5;
            fuel = f;
        }
        if guarded {
            let error = words[6];
            words.truncate(words.len() - 4);
            words.extend([0, 1, 10, fuel + 3, error, error + 1]);
            words.extend([0, 1, 11, fuel + 1, 0, 1, 11, fuel]);
            words[6] += 2;
        }
        words[3] = words.len() as i64;
        words
    }

    #[test]
    fn sequential_loops_share_one_budget_in_all_unary_modes() {
        for mode in UNARY {
            for guarded in [false, true] {
                for count in [2, 8] {
                    assert!(
                        !compile(&countdowns(count, guarded), mode)
                            .unwrap()
                            .is_empty()
                    );
                }
                assert!(Program::read(&countdowns(9, guarded), mode, 0).is_err());
            }
        }
    }

    fn reject_edit(mut words: Vec<i64>, before: &[i64], after: &[i64]) {
        let start = words
            .windows(before.len())
            .position(|w| w == before)
            .unwrap();
        words.splice(start..start + before.len(), after.iter().copied());
        words[3] = words.len() as i64;
        for mode in UNARY {
            assert!(
                Program::read(&words, mode, 0).is_err(),
                "accepted {after:?}"
            );
        }
    }

    fn nested_countdown() -> Vec<i64> {
        let mut words = vec![1, 1, 0, 0, 1, 20, 9, 0];
        // The outer header passes its fuel v2 and countdown v3 to the child.
        words.extend([1, 2, 0, 0, 1, 4096, 9, 1, 2, 1, 0]);
        words.extend([2, 1, 2, 3, 9, 2, 2, 2, 3]);
        // The child spends one unit of v4 per step of v5.
        words.extend([2, 5, 4, 5, 0, 6, 0]);
        words.extend([7, 7, 1, 5, 6, 7, 8, 1, 4, 6]);
        words.extend([AND, 9, 7, 8, 10, 9, 3, 4]);
        words.extend([0, 4, 0, 10, 1, SUB, 11, 4, 10, SUB, 12, 5, 10]);
        words.extend([9, 2, 2, 11, 12]);
        // A nonzero child countdown at exit means the budget ran out.
        words.extend([0, 1, 10, 7, 5, 6]);
        words.extend([0, 1, 11, 5]);
        // Both the outer guard and its decrement must use the remaining v4.
        words.extend([0, 5, 0, 13, 0]);
        words.extend([7, 14, 1, 3, 13, 7, 15, 1, 4, 13]);
        words.extend([AND, 16, 14, 15, 10, 16, 7, 8]);
        words.extend([0, 4, 0, 17, 1, SUB, 18, 4, 17, SUB, 19, 3, 17]);
        words.extend([9, 1, 2, 18, 19]);
        words.extend([0, 1, 11, 4]);
        words[3] = words.len() as i64;
        words
    }

    #[test]
    fn nested_loops_hand_remaining_fuel_back_to_the_parent() {
        let words = nested_countdown();
        for mode in UNARY {
            assert!(!compile(&words, mode).unwrap().is_empty());
        }
    }

    #[test]
    fn nested_loops_reject_stale_fuel_and_misdirected_edges() {
        let reject = |before: &[i64], after: &[i64]| {
            reject_edit(nested_countdown(), before, after);
        };
        // Reject refills, using the countdown as fuel and reusing old fuel.
        reject(&[9, 2, 2, 2, 3], &[9, 2, 2, 1, 3]);
        reject(&[9, 2, 2, 2, 3], &[9, 2, 2, 3, 2]);
        reject(&[7, 8, 1, 4, 6], &[7, 8, 1, 2, 6]);
        reject(&[SUB, 11, 4, 10], &[SUB, 11, 2, 10]);
        reject(&[7, 15, 1, 4, 13], &[7, 15, 1, 2, 13]);
        reject(&[SUB, 18, 4, 17], &[SUB, 18, 2, 17]);
        reject(&[9, 1, 2, 18, 19], &[9, 1, 2, 4, 19]);
        // Neither backedge may jump to the other header or bypass a guard.
        reject(&[9, 2, 2, 2, 3], &[9, 1, 2, 2, 3]);
        reject(&[10, 9, 3, 4], &[10, 9, 7, 4]);
        reject(&[9, 2, 2, 11, 12], &[9, 1, 2, 11, 12]);
        reject(&[10, 7, 5, 6], &[10, 7, 5, 7]);
        reject(&[0, 1, 11, 5], &[0, 1, 9, 1, 2, 4, 3]);
        reject(&[10, 16, 7, 8], &[10, 16, 3, 8]);
        reject(&[9, 1, 2, 18, 19], &[9, 2, 2, 18, 19]);
    }

    #[test]
    fn sequential_loops_refuse_fuel_resets_and_cross_loop_jumps() {
        let reject = |before: &[i64], after: &[i64]| {
            reject_edit(countdowns(3, true), before, after);
        };
        // No reset from the original constant, unrelated state or local constant.
        for replacement in [1, 3, 22] {
            reject(&[9, 6, 2, 2, 0], &[9, 6, 2, replacement, 0]);
        }
        // The third loop cannot reuse the first header's remaining fuel.
        reject(&[9, 11, 2, 13, 0], &[9, 11, 2, 2, 0]);
        reject(&[9, 6, 2, 2, 0], &[9, 1, 2, 2, 0]);
        reject(&[10, 18, 7, 8], &[10, 18, 2, 8]);
        reject(&[10, 16, 9, 10], &[10, 16, 9, 5]);
        reject(&[9, 6, 2, 20, 21], &[9, 1, 2, 20, 21]);
        reject(&[2, 20, 13, 19], &[2, 20, 2, 19]);
        reject(&[7, 17, 1, 13, 15], &[7, 17, 1, 2, 15]);
    }

    #[test]
    fn unary_loop_checks_exact_operands_and_all_control_transfers() {
        let reject = |before: &[i64], after: &[i64]| reject_edit(countdown(7), before, after);
        // The first jump must supply a literal and exactly the header's arity.
        reject(&[9, 1, 2, 1, 0], &[9, 1, 2, 0, 1]);
        reject(&[9, 1, 2, 1, 0], &[9, 1, 0]);
        reject(&[9, 1, 2, 1, 0], &[9, 0, 1, 0]);
        // A call producing keep is forbidden even with an intact guard.
        reject(&[7, 5, 1, 3, 4], &[8, 5, 0, 1, 3]);
        for cmp in [[7, 6, 0, 2, 4], [7, 6, 1, 3, 4], [7, 6, 1, 2, 11]] {
            reject(&[7, 6, 1, 2, 4], &cmp);
        }
        reject(&[0, 4, 0, 7], &[0, 4, 1, 7]);
        reject(&[4, 7, 5, 6], &[5, 7, 5, 6]);
        reject(&[4, 7, 5, 6], &[4, 7, 6, 5]);
        reject(&[10, 7, 2, 3], &[10, 5, 2, 3]);
        reject(&[10, 7, 2, 3], &[10, 7, 3, 2]);
        // A decoy decrement must never justify an unrelated backedge value.
        reject(&[0, 8, 1], &[0, 8, 0]);
        for sub in [[1, 9, 2, 8], [2, 9, 3, 8], [2, 9, 2, 12]] {
            reject(&[2, 9, 2, 8], &sub);
        }
        reject(&[9, 1, 2, 9, 10], &[9, 1, 2, 2, 9]);
        reject(&[9, 1, 2, 9, 10], &[9, 1, 0]);
        reject(&[9, 1, 2, 9, 10], &[9, 2, 0]);
        reject(&[11, 3], &[9, 3, 0]);
    }

    #[test]
    fn unary_requires_one_argument_and_refuses_single_block_control_transfer() {
        let mut words = vec![1, 1, 0, 13, 1, 1, 1, 0, 1, 1, 0, 11, 0];
        assert!(!compile(&words, Mode::Unary).unwrap().is_empty());
        assert!(!compile(&words, Mode::UnaryObject).unwrap().is_empty());
        assert!(compile(&constant(), Mode::UnaryObject).is_err());
        assert!(!compile(&words, Mode::UnaryDump).unwrap().is_empty());
        assert!(compile(&constant(), Mode::UnaryDump).is_err());
        assert!(compile(&words, Mode::Object).is_err());
        assert!(compile(&constant(), Mode::Unary).is_err());
        words.splice(11.., [9, 0, 1, 0]);
        words[3] = words.len() as i64;
        assert!(
            compile(&words, Mode::Unary)
                .unwrap_err()
                .contains("straight-line")
        );
        assert!(compile(&words, Mode::UnaryObject).is_err());
        words.splice(11.., [8, 1, 0, 1, 0, 11, 1]);
        words[3] = words.len() as i64;
        words[5] = 2;
        words[9] = 2;
        assert!(
            compile(&words, Mode::Unary)
                .unwrap_err()
                .contains("straight-line")
        );
    }
}
