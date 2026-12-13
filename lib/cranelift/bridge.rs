//! Cranelift builder commands, not a language runtime. Each call owns a module;
//! no OCaml pointers or symbol tables survive that call.

mod dump;

use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, UserFuncName, Value, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::write::write_function;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::panic::{AssertUnwindSafe, catch_unwind};

const MAX_WORDS: usize = 1_000_000;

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
    Call(usize, usize, Vec<usize>),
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

impl Program {
    fn read(words: &[i64], mode: Mode) -> Result<Self, String> {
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
            let arity = r.count(64)?;
            let values = r.count(words.len())?;
            let block_count = r.count(4096)?;
            if block_count == 0 || r.word()? != 0 {
                return Err("invalid Cranelift function header".into());
            }
            let mut blocks = Vec::with_capacity(block_count);
            let mut defined = vec![false; values];
            for _ in 0..block_count {
                let parameter_count = r.count(64)?;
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
                        0..=8 | 12 => {
                            let destination = r.count(values)?;
                            define(&mut defined, destination)?;
                            match opcode {
                                0 => Instruction::Constant(destination, r.word()?),
                                1..=6 | 12 => Instruction::Binary(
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
                                8 => {
                                    let callee = r.count(count)?;
                                    if callee >= count {
                                        return Err("unknown Cranelift callee".into());
                                    }
                                    Instruction::Call(
                                        destination,
                                        callee,
                                        arguments(&mut r, values)?,
                                    )
                                }
                                _ => unreachable!(),
                            }
                        }
                        9 => {
                            let target = r.count(block_count)?;
                            Instruction::Jump(target, arguments(&mut r, values)?)
                        }
                        10 => Instruction::Branch(
                            r.count(values)?,
                            r.count(block_count)?,
                            r.count(block_count)?,
                        ),
                        11 => Instruction::Return(r.count(values)?),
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
        if r.at != words.len() || functions[entry].arity != usize::from(mode.unary()) {
            return Err("invalid Cranelift entry or trailing commands".into());
        }
        if mode.unary()
            && (count != 1
                || functions[0].blocks.len() != 1
                || functions[0].values > 2048
                || functions[0].blocks[0].instructions.iter().any(|op| {
                    matches!(
                        op,
                        Instruction::Call(..) | Instruction::Jump(..) | Instruction::Branch(..)
                    )
                }))
        {
            return Err("native unary entry requires one straight-line function".into());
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

fn arguments(r: &mut Reader<'_>, values: usize) -> Result<Vec<usize>, String> {
    let count = r.count(64)?;
    (0..count).map(|_| r.count(values)).collect()
}

fn build<M: Module>(
    module: &mut M,
    program: &Program,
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
                            Some((*id, b.ins().iconst(types::I64, *value)))
                        }
                        Instruction::Binary(op, id, left, right) => {
                            let (left, right) = (get(*left)?, get(*right)?);
                            let value = match op {
                                1 => b.ins().iadd(left, right),
                                2 => b.ins().isub(left, right),
                                3 => b.ins().imul(left, right),
                                4 => b.ins().band(left, right),
                                5 => b.ins().bor(left, right),
                                6 => b.ins().bxor(left, right),
                                12 => b.ins().umulhi(left, right),
                                _ => unreachable!(),
                            };
                            Some((*id, value))
                        }
                        Instruction::Compare(id, condition, left, right) => {
                            let comparison = b.ins().icmp(*condition, get(*left)?, get(*right)?);
                            Some((*id, b.ins().uextend(types::I64, comparison)))
                        }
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
    if mode.unary() && words.len() > 16_384 {
        return Err("native unary command buffer limit exceeded".into());
    }
    let program = Program::read(words, mode)?;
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
            build(&mut module, &program, |module, _, context| {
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
            build(&mut module, &program, define_function)?;
            module.finish().emit().map_err(|e| e.to_string())
        }
        Mode::Dump | Mode::UnaryDump => {
            let mut module = object_module(isa)?;
            let mut dump = dump::Dump::default();
            build(&mut module, &program, |_, _, context| {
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
        let mode = match mode {
            1 => Mode::Object,
            2 => Mode::Dump,
            3 => Mode::Unary,
            4 => Mode::UnaryObject,
            5 => Mode::UnaryDump,
            _ => return Err("invalid Cranelift FFI arguments".into()),
        };
        compile(unsafe { std::slice::from_raw_parts(words, length) }, mode)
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

    #[test]
    fn unary_requires_one_argument_and_no_control_transfer() {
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
