//! Lower verified builder commands into Cranelift functions.

use super::commands::{AND, Instruction, Program, SUB};
use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, UserFuncName, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module};

pub(super) fn build<M: Module>(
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

pub(super) fn define_function<M: Module>(
    module: &mut M,
    id: FuncId,
    context: &mut Context,
) -> Result<(), String> {
    module
        .define_function(id, context)
        .map_err(|e| e.to_string())
}
