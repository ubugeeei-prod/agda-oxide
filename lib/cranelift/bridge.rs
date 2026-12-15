//! Cranelift builder commands, not a language runtime. Each call owns a module;
//! no OCaml pointers or symbol tables survive that call.

mod codegen;
mod commands;
mod dump;
#[cfg(test)]
#[path = "bridge_tests.rs"]
mod tests;

use codegen::{build, define_function};
use commands::{MAX_WORDS, Mode, Program};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::write::write_function;
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn object_module(isa: OwnedTargetIsa) -> Result<ObjectModule, String> {
    let builder =
        ObjectBuilder::new(isa, "agx", default_libcall_names()).map_err(|e| e.to_string())?;
    Ok(ObjectModule::new(builder))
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
