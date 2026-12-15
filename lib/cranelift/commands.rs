//! Decode builder commands and verify native entry control flow.

use cranelift_codegen::ir::condcodes::IntCC;

pub(super) const MAX_WORDS: usize = 1_000_000;
const MAX_FUNCTION_PARAMS: usize = 64;
const MAX_BLOCK_PARAMS: usize = 65;
const MAX_UNARY_LOOPS: usize = 8;
pub(super) const SUB: i64 = 2;
pub(super) const AND: i64 = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Object,
    Dump,
    Unary,
    UnaryObject,
    UnaryDump,
}

impl Mode {
    pub(super) fn unary(self) -> bool {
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

pub(super) struct Block {
    pub(super) parameters: Vec<usize>,
    pub(super) instructions: Vec<Instruction>,
}

pub(super) enum Instruction {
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

pub(super) struct Function {
    pub(super) arity: usize,
    pub(super) values: usize,
    pub(super) blocks: Vec<Block>,
}

pub(super) struct Program {
    pub(super) functions: Vec<Function>,
    pub(super) entry: usize,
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
    pub(super) fn read(words: &[i64], mode: Mode, arena: usize) -> Result<Self, String> {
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
