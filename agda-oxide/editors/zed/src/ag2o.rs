//! Zed extension starting `ag2o lsp` for Agda files.
//!
//! The executable is `lsp.ag2o.binary.path` from Zed's settings when set,
//! otherwise `ag2o` on the worktree's `PATH`. Arguments default to `lsp`
//! and can be replaced with `lsp.ag2o.binary.arguments`.

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result};

struct Ag2o;

impl zed::Extension for Ag2o {
    fn new() -> Self {
        Ag2o
    }

    fn language_server_command(
        &mut self,
        id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        let binary = LspSettings::for_worktree(id.as_ref(), worktree)
            .ok()
            .and_then(|settings| settings.binary);
        let command = binary
            .as_ref()
            .and_then(|binary| binary.path.clone())
            .or_else(|| worktree.which("ag2o"))
            .ok_or_else(|| {
                "ag2o is not on PATH: install it, run `ag2o editor setup zed`, \
                 or set lsp.ag2o.binary.path"
                    .to_string()
            })?;
        let args = binary
            .and_then(|binary| binary.arguments)
            .unwrap_or_else(|| vec!["lsp".to_string()]);
        Ok(zed::Command {
            command,
            args,
            env: worktree.shell_env(),
        })
    }
}

zed::register_extension!(Ag2o);
