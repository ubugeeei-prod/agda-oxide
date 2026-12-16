include Check_request
module Imports = Check_cache
module Editor = Check_editor

type import_cache = Imports.import_cache
type serial_import_cache = Imports.serial_import_cache

let import_cache, from_syntax_cached = Imports.(import_cache, from_syntax_cached)

let serial_import_cache, from_syntax_serial =
  Imports.(serial_import_cache, from_syntax_serial)

type editor_imports = Editor.editor_imports

type editor_limits = Editor.editor_limits = {
  max_prefixes : int;
  max_steps : int;
  max_entries : int;
  max_bytes : int;
  max_inputs : int;
  max_checkpoints : int;
  max_checkpoint_entries : int;
}

type editor_statistics = Editor.editor_statistics = {
  prefixes : int;
  retained_steps : int;
  retained_entries : int;
  retained_bytes : int;
  hits : int;
  captures : int;
  invalidations : int;
  evictions : int;
  refusals : int;
  checkpoints : int;
  resumed : int;
  checkpoints_taken : int;
}

exception Cancelled = Check_checkpoints.Cancelled

let default_editor_limits, editor_imports, editor_statistics, from_syntax_editor
    =
  Editor.
    ( default_editor_limits,
      editor_imports,
      editor_statistics,
      from_syntax_editor )
