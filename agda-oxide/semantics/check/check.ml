include Check_request

type import_cache = Check_cache.import_cache
type serial_import_cache = Check_cache.serial_import_cache

let import_cache, from_syntax_cached =
  Check_cache.(import_cache, from_syntax_cached)

let serial_import_cache, from_syntax_serial =
  Check_cache.(serial_import_cache, from_syntax_serial)

type editor_imports = Check_editor.editor_imports

type editor_limits = Check_editor.editor_limits = {
  max_prefixes : int;
  max_steps : int;
  max_entries : int;
  max_bytes : int;
  max_inputs : int;
}

type editor_statistics = Check_editor.editor_statistics = {
  prefixes : int;
  retained_steps : int;
  retained_entries : int;
  retained_bytes : int;
  hits : int;
  captures : int;
  invalidations : int;
  evictions : int;
  refusals : int;
}

let default_editor_limits, editor_imports, editor_statistics, from_syntax_editor
    =
  Check_editor.
    ( default_editor_limits,
      editor_imports,
      editor_statistics,
      from_syntax_editor )
