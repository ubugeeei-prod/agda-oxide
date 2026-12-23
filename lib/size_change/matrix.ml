(* Dense cells use two bytes. Sparse rows keep only the known cells, packed
   as their column and code. *)
type sparse = { offsets : int array; entries : int array }
type cells = Dense of string | Sparse of sparse
type t = { rows : int; columns : int; cells : cells }

exception Resource_exhausted

let validate_dimensions rows columns =
  if rows < 0 || columns < 0 then
    invalid_arg "Size_change.matrix: negative size"

let[@inline always] uses_dense_rows ~rows ~columns =
  (rows <= 128 && columns <= 128) || columns = 0 || rows <= 16384 / columns

let[@inline] cell_get cells index = String.get_uint16_le cells (index * 2)

let[@inline] cell_set cells index code =
  Bytes.set_uint16_le cells (index * 2) code

let of_rows ~rows ~columns (row @ local) =
  validate_dimensions rows columns;
  let write index (push @ local) =
    let previous = ref (-1) in
    row index (stack_ fun column order ->
        if column <= !previous || column >= columns then
          invalid_arg
            "Size_change.matrix_rows: unordered or out-of-range column";
        previous := column;
        push column order)
    [@nontail]
  in
  if uses_dense_rows ~rows ~columns then (
    let cells = Bytes.make (rows * columns * 2) '\000' in
    for index = 0 to rows - 1 do
      let start = index * columns in
      write index (fun column order -> cell_set cells (start + column) order)
    done;
    { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) })
  else (
    if rows >= Sys.max_array_length || columns > max_int lsr 17 then
      raise Resource_exhausted;
    let offsets = Array.make (rows + 1) 0 in
    let entries = ref (Array.make rows 0) in
    let count = ref 0 in
    let push column order =
      if order <> Order.unknown then (
        let length = Array.length !entries in
        if !count = length then (
          if length = Sys.max_array_length then raise Resource_exhausted;
          let capacity = length + min length (Sys.max_array_length - length) in
          let grown = Array.make capacity 0 in
          Array.blit !entries 0 grown 0 length;
          entries := grown);
        !entries.(!count) <- (column lsl 16) lor order;
        incr count)
    in
    for index = 0 to rows - 1 do
      write index push;
      offsets.(index + 1) <- !count
    done;
    {
      rows;
      columns;
      cells = Sparse { offsets; entries = Array.sub !entries 0 !count };
    })

let init ~rows ~columns cell =
  validate_dimensions rows columns;
  if not (uses_dense_rows ~rows ~columns) then
    of_rows ~rows ~columns (fun row emit ->
        for column = 0 to columns - 1 do
          emit column (cell row column)
        done)
  else
    let cells = Bytes.create (rows * columns * 2) in
    for row = 0 to rows - 1 do
      for column = 0 to columns - 1 do
        cell_set cells ((row * columns) + column) (cell row column)
      done
    done;
    { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) }

let rows matrix = matrix.rows
let columns matrix = matrix.columns

let[@zero_alloc] get matrix row column =
  if row < 0 || row >= matrix.rows || column < 0 || column >= matrix.columns
  then Order.unknown
  else
    match matrix.cells with
    | Dense cells -> cell_get cells ((row * matrix.columns) + column)
    | Sparse { offsets; entries } ->
        let rec search start stop =
          if start >= stop then Order.unknown
          else
            let middle = start + ((stop - start) lsr 1) in
            let entry = Array.unsafe_get entries middle in
            let index = entry lsr 16 in
            if index = column then entry land 0xffff
            else if index < column then search (middle + 1) stop
            else search start middle
        in
        search
          (Array.unsafe_get offsets row)
          (Array.unsafe_get offsets (row + 1))

let visit_row matrix row visit =
  match matrix.cells with
  | Dense cells ->
      let start = row * matrix.columns in
      for column = 0 to matrix.columns - 1 do
        let code = cell_get cells (start + column) in
        if code <> Order.unknown then visit column code
      done
  | Sparse { offsets; entries } ->
      for slot = offsets.(row) to offsets.(row + 1) - 1 do
        let entry = entries.(slot) in
        visit (entry lsr 16) (entry land 0xffff)
      done

(* {1 Composition} *)

let compose_dense ~cutoff left right ~rows ~columns ~middles ~right_columns =
  let cells = Bytes.make (rows * columns * 2) '\000' in
  for row = 0 to rows - 1 do
    let output = row * columns in
    for middle = 0 to middles - 1 do
      let outer = cell_get right ((row * right_columns) + middle) in
      if outer <> Order.unknown then
        let input = middle * columns in
        for column = 0 to columns - 1 do
          let inner = cell_get left (input + column) in
          if inner <> Order.unknown then
            let composed = Order.compose_order ~cutoff outer inner in
            let cell = (output + column) * 2 in
            Bytes.set_uint16_le cells cell
              (Order.best (Bytes.get_uint16_le cells cell) composed)
        done
    done
  done;
  { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) }

(* Accumulate one row at a time over all columns and emit the touched ones
   in order. *)
let compose_rows ~cutoff ~first ~second =
  let rows = second.rows and columns = first.columns in
  let codes = Array.make columns Order.unknown in
  let touched = Array.make columns 0 in
  of_rows ~rows ~columns (fun row emit ->
      let count = ref 0 in
      visit_row second row (fun middle outer ->
          if middle < first.rows then
            visit_row first middle (fun column inner ->
                let old = codes.(column) in
                let composed = Order.compose_order ~cutoff outer inner in
                if composed <> Order.unknown then (
                  if old = Order.unknown then (
                    touched.(!count) <- column;
                    incr count);
                  codes.(column) <- Order.best old composed)));
      let emit_column column =
        emit column codes.(column);
        codes.(column) <- Order.unknown
      in
      if !count = 1 then emit_column touched.(0) [@nontail]
      else if !count > 1 then (
        let sorted = Array.sub touched 0 !count in
        Array.sort Int.compare sorted;
        for slot = 0 to !count - 1 do
          emit_column sorted.(slot)
        done))

(* [first] relates the middle function's arguments to the caller's
   parameters; [second] relates the callee's arguments to the middle
   function's parameters. Agda's [mul] folds [best] over the middle
   parameters in increasing order, from unknown, and [best] keeps its first
   argument on a tie, so the order of the fold is kept. *)
let compose ~cutoff ~first ~second =
  let rows = second.rows and columns = first.columns in
  match (first.cells, second.cells) with
  | Dense left, Dense right when uses_dense_rows ~rows ~columns ->
      compose_dense ~cutoff left right ~rows ~columns
        ~middles:(min second.columns first.rows)
        ~right_columns:second.columns
  | _ -> compose_rows ~cutoff ~first ~second

(* {1 Comparison} *)

let equal left right =
  left.rows = right.rows
  && left.columns = right.columns
  &&
  match (left.cells, right.cells) with
  | Dense left, Dense right -> String.equal left right
  | Sparse left, Sparse right ->
      Array.equal Int.equal left.offsets right.offsets
      && Array.equal Int.equal left.entries right.entries
  | _ -> false

(* Visit every cell known in either matrix of the same dimensions, row by
   row and in increasing column order, with both codes. *)
let iter_known left right visit =
  for row = 0 to left.rows - 1 do
    match (left.cells, right.cells) with
    | Dense _, Dense _ ->
        for column = 0 to left.columns - 1 do
          let a = get left row column and b = get right row column in
          if a <> Order.unknown || b <> Order.unknown then visit a b
        done
    | _ ->
        let known = ref [] in
        visit_row left row (fun column _ -> known := column :: !known);
        visit_row right row (fun column _ -> known := column :: !known);
        List.iter
          (fun column -> visit (get left row column) (get right row column))
          (List.sort_uniq Int.compare !known)
  done

let same_dimensions left right =
  left.rows = right.rows && left.columns = right.columns

(* Combine the cells in which two matrices differ, until none can compare.
   Equal eight-byte words of dense matrices hold four equal cells. *)
let[@inline always] compare_cells left right compare =
  match (left.cells, right.cells) with
  | Dense a, Dense b when same_dimensions left right ->
      let size = String.length a in
      let rec scan offset found =
        if offset >= size || found = Order.Any then found
        else if
          offset + 8 <= size
          && Int64.equal
               (String.get_int64_ne a offset)
               (String.get_int64_ne b offset)
        then scan (offset + 8) found
        else
          let x = String.get_uint16_le a offset in
          let y = String.get_uint16_le b offset in
          scan (offset + 2)
            (if x = y then found else Order.sequence found (compare x y))
      in
      scan 0 Order.Equal
  | _ ->
      let found = ref Order.Equal in
      iter_known left right (fun x y ->
          found := Order.sequence !found (compare x y));
      !found

let compare left right =
  if same_dimensions left right then compare_cells left right Order.compare
  else Order.Any

let not_worse_matrix left right =
  compare_cells left right (fun x y ->
      if Order.not_worse x y then Order.Equal else Any)
  = Equal

let idempotent ~cutoff matrix =
  not_worse_matrix (compose ~cutoff ~first:matrix ~second:matrix) matrix

let decreases matrix =
  let found = ref false in
  for index = 0 to min matrix.rows matrix.columns - 1 do
    if Order.decreasing (get matrix index index) then found := true
  done;
  !found
