type output = { bytes : string; records : (int * string array) list }

exception Refuse of string

let refuse message = raise_notrace (Refuse message)

(* {1 Binary encoding} *)

let unsigned buffer n =
  let rec go n =
    let byte = n land 0x7f and rest = n lsr 7 in
    if rest = 0 then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

let signed64 buffer (n : int64) =
  let rec go n =
    let byte = Int64.to_int (Int64.logand n 0x7fL) in
    let rest = Int64.shift_right n 7 in
    let finished =
      (rest = 0L && byte land 0x40 = 0) || (rest = -1L && byte land 0x40 <> 0)
    in
    if finished then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

let signed32 buffer n = signed64 buffer (Int64.of_int n)
let byte buffer n = Buffer.add_char buffer (Char.chr n)

let name buffer text =
  unsigned buffer (String.length text);
  Buffer.add_string buffer text

let section output id body =
  byte output id;
  unsigned output (Buffer.length body);
  Buffer.add_buffer output body

let vector buffer items write =
  unsigned buffer (List.length items);
  List.iter (write buffer) items

(* Value types and type indices. *)
let anyref = 0x6e
let i32 = 0x7f
let i64 = 0x7e
let fields_type = 0
let data_type = 1
let nat_type = 2
let closure_type = 3

(* Function types after the three data types: one per arity of anyref
   parameters, then the readers' types. *)
let arity_type arity = 4 + arity

(* {1 Instructions} *)

let gc buffer op =
  byte buffer 0xfb;
  unsigned buffer op

let ref_null_any b =
  byte b 0xd0;
  byte b anyref

let i32_const b n =
  byte b 0x41;
  signed32 b n

let i64_const b n =
  byte b 0x42;
  signed64 b n

let local_get b n =
  byte b 0x20;
  unsigned b n

let local_set b n =
  byte b 0x21;
  unsigned b n

let local_tee b n =
  byte b 0x22;
  unsigned b n

let global_get b n =
  byte b 0x23;
  unsigned b n

let global_set b n =
  byte b 0x24;
  unsigned b n

let call b n =
  byte b 0x10;
  unsigned b n

let cast b heap =
  gc b 0x16;
  signed32 b heap

let cast_nat b = cast b nat_type
let cast_data b = cast b data_type
let i31_heap = 0x6c - 0x80 (* the abstract heap type i31, as a signed byte *)

let unbox_nat b =
  cast_nat b;
  gc b 0x02;
  unsigned b nat_type;
  unsigned b 0

let box_nat b =
  gc b 0x00;
  unsigned b nat_type

let bool_of_i32 b = gc b 0x1c

let i32_of_bool b =
  cast b i31_heap;
  gc b 0x1e

let if_ b result =
  byte b 0x04;
  match result with Some t -> byte b t | None -> byte b 0x40

let else_ b = byte b 0x05
let end_ b = byte b 0x0b
let unreachable b = byte b 0x00
let return_ b = byte b 0x0f

(* {1 Functions} *)

type function_ = {
  code : Buffer.t;
  locals : (int, int) Hashtbl.t;  (** IR local to Wasm local. *)
  mutable count : int;  (** Wasm locals so far, parameters included. *)
  mutable i64s : int list;  (** Scratch i64 locals, by Wasm index. *)
  mutable anyrefs : int list;  (** Extra anyref locals. *)
}

let local_index f index =
  match Hashtbl.find_opt f.locals index with
  | Some n -> n
  | None ->
      let n = f.count in
      f.count <- n + 1;
      f.anyrefs <- n :: f.anyrefs;
      Hashtbl.replace f.locals index n;
      n

let scratch f =
  let n = f.count in
  f.count <- n + 1;
  f.i64s <- n :: f.i64s;
  n

let scratch_any f =
  let n = f.count in
  f.count <- n + 1;
  f.anyrefs <- n :: f.anyrefs;
  n

type context = {
  indices : (int, int) Hashtbl.t;  (** Definition id to function index. *)
  constants : (int, int) Hashtbl.t;  (** Constant id to its cache global. *)
  fields : (string, int) Hashtbl.t;  (** Record field name to position. *)
  records : (int, string array) Hashtbl.t;
  slots : (int, int) Hashtbl.t;  (** Closure target to its table slot. *)
  mutable apply : int;  (** The function that applies a closure. *)
}

let function_index ctx id =
  match Hashtbl.find_opt ctx.indices id with
  | Some n -> n
  | None -> refuse "a call outside the program"

let field_index ctx name =
  match Hashtbl.find_opt ctx.fields name with
  | Some n -> n
  | None -> refuse ("the record field " ^ name)

(* A natural from two unboxed operands, trapping when it leaves i64. *)
let checked_add f b =
  let left = scratch f and sum = scratch f in
  local_set b sum;
  local_tee b left;
  local_get b sum;
  byte b 0x7c (* i64.add *);
  local_tee b sum;
  local_get b left;
  byte b 0x54 (* i64.lt_u *);
  if_ b None;
  unreachable b;
  end_ b;
  local_get b sum;
  i64_const b 0L;
  byte b 0x53 (* i64.lt_s *);
  if_ b None;
  unreachable b;
  end_ b;
  local_get b sum

let rec expr ctx f b (e : Erase.expr) =
  match e with
  | Erase.Local index -> local_get b (local_index f index)
  | Erase.Erased -> ref_null_any b
  | Erase.Literal (Erase.Natural digits) -> (
      match Int64.of_string_opt digits with
      | Some n when n >= 0L ->
          i64_const b n;
          box_nat b
      | _ -> refuse "a natural literal beyond 2⁶³")
  | Erase.Literal (Erase.Boolean value) ->
      i32_const b (if value then 1 else 0);
      bool_of_i32 b
  | Erase.Literal _ -> refuse "a string, character, float or word literal"
  | Erase.Constant id | Erase.Call (id, []) -> call b (function_index ctx id)
  | Erase.Call (id, args) ->
      List.iter (expr ctx f b) args;
      call b (function_index ctx id)
  | Erase.Construct (Erase.Natural_zero, _) ->
      i64_const b 0L;
      box_nat b
  | Erase.Construct (Erase.Natural_suc, [ x ]) ->
      expr ctx f b x;
      unbox_nat b;
      i64_const b 1L;
      checked_add f b;
      box_nat b
  | Erase.Construct (Erase.Boolean_constructor value, _) ->
      i32_const b (if value then 1 else 0);
      bool_of_i32 b
  | Erase.Construct (Erase.Tagged { datatype; tag; _ }, args) ->
      construct ctx f b ~datatype ~tag args
  | Erase.Construct (Erase.Record { datatype; names }, args) ->
      Hashtbl.replace ctx.records datatype names;
      construct ctx f b ~datatype ~tag:0 args
  | Erase.Construct (Erase.Natural_suc, _) -> refuse "a successor arity"
  | Erase.Field (record, field) ->
      expr ctx f b record;
      cast_data b;
      gc b 0x02;
      unsigned b data_type;
      unsigned b 2;
      i32_const b (field_index ctx field);
      gc b 0x0b;
      unsigned b fields_type
  | Erase.If (condition, yes, no) ->
      expr ctx f b condition;
      i32_of_bool b;
      if_ b (Some anyref);
      expr ctx f b yes;
      else_ b;
      expr ctx f b no;
      end_ b
  | Erase.Primitive (op, args) -> primitive ctx f b op args
  | Erase.Closure (id, captured) ->
      (* A closure is its table slot and the values it captured. *)
      (match Hashtbl.find_opt ctx.slots id with
      | Some slot -> i32_const b slot
      | None -> refuse "a closure outside the program");
      List.iter (expr ctx f b) captured;
      gc b 0x08;
      unsigned b fields_type;
      unsigned b (List.length captured);
      gc b 0x00;
      unsigned b closure_type
  | Erase.Apply (fn, args) ->
      expr ctx f b fn;
      List.iter
        (fun argument ->
          expr ctx f b argument;
          call b ctx.apply)
        args
  | Erase.Lambda _ -> refuse "an unlifted lambda"
  | Erase.Foreign _ -> refuse "a foreign binding"
  | Erase.Lazy_record _ -> refuse "a coinductive record"

and construct ctx f b ~datatype ~tag args =
  i32_const b datatype;
  i32_const b tag;
  List.iter (expr ctx f b) args;
  gc b 0x08;
  unsigned b fields_type;
  unsigned b (List.length args);
  gc b 0x00;
  unsigned b data_type

and primitive ctx f b op args =
  let operands () =
    List.iter
      (fun a ->
        expr ctx f b a;
        unbox_nat b)
      args
  in
  match (op : Erase.primitive) with
  | Erase.Nat_add ->
      operands ();
      checked_add f b;
      box_nat b
  | Erase.Nat_sub ->
      let left = scratch f and right = scratch f in
      operands ();
      local_set b right;
      local_tee b left;
      local_get b right;
      byte b 0x7d (* i64.sub *);
      i64_const b 0L;
      local_get b left;
      local_get b right;
      byte b 0x56 (* i64.gt_u *);
      byte b 0x1b (* select *);
      box_nat b
  | Erase.Nat_mul ->
      let left = scratch f and right = scratch f and product = scratch f in
      operands ();
      local_set b right;
      local_tee b left;
      local_get b right;
      byte b 0x7e (* i64.mul *);
      local_set b product;
      (* Overflow when the product is negative or does not divide back. *)
      local_get b left;
      byte b 0x50 (* i64.eqz *);
      if_ b None;
      else_ b;
      local_get b product;
      local_get b left;
      byte b 0x80 (* i64.div_u *);
      local_get b right;
      byte b 0x52 (* i64.ne *);
      local_get b product;
      i64_const b 0L;
      byte b 0x53 (* i64.lt_s *);
      byte b 0x72 (* i32.or *);
      if_ b None;
      unreachable b;
      end_ b;
      end_ b;
      local_get b product;
      box_nat b
  | Erase.Nat_equal ->
      operands ();
      byte b 0x51 (* i64.eq *);
      bool_of_i32 b
  | Erase.Nat_less ->
      operands ();
      byte b 0x54 (* i64.lt_u *);
      bool_of_i32 b
  | Erase.Nat_div_helper | Erase.Nat_mod_helper ->
      (* n > j ? k + 1 + (n - j - 1) / (m + 1) : k for the quotient, and
         n > j ? (n - j - 1) mod (m + 1) : k + n for the remainder. *)
      let k = scratch f and m = scratch f and n = scratch f and j = scratch f in
      operands ();
      local_set b j;
      local_set b n;
      local_set b m;
      local_set b k;
      local_get b n;
      local_get b j;
      byte b 0x56 (* i64.gt_u *);
      if_ b (Some i64);
      local_get b n;
      local_get b j;
      byte b 0x7d;
      i64_const b 1L;
      byte b 0x7d;
      local_get b m;
      i64_const b 1L;
      checked_add f b;
      if op = Erase.Nat_div_helper then (
        byte b 0x80 (* i64.div_u *);
        local_get b k;
        checked_add f b;
        i64_const b 1L;
        checked_add f b)
      else byte b 0x82 (* i64.rem_u *);
      else_ b;
      local_get b k;
      if op = Erase.Nat_mod_helper then (
        local_get b n;
        checked_add f b);
      end_ b;
      box_nat b
  | _ -> refuse "a string, character, float or word primitive"

(* Statements leave a function by [return], so every arm ends there and a
   fall-through is unreachable. [depth] counts the blocks between the
   statement and the loop of a self tail call. *)
let rec stmt ctx f b ~parameters ~depth (s : Erase.stmt) =
  match s with
  | Erase.Return e ->
      expr ctx f b e;
      return_ b
  | Erase.Let (index, e, rest) ->
      expr ctx f b e;
      local_set b (local_index f index);
      stmt ctx f b ~parameters ~depth rest
  | Erase.Unreachable -> unreachable b
  | Erase.Again args ->
      let temporaries = List.map (fun _ -> scratch_any f) args in
      List.iter2
        (fun a t ->
          expr ctx f b a;
          local_set b t)
        args temporaries;
      List.iter2
        (fun t p ->
          local_get b t;
          local_set b p)
        temporaries parameters;
      byte b 0x0c (* br *);
      unsigned b depth
  | Erase.Literal_switch { scrutinee; arms; default } ->
      List.iter
        (fun (value, body) ->
          (match value with
          | Erase.Natural digits -> (
              match Int64.of_string_opt digits with
              | Some n when n >= 0L ->
                  local_get b (local_index f scrutinee);
                  unbox_nat b;
                  i64_const b n;
                  byte b 0x51
              | _ -> refuse "a natural literal beyond 2⁶³")
          | Erase.Boolean value ->
              local_get b (local_index f scrutinee);
              i32_of_bool b;
              i32_const b (if value then 1 else 0);
              byte b 0x46
          | _ -> refuse "a literal pattern other than a natural");
          if_ b None;
          stmt ctx f b ~parameters ~depth:(depth + 1) body;
          end_ b)
        arms;
      stmt ctx f b ~parameters ~depth default
  | Erase.Switch { scrutinee; kind; arms; default; _ } -> (
      let s = local_index f scrutinee in
      let find tag =
        List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms
      in
      let fallback = Option.value default ~default:Erase.Unreachable in
      let body depth = function
        | Some (arm : Erase.arm) -> stmt ctx f b ~parameters ~depth arm.body
        | None -> stmt ctx f b ~parameters ~depth fallback
      in
      let bind_fields (arm : Erase.arm) =
        List.iter
          (fun (index, field) ->
            local_get b s;
            cast_data b;
            gc b 0x02;
            unsigned b data_type;
            unsigned b 2;
            i32_const b
              (match kind with
              | Erase.Record_split -> field_index ctx field
              | _ ->
                  int_of_string (String.sub field 1 (String.length field - 1)));
            gc b 0x0b;
            unsigned b fields_type;
            local_set b (local_index f index))
          arm.binds
      in
      match kind with
      | Erase.Natural_switch ->
          local_get b s;
          unbox_nat b;
          byte b 0x50 (* i64.eqz *);
          if_ b None;
          body (depth + 1) (find 0);
          else_ b;
          (match find 1 with
          | Some arm ->
              List.iter
                (fun (index, _) ->
                  local_get b s;
                  unbox_nat b;
                  i64_const b 1L;
                  byte b 0x7d;
                  box_nat b;
                  local_set b (local_index f index))
                arm.binds
          | None -> ());
          body (depth + 1) (find 1);
          end_ b;
          unreachable b
      | Erase.Boolean_switch ->
          local_get b s;
          i32_of_bool b;
          if_ b None;
          body (depth + 1) (find 1);
          else_ b;
          body (depth + 1) (find 0);
          end_ b;
          unreachable b
      | Erase.Record_split -> (
          match arms with
          | [ arm ] ->
              bind_fields arm;
              stmt ctx f b ~parameters ~depth arm.body
          | _ -> stmt ctx f b ~parameters ~depth fallback)
      | Erase.Tagged_switch ->
          List.iter
            (fun (arm : Erase.arm) ->
              local_get b s;
              cast_data b;
              gc b 0x02;
              unsigned b data_type;
              unsigned b 1;
              i32_const b arm.tag;
              byte b 0x46 (* i32.eq *);
              if_ b None;
              bind_fields arm;
              stmt ctx f b ~parameters ~depth:(depth + 1) arm.body;
              end_ b)
            arms;
          stmt ctx f b ~parameters ~depth fallback)

(* Every Return leaves the function, so the end of a body is unreachable. *)
let definition ctx (d : Erase.definition) ~cache =
  let f =
    {
      code = Buffer.create 256;
      locals = Hashtbl.create 16;
      count = 0;
      i64s = [];
      anyrefs = [];
    }
  in
  let parameters =
    List.map
      (fun index ->
        let n = f.count in
        f.count <- n + 1;
        Hashtbl.replace f.locals index n;
        n)
      d.parameters
  in
  let b = f.code in
  (match cache with
  | Some (global, _) ->
      (* A constant is computed once: the cache holds a one-element array
         after the first call. *)
      global_get b global;
      byte b 0xd1 (* ref.is_null *);
      byte b 0x45 (* i32.eqz *);
      if_ b None;
      global_get b global;
      i32_const b 0;
      gc b 0x0b;
      unsigned b fields_type;
      return_ b;
      end_ b
  | None -> ());
  (* Constants compute their value into a block and store it. *)
  (match cache with
  | Some (global, init) ->
      call b init;
      let result = scratch_any f in
      local_tee b result;
      gc b 0x08;
      unsigned b fields_type;
      unsigned b 1;
      global_set b global;
      local_get b result;
      return_ b
  | None ->
      if d.loops then (
        byte b 0x03 (* loop *);
        byte b 0x40;
        stmt ctx f b ~parameters ~depth:0 d.body;
        end_ b)
      else stmt ctx f b ~parameters ~depth:0 d.body;
      unreachable b);
  end_ b;
  (* Locals after the parameters, grouped by type in index order. *)
  let declared = List.length d.parameters in
  let types =
    List.init (f.count - declared) (fun offset ->
        let n = declared + offset in
        if List.mem n f.i64s then i64 else anyref)
  in
  let groups =
    List.fold_left
      (fun acc t ->
        match acc with
        | (count, t') :: rest when t' = t -> (count + 1, t) :: rest
        | _ -> (1, t) :: acc)
      [] types
    |> List.rev
  in
  let out = Buffer.create (Buffer.length b + 16) in
  vector out groups (fun out (count, t) ->
      unsigned out count;
      byte out t);
  Buffer.add_buffer out b;
  out

(* {1 Readers for the host} *)

let readers =
  let kind =
    let b = Buffer.create 32 in
    byte b 0x00 (* no locals *);
    local_get b 0;
    byte b 0xd1;
    if_ b (Some i32);
    i32_const b 3;
    else_ b;
    local_get b 0;
    gc b 0x14 (* ref.test *);
    signed32 b nat_type;
    if_ b (Some i32);
    i32_const b 0;
    else_ b;
    local_get b 0;
    gc b 0x14;
    signed32 b i31_heap;
    if_ b (Some i32);
    i32_const b 1;
    else_ b;
    i32_const b 2;
    end_ b;
    end_ b;
    end_ b;
    end_ b;
    b
  in
  let simple f =
    let b = Buffer.create 16 in
    byte b 0x00;
    f b;
    end_ b;
    b
  in
  let data_field n b =
    local_get b 0;
    cast_data b;
    gc b 0x02;
    unsigned b data_type;
    unsigned b n
  in
  [
    ("__kind", 1, kind);
    ( "__nat",
      2,
      simple (fun b ->
          local_get b 0;
          unbox_nat b) );
    ( "__bool",
      1,
      simple (fun b ->
          local_get b 0;
          i32_of_bool b) );
    ("__datatype", 1, simple (data_field 0));
    ("__tag", 1, simple (data_field 1));
    ( "__size",
      1,
      simple (fun b ->
          data_field 2 b;
          gc b 0x0f (* array.len *)) );
    ( "__field",
      3,
      simple (fun b ->
          data_field 2 b;
          local_get b 1;
          gc b 0x0b;
          unsigned b fields_type) );
  ]

(* {1 Modules} *)

let emit ~exports program =
  try
    let definitions = Erase.definitions program in
    let ctx =
      {
        indices = Hashtbl.create 64;
        constants = Hashtbl.create 16;
        fields = Hashtbl.create 16;
        records = Hashtbl.create 8;
        slots = Hashtbl.create 16;
        apply = 0;
      }
    in
    let closures = ref [] in
    (* Record fields by name, from every record the program builds or
       splits. A name used at two positions is refused. *)
    let note names =
      Array.iteri
        (fun i field ->
          match Hashtbl.find_opt ctx.fields field with
          | Some j when j <> i ->
              refuse ("the record field " ^ field ^ " at two positions")
          | _ -> Hashtbl.replace ctx.fields field i)
        names
    in
    let rec scan_expr (e : Erase.expr) =
      match e with
      | Erase.Construct (Erase.Record { names; _ }, args) ->
          note names;
          List.iter scan_expr args
      | Erase.Closure (id, args) ->
          if not (Hashtbl.mem ctx.slots id) then (
            Hashtbl.replace ctx.slots id (Hashtbl.length ctx.slots);
            closures := id :: !closures);
          List.iter scan_expr args
      | Erase.Construct (_, args)
      | Erase.Call (_, args)
      | Erase.Primitive (_, args) ->
          List.iter scan_expr args
      | Erase.Apply (fn, args) -> List.iter scan_expr (fn :: args)
      | Erase.Lambda (_, body) -> scan_expr body
      | Erase.Field (record, _) -> scan_expr record
      | Erase.If (c, t, f) -> List.iter scan_expr [ c; t; f ]
      | Erase.Lazy_record (_, values) -> Array.iter scan_expr values
      | Erase.Local _ | Erase.Erased | Erase.Literal _ | Erase.Constant _
      | Erase.Foreign _ ->
          ()
    and scan_stmt (s : Erase.stmt) =
      match s with
      | Erase.Return e -> scan_expr e
      | Erase.Let (_, e, rest) ->
          scan_expr e;
          scan_stmt rest
      | Erase.Switch { kind; arms; default; _ } ->
          List.iter
            (fun (arm : Erase.arm) ->
              if kind = Erase.Record_split then
                note (Array.of_list (List.map snd arm.binds));
              scan_stmt arm.body)
            arms;
          Option.iter scan_stmt default
      | Erase.Literal_switch { arms; default; _ } ->
          List.iter (fun (_, body) -> scan_stmt body) arms;
          scan_stmt default
      | Erase.Again args -> List.iter scan_expr args
      | Erase.Unreachable -> ()
    in
    List.iter (fun (d : Erase.definition) -> scan_stmt d.body) definitions;
    (* Functions: the readers, [apply], one trampoline per closure target,
       the definitions, then one initializer per constant. *)
    let closures = List.rev !closures in
    let reader_count = List.length readers in
    ctx.apply <- reader_count;
    let first_definition = reader_count + 1 + List.length closures in
    List.iteri
      (fun i (d : Erase.definition) ->
        Hashtbl.replace ctx.indices d.id (first_definition + i);
        if d.parameters = [] then
          Hashtbl.replace ctx.constants d.id (Hashtbl.length ctx.constants))
      definitions;
    let first_init = first_definition + List.length definitions in
    let constants =
      List.filter (fun (d : Erase.definition) -> d.parameters = []) definitions
    in
    let bodies =
      List.map
        (fun (d : Erase.definition) ->
          let cache =
            match Hashtbl.find_opt ctx.constants d.id with
            | Some global -> Some (global, first_init + global)
            | None -> None
          in
          (d, definition ctx d ~cache))
        definitions
    in
    let inits =
      List.map
        (fun (d : Erase.definition) -> definition ctx d ~cache:None)
        constants
    in
    (* [apply closure argument] calls the closure's trampoline with its
       captured values and the argument. *)
    let apply =
      let b = Buffer.create 32 in
      byte b 0x00;
      local_get b 0;
      cast b closure_type;
      gc b 0x02;
      unsigned b closure_type;
      unsigned b 1;
      local_get b 1;
      local_get b 0;
      cast b closure_type;
      gc b 0x02;
      unsigned b closure_type;
      unsigned b 0;
      byte b 0x11 (* call_indirect *);
      unsigned b (arity_type 2);
      unsigned b 0;
      end_ b;
      b
    in
    (* A trampoline unpacks the captured values and calls the target. *)
    let trampolines =
      List.map
        (fun id ->
          let d =
            List.find (fun (d : Erase.definition) -> d.id = id) definitions
          in
          let captured = List.length d.parameters - 1 in
          if captured < 0 then refuse "a closure of a constant";
          let b = Buffer.create 32 in
          byte b 0x00;
          for i = 0 to captured - 1 do
            local_get b 0;
            cast b fields_type;
            i32_const b i;
            gc b 0x0b;
            unsigned b fields_type
          done;
          local_get b 1;
          call b (Hashtbl.find ctx.indices id);
          end_ b;
          b)
        closures
    in
    let max_arity =
      List.fold_left
        (fun acc (d : Erase.definition) -> max acc (List.length d.parameters))
        2 definitions
    in
    let reader_type = function
      | "__kind" | "__bool" | "__datatype" | "__tag" | "__size" -> `Int
      | "__nat" -> `Long
      | _ -> `Field
    in
    let base = arity_type (max_arity + 1) in
    let int_type = base and long_type = base + 1 and field_type = base + 2 in
    let output = Buffer.create 4096 in
    Buffer.add_string output "\x00asm\x01\x00\x00\x00";
    (* Types: the field array, constructors, naturals, then functions. *)
    let types = Buffer.create 256 in
    unsigned types (4 + max_arity + 1 + 3);
    byte types 0x5e;
    byte types anyref;
    byte types 0x01;
    byte types 0x5f;
    unsigned types 3;
    byte types i32;
    byte types 0x00;
    byte types i32;
    byte types 0x00;
    byte types 0x64;
    signed32 types fields_type;
    byte types 0x00;
    byte types 0x5f;
    unsigned types 1;
    byte types i64;
    byte types 0x00;
    byte types 0x5f;
    unsigned types 2;
    byte types i32;
    byte types 0x00;
    byte types 0x64;
    signed32 types fields_type;
    byte types 0x00;
    for arity = 0 to max_arity do
      byte types 0x60;
      unsigned types arity;
      for _ = 1 to arity do
        byte types anyref
      done;
      unsigned types 1;
      byte types anyref
    done;
    let function_type params results =
      byte types 0x60;
      vector types params (fun b t -> byte b t);
      vector types results (fun b t -> byte b t)
    in
    function_type [ anyref ] [ i32 ];
    function_type [ anyref ] [ i64 ];
    function_type [ anyref; i32 ] [ anyref ];
    section output 1 types;
    let total =
      reader_count + 1 + List.length closures + List.length definitions
      + List.length constants
    in
    let functions = Buffer.create 256 in
    unsigned functions total;
    List.iter
      (fun (reader, _, _) ->
        unsigned functions
          (match reader_type reader with
          | `Int -> int_type
          | `Long -> long_type
          | `Field -> field_type))
      readers;
    unsigned functions (arity_type 2);
    List.iter (fun _ -> unsigned functions (arity_type 2)) closures;
    List.iter
      (fun (d : Erase.definition) ->
        unsigned functions (arity_type (List.length d.parameters)))
      definitions;
    List.iter (fun _ -> unsigned functions (arity_type 0)) constants;
    section output 3 functions;
    (* One table of the trampolines, for [call_indirect]. *)
    let table = Buffer.create 16 in
    unsigned table 1;
    byte table 0x70 (* funcref *);
    byte table 0x00;
    unsigned table (List.length closures);
    section output 4 table;
    (* Globals: one cache per constant, a nullable field array. *)
    let globals = Buffer.create 64 in
    unsigned globals (Hashtbl.length ctx.constants);
    for _ = 1 to Hashtbl.length ctx.constants do
      byte globals 0x63;
      signed32 globals fields_type;
      byte globals 0x01;
      byte globals 0xd0;
      signed32 globals fields_type;
      end_ globals
    done;
    section output 6 globals;
    (* Exports. *)
    let export_section = Buffer.create 256 in
    let entries =
      List.mapi (fun i (reader, _, _) -> (reader, i)) readers
      @ List.map
          (fun (exported, id) -> (exported, Hashtbl.find ctx.indices id))
          exports
    in
    vector export_section entries (fun b (exported, index) ->
        name b exported;
        byte b 0x00;
        unsigned b index);
    section output 7 export_section;
    let elements = Buffer.create 64 in
    unsigned elements 1;
    byte elements 0x00 (* active, table 0, function indices *);
    i32_const elements 0;
    end_ elements;
    vector elements
      (List.mapi (fun i _ -> reader_count + 1 + i) closures)
      (fun b index -> unsigned b index);
    section output 9 elements;
    (* Code. *)
    let code = Buffer.create 4096 in
    unsigned code total;
    let add body =
      unsigned code (Buffer.length body);
      Buffer.add_buffer code body
    in
    List.iter (fun (_, _, body) -> add body) readers;
    add apply;
    List.iter add trampolines;
    List.iter (fun (_, body) -> add body) bodies;
    List.iter add inits;
    section output 10 code;
    Ok
      {
        bytes = Buffer.contents output;
        records =
          Hashtbl.fold (fun id names acc -> (id, names) :: acc) ctx.records []
          |> List.sort compare;
      }
  with Refuse message -> Error message
