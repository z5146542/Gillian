(** The node layer at capabilities ([CheriNode.v]) *)

open Gil_syntax
open Monadic
include Cse_states.Node.Make (ListPayload)

let is_chunk ch = function
  | Expr.Lit (String str) -> String.equal str (Chunk.to_string ch)
  | _ -> false

(** Whether the path allows [test]. The question may record a type for what it
    asks of, so it is put to a copy of the path. *)
let possible : Expr.t -> bool Delayed.t = function
  | Lit (Bool answer) -> Delayed.return answer
  | test ->
      Delayed.of_resolver (fun ~curr_pc ->
          let answer = FOSolver.sat ~pc:(Pc.copy curr_pc) test in
          Delayed.resolve ~curr_pc (Delayed.return answer))

(** Whether the path says that [test] holds. One that contradicts itself, which
    the engine may not have dropped yet, says so of every test. *)
let known : Expr.t -> bool Delayed.t = function
  | Lit (Bool answer) -> Delayed.return answer
  | test -> Delayed.map (possible (Expr.Infix.not test)) not

(** The elements that an array of [count] elements [xs] states one by one: all
    of a list that is written out, and as many of any other list as the count
    says, if that is a literal. *)
let stated_elements count xs =
  let open Delayed.Syntax in
  let* xs = Delayed.reduce xs in
  match xs with
  | EList es -> Delayed.return es
  | Lit (LList ls) -> Delayed.return (List.map (fun l -> Expr.Lit l) ls)
  | _ -> (
      let* count = Delayed.reduce count in
      match count with
      | Lit (Int n) ->
          List.init
            (max 0 (Z.to_int n))
            (fun k -> Delayed.reduce (Expr.list_nth xs k))
          |> Delayed.all
      | _ -> Delayed.return [])

(** Whether the path says that [v] has the form of a program's capability, and
    does not say so because it contradicts itself. The length has a question of
    its own, asked of a list: in one formula with the type's, the engine takes a
    value of which nothing is known for a list. *)
let program_form v =
  let open Delayed.Syntax in
  let* list = known (CapValue.has_type v ListType) in
  if not list then Delayed.return false
  else
    let twelve = CapValue.has_length v 12 in
    let* allowed = possible twelve in
    if allowed then known twelve else Delayed.return false

(** The two resources below are refused by name, since the memory would
    otherwise hold something else than the specification seems to say.

    {1 The program's form}

    A program's capability is a list of twelve elements, the memory's one of ten
    ([CheriOperations]). The Rocq has the memory's alone, and any value that
    does not fit its chunk is held as undefined ([UndefinedSingle.v] [encode]).
    A value that the path knows to be a list of twelve is one that a
    specification took from a program's variable, so it is refused in a cell of
    the capability's chunk and as an element of an array there. Every other
    value that does not fit is held as undefined.

    {1 An array of bytes}

    An array of bytes that a specification states holds integers and undefined
    bytes here. In the Rocq one of a known length may hold fragments of
    capabilities too ([byte_array_held]), and the library's node, which has no
    such array, would lose those cases without a word. So the array is refused
    by name if the path lets one of its elements be a fragment. Elements that
    are known to be integers or undefined pass, and so does an array of the
    class [{{ "int" }}], which says that all are integers.

    Each element has a question of its own: in one formula with another's test,
    an element that is an integer would make the whole of it false. *)
let produce (pred : Cse_states.Sigs.node_pred) ~lo ~ins ~outs =
  let open Delayed.Syntax in
  let go () = produce pred ~lo ~ins ~outs in
  let is_cap_chunk = is_chunk CheriConfig.cap_chunk in
  let rec refuse_program_form = function
    | [] -> go ()
    | v :: vs ->
        let* refused = program_form v in
        if refused then
          failwith
            "CheriNode.produce: a cell of the memory is given a capability in \
             the program's form, a list of 12 elements; the memory's form is a \
             list of 10, which i__whole of logic_cap.gil gives beside it, and \
             NULL is the integer 0"
        else refuse_program_form vs
  in
  match (pred, ins, outs) with
  | (Single, [ ch ], [ v ] | Part, ch :: _, [ v ]) when is_cap_chunk ch ->
      let* v = Delayed.reduce v in
      refuse_program_form [ v ]
  | Array, count :: ch :: _, [ xs ] when is_cap_chunk ch ->
      let* es = stated_elements count xs in
      refuse_program_form es
  | Array, [ Expr.Lit (Int count); ch ], [ xs ] when is_chunk Mint8unsigned ch
    ->
      let count = max 0 (Z.to_int count) in
      let rec asks k =
        if k = count then go ()
        else
          let* fragment =
            possible (CapValue.is_fragment (Expr.list_nth xs k))
          in
          if fragment then
            failwith
              "CheriNode.produce: an array of bytes that may hold a fragment \
               of a capability is not covered; the class {{ \"int\" }} says \
               that its elements are integers"
          else asks (k + 1)
      in
      asks 0
  | _ -> go ()
