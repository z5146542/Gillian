(** The loops that have an invariant, as the engine is told of them.

    Each command of a procedure carries the list of the loops that it is in, the
    innermost first. The engine reads what a step does from the two lists: it
    enters a loop, leaves some, or stays. At an invariant it takes a step that
    enters the loop to establish the invariant, and one that stays to establish
    it again, which ends the path. So after a jump into the middle of a loop,
    the first arrival at the invariant would end the path, and what follows the
    loop would be proved without a look at it. The engine does not notice that,
    and {!mark} refuses it. *)

open Gil_syntax

(** Why a loop is refused *)
exception Refused of string

let refuse place reason = raise (Refused (place ^ ": " ^ reason))

(** A loop that has an invariant: the [label] of its first command, which is the
    invariant, the [place] of the invariant in the C file, and the steps to take
    before the loop is repeated *)
type invariant = { label : string; place : string; at_back : LCmd.t list }

(** Its commands, from [head] to [last] *)
type loop = { head : int; last : int; place : string; invariant : invariant }

(** The loop ends with the one jump back to its head. Two of them are two loops,
    and an invariant is about one. *)
let commands_of successors head (invariant : invariant) =
  let place = invariant.place in
  let back = ref [] in
  Array.iteri
    (fun i next -> if i >= head && List.mem head next then back := i :: !back)
    successors;
  match !back with
  | [ last ] -> { head; last; place; invariant }
  | [] -> refuse place "the loop after it is never repeated"
  | _ -> refuse place "two loops begin after it, at the same place"

(** Refuses a step to the command [j], from the loops [from] into the loops
    [into], that the engine does not follow or takes for another. *)
let check_step from into j =
  let entered = List.filter (fun l -> not (List.memq l from)) into in
  let left = List.exists (fun l -> not (List.memq l into)) from in
  match (entered, List.find_opt (fun l -> l.head = j) into) with
  | [], None ->
      let inner = List.length from - List.length into in
      if List.exists2 ( != ) (List.filteri (fun i _ -> i >= inner) from) into
      then
        refuse (List.hd into).place
          "the loop after it and another that has an invariant cross"
  | [], Some l when left ->
      refuse l.place
        "a jump back to the loop after it leaves another loop that has an \
         invariant"
  | [], Some _ -> ()
  | [ l ], Some l' when l == l' && not left -> ()
  | l :: _, _ ->
      refuse l.place
        "the program jumps into the loop after it, past the invariant"

(** The commands that may run after each command of [proc] *)
let successors_of (proc : (Annot.Basic.t, string) Proc.t) =
  Array.mapi
    (fun i (_, _, cmd) -> Cmd.successors cmd i)
    (Proc.indexed_of_labeled proc).proc_body

let index_of (proc : (Annot.Basic.t, string) Proc.t) name =
  Option.get
    (Array.find_index (fun (_, label, _) -> label = Some name) proc.proc_body)

(** For each command of [proc]: the names that have a value on every way to it;
    those that have one on some way, with what gives it; and whether it may run
    again. [binds] are the names that a command gives a value to. The jump back
    to one of [heads], the loops that have an invariant, ends a way. *)
let names ~heads ~binds proc =
  let heads = List.map (index_of proc) heads in
  let successors =
    Array.mapi
      (fun i -> List.filter (fun j -> not (j <= i && List.mem j heads)))
      (successors_of proc)
  in
  let module Names = Map.Make (String) in
  (* the names given on every way to a command, those on some, and the commands
     on the ways *)
  let before = Array.map (fun _ -> None) binds in
  let rec visit i ((every, some, on_the_way) as way) =
    let joined =
      match before.(i) with
      | None -> way
      | Some (every', some', on_the_way') ->
          ( List.filter (fun x -> List.mem x every) every',
            Names.union (fun _ place _ -> Some place) some' some,
            List.sort_uniq compare (on_the_way @ on_the_way') )
    in
    let same (every, some, on_the_way) (every', some', on_the_way') =
      List.compare_lengths every every' = 0
      && Names.cardinal some = Names.cardinal some'
      && List.compare_lengths on_the_way on_the_way' = 0
    in
    if not (Option.fold ~none:false ~some:(same joined) before.(i)) then (
      before.(i) <- Some joined;
      let every, some, on_the_way = joined in
      let after =
        ( List.map fst binds.(i) @ every,
          List.fold_left
            (fun some (x, place) -> Names.add x place some)
            some binds.(i),
          List.sort_uniq compare (i :: on_the_way) )
      in
      List.iter (fun j -> visit j after) successors.(i))
  in
  visit 0 ([], Names.empty, []);
  Array.mapi
    (fun i -> function
      | None -> ([], [], false)
      | Some (every, some, on_the_way) ->
          (every, Names.bindings some, List.mem i on_the_way))
    before

let again label = label ^ "_again"

(** The jump [cmd], which goes to [again label] in the place of [label] *)
let retarget (cmd : string Cmd.t) { invariant = { label; _ }; _ } =
  let target l = if l = label then again label else l in
  match cmd with
  | Goto l -> Cmd.Goto (target l)
  | GuardedGoto (e, l, l') -> GuardedGoto (e, target l, target l')
  | cmd -> cmd

(** What stands there: the steps to take, and the jump back *)
let jump_back annot { invariant = { label; at_back; _ }; _ } =
  (annot, Some (again label), Cmd.Skip)
  :: List.map (fun step -> (annot, None, Cmd.Logic step)) at_back
  @ [ (annot, None, Cmd.Goto label) ]

(** [proc] with the loops on each command, where [invariants] are those of the
    loops that have one *)
let mark invariants (proc : (Annot.Basic.t, string) Proc.t) =
  let successors = successors_of proc in
  let loops =
    List.map
      (fun i -> commands_of successors (index_of proc i.label) i)
      invariants
    |> List.sort (fun l l' -> compare l'.head l.head)
  in
  let around i = List.filter (fun l -> l.head <= i && i <= l.last) loops in
  Array.iteri
    (fun i -> List.iter (fun j -> check_step (around i) (around j) j))
    successors;
  let id l = Fmt.str "%s:%s" proc.proc_name l.invariant.label in
  let command i (annot, label, cmd) =
    let annot = Annot.Basic.set_loop_info (List.map id (around i)) annot in
    let ending = List.filter (fun l -> l.last = i) loops in
    (annot, label, List.fold_left retarget cmd ending)
    :: List.concat_map (jump_back annot) ending
  in
  let body = List.concat (List.mapi command (Array.to_list proc.proc_body)) in
  { proc with proc_body = Array.of_list body }
