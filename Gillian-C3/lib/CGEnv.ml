open Gillian.Monadic
open Gil_syntax
module Combinators = Gillian.Combinators

let init_data = ref Global_env.empty
let set_init_data d = init_data := d

(** [--allocated-functions]: a function of the program has a block *)
let allocated_functions = ref false

module EnvAg = struct
  include Combinators.Agreement

  let execute_action a ins s =
    let open Delayed.Syntax in
    let* res = execute_action a ins s in
    match (a, res) with
    | Load, Error e when can_fix e && !Gillian.Utils.Config.under_approximation
      -> Delayed.vanish ()
    | _ -> Delayed.return res

  let get_fixes _ = []
  let assertions _ = []
end

module M : Combinators.MyMonadicSMemory.S =
  Combinators.Mapper.Make
    (struct
      let action_substitutions = [ ("getdef", "load") ]
      let pred_substitutions = [ ("def", "value") ]
    end)
    (struct
      include Combinators.PMap.MakeOpen (Combinators.PMap.ALocImpl) (EnvAg)

      let empty () : t =
        String_map.fold
          (fun k v acc ->
            Gillian.Combinators.MyUtils.SMap.add k
              (Some (Expr.Lit (Global_env.serialize_def v)))
              acc)
          !init_data Gillian.Combinators.MyUtils.SMap.empty
    end)
