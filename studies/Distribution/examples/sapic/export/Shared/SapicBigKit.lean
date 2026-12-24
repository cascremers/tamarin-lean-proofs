/-
  Tactics for the label proofs of the large SAPIC models (`Distribution/examples/sapic/export/`;
  design document §14 item 31).

  A SAPIC translation has one state fact per process position, and its rules mostly pass their
  state on. The proofs state each fact's invariant as a conjunction of atoms (a value is
  publishable, a key is secret with a usage, an action is logged), so most rule obligations only
  move atoms from the premises to the conclusions. These tactics do that bookkeeping:
  * `split_hyps`: splits every hypothesis that is a conjunction or an existential, after unfolding
    the invariants of facts and actions (`FactInv.inv`, `ActInv.inv`) and `match`es on facts; atoms
    (definitions such as `Bytes.Publishable` or a protocol's own predicates) are kept whole;
  * `split_conj`: splits the goal the same way, into one goal per atom.
-/
import TamarinDyLean.ProtocolProofs.TraceInv

set_option autoImplicit false

namespace Tamarin.SapicBig

open Lean Meta Elab Tactic

/-- Unfold a fact or action invariant (an instance's projection, reducible), or a `match` application, to
    its weak head normal form with the transparency of instances: atoms such as `Bytes.Publishable` stay. -/
private def unfoldInv (ty : Expr) : MetaM Expr := do
  let ty := ty.consumeMData.headBeta
  let f := ty.getAppFn
  if f.isConstOf ``Tamarin.FactInv.inv || f.isConstOf ``Tamarin.ActInv.inv then
    whnfI ty
  else if let .const n _ := f then
    if (← isMatcher n) then whnfI ty else pure ty
  else pure ty

private partial def splitHypsCore (g : MVarId) : MetaM MVarId := g.withContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty0 ← instantiateMVars ldecl.type
    let ty ← unfoldInv ty0
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
      let g ← g.replaceLocalDeclDefEq ldecl.fvarId ty
      let gs ← g.cases ldecl.fvarId
      if h : gs.size = 1 then
        return ← splitHypsCore gs[0].mvarId
      else
        return g
    else if ty != ty0 then
      return ← splitHypsCore (← g.replaceLocalDeclDefEq ldecl.fvarId ty)
  return g

/-- Split every conjunction and existential among the hypotheses (after unfolding fact and action
    invariants and `match`es), recursively. -/
elab "split_hyps" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← splitHypsCore g]

private partial def splitConjCore (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← unfoldInv (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let g ← g.replaceTargetDefEq ty
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM splitConjCore).flatten
  else if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  else
    return [← g.replaceTargetDefEq ty]

/-- Split the goal into its atoms: conjunctions (after unfolding fact and action invariants and
    `match`es); `True` is closed. -/
elab "split_conj" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← splitConjCore g)

/-- Succeeds iff the goal is `P … x tr` (such as `x.Publishable tr`) with `x` an application of the
    constant `c` (such as `Tamarin.app` or `Tamarin.tuple`): a cheap test before a lemma whose
    conclusion would otherwise be unified with a variable by unfolding. -/
elab "guard_arg_head " c:ident : tactic => do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let args := ty.getAppArgs
  if args.size < 2 then throwError "guard_arg_head: no argument"
  let x := args[args.size - 2]!.consumeMData
  let n ← realizeGlobalConstNoOverload c
  unless x.getAppFn.isConstOf n do throwError "guard_arg_head: not an application of {n}"

/-- Succeeds iff the goal is `P … x tr` with `x = Tamarin.app sig "f" args` for the symbol `f`. -/
elab "guard_app_sym " f:str : tactic => do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let args := ty.getAppArgs
  if args.size < 2 then throwError "guard_app_sym: no argument"
  let x := args[args.size - 2]!.consumeMData
  unless x.getAppFn.isConstOf ``Tamarin.app do throwError "guard_app_sym: not an application"
  let xs := x.getAppArgs
  unless xs.size ≥ 2 && xs[xs.size - 2]!.consumeMData == mkStrLit f.getString do
    throwError "guard_app_sym: not an application of {f.getString}"

end Tamarin.SapicBig
