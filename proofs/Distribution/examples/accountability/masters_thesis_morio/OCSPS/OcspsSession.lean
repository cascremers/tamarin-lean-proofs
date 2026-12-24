import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsVerdict
import TamarinDyLean.ProtocolProofs.LinearStages

namespace OCSPS.Accountability
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Single (ex : Exe) (state : String) := LinearStages.Single (T := deep) ex state (fun _ => True)

theorem oneStart {ex} (ctx : Context ex) : Single ex "State_" := by
  apply LinearStages.fromUniqueOutput ctx.valid _ _ (by decide +kernel)
  intro ep he eq hq i j σ τ a b _ _
  change ep ∈ [(ruleAt 0,conc0 0)] at he
  change eq ∈ [(ruleAt 0,conc0 0)] at hq
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp hq
  have same := ctx.adm.2 deep.restrictions[6] (List.getElem_mem ..) ctx.θ ctx.sorted (tick i) (tick j)
    ⟨(a.firingAt ctx.valid).action (act0 0) (.head _),(b.firingAt ctx.valid).action (act0 0) (.head _)⟩
  have : i+1 = j+1 := by exact_mod_cast (show tick i = tick j from same)
  omega

def edge (before after : String) := (deep.producers after).all (fun (r,_) =>
  decide (r.conclusions.countP (·.name == after) ≤ 1) &&
    r.premises.any (fun f => !f.persistent && f.name == before))

def path : String → List String → Bool
  | _,[] => true
  | start,n::ns => edge start n && path n ns

theorem travel {ex} (ctx : Context ex) (start : String) (route : List String) (one : Single ex start)
    (ok : path start route = true) : Single ex (route.getLastD start) := by
  induction route generalizing start with
  | nil => exact one
  | cons n ns ih =>
    obtain ⟨edgeOK,rest⟩ := Bool.and_eq_true_iff.mp ok
    have next : Single ex n := by
      apply LinearStages.transfer ctx.valid one
      intro ep mem i σ _ _
      obtain ⟨bound,found⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edgeOK ep mem)
      obtain ⟨p,hp,test⟩ := List.any_eq_true.mp found
      obtain ⟨linear,name⟩ := Bool.and_eq_true_iff.mp test
      exact ⟨of_decide_eq_true bound,p,hp,by simpa using linear,beq_iff_eq.mp name,trivial⟩
    have finish := ih n next rest
    cases ns <;> exact finish

def prefixes (name : String) : List String :=
  let suffix := (name.drop 6).toString
  ((List.range suffix.length).map (fun i => "State_" ++ (suffix.take (i+1)).toString)).filter (fun s => !(deep.producers s).isEmpty)

theorem singleControl {ex} (ctx : Context ex) (name : String)
    (ok : path "State_" (prefixes name) = true) (last : (prefixes name).getLastD "State_" = name) : Single ex name :=
  last ▸ travel ctx "State_" (prefixes name) (oneStart ctx) ok

theorem sameControl {ex i j σ τ} (n m : Nat) (ctx : Context ex) (a : Fire ex i (ruleAt n) σ) (b : Fire ex j (ruleAt m) τ)
    (ok : path "State_" (prefixes (arg0 n).name) = true)
    (last : (prefixes (arg0 n).name).getLastD "State_" = (arg0 n).name)
    (hp : arg0 n ∈ (ruleAt n).premises) (hq : arg0 m ∈ (ruleAt m).premises)
    (lp : (arg0 n).persistent = false) (lq : (arg0 m).persistent = false) (eq : (arg0 m).name = (arg0 n).name) : i = j :=
  LinearStages.unique (singleControl ctx _ ok last) a b hp hq lp lq rfl eq trivial trivial

end
end OCSPS.Accountability
