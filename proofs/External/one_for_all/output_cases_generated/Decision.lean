import External.one_for_all.output_cases_generated.Unnumbered
import TamarinDyLean.ProtocolProofs.FiringOrigin

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation

def OnlyAt (tr : Trace FV PV E) (t : Rat) (a b result : M) : Prop :=
  ∀ xs, observed tr "VerifyAgg" xs t → xs = [cls a, cls b, cls result]

theorem onlyAtOfFiring {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (only : r.actions.filter (·.name == "VerifyAgg") = [p])
    {a b result : M} (args : (p.inst E σ).args = [cls a, cls b, cls result]) : OnlyAt tr t a b result := by
  intro xs h
  obtain ⟨pat, hp, same⟩ := List.mem_map.mp (fire.actionsAt h)
  have name : pat.name = "VerifyAgg" := congrArg (fun f : GFact FV PV E => f.name) same
  have found : pat ∈ [p] := only ▸ (List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr name⟩)
  obtain rfl := List.mem_singleton.mp found
  exact (congrArg (fun f : GFact FV PV E => f.args) same).symm.trans args

theorem registration {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "Ltk") {key : M}
    (arg : (p.inst E σ).args[1]? = some (cls key)) :
    ∃ prior, observed tr "RegisterHonestKey" [cls (pk key)] prior := by
  obtain ⟨ep, he, τ, prior, _, init, eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := (congrArg (fun f : GFact FV PV E => f.args[1]?) eq).trans arg
  have seen := init.action sourceTheory.rules[0].actions[0] (List.getElem_mem ..)
  change observed tr "RegisterHonestKey" [cls (pk (τ ⟨"ltkA",.fresh⟩))] prior at seen
  have replace : cls (pk (τ ⟨"ltkA",.fresh⟩)) = cls (pk key) := unaryCong "pk" (Option.some.inj same)
  exact ⟨prior, replace ▸ seen⟩

def Fault (tr : Trace FV PV E) (si m key : M) : Prop :=
  (¬ EqE E si (sign m key)) ∨ ¬ ∃ u, observed tr "RegisterHonestKey" [cls (pk key)] u

theorem falseConflict {tr : Trace FV PV E} (adm : sourceTheory.IsAdmissibleTrace tr)
    (θ : Valuation FV PV) (hθ : θ.RespectsSorts sourceTheory.sig) {t : Rat} {a b : M}
    (ba : a.Built sourceTheory.sig) (bb : b.Built sourceTheory.sig) (only : OnlyAt tr t a b falsity)
    (event : observed tr "VerifyAgg" [cls a,cls b,cls falsity] t) :
    (∃ si nr sr m key mr : M, cls (agg (union (pair si nr) sr)) = cls a ∧
      cls (union (triple m key nr) mr) = cls b ∧ Fault tr si m key) ∨
    (∃ si nr m key : M, cls (agg (pair si nr)) = cls a ∧
      cls (triple m key nr) = cls b ∧ Fault tr si m key) := by
  have law := adm.2 testcases.Verification_Correctness_morePrecise.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 0) (by decide)) θ hθ
  rcases law a ba b bb t event with first | second
  · obtain ⟨si,_,nr,_,sr,_,m,_,key,_,mr,_,seen,bad⟩ := first
    have equality := fields (only _ seen)
    exact Or.inl ⟨si,nr,sr,m,key,mr,equality.1,equality.2.1,bad⟩
  · obtain ⟨si,_,nr,_,m,_,key,_,seen,bad⟩ := second
    have equality := fields (only _ seen)
    exact Or.inr ⟨si,nr,m,key,equality.1,equality.2.1,bad⟩

theorem noFault {tr : Trace FV PV E} {s m k m₀ k₀ : M}
    (hs : cls s = cls (sign m₀ k₀)) (hm : cls m = cls m₀) (hk : cls k = cls k₀)
    (registered : ∃ t, observed tr "RegisterHonestKey" [cls (pk k₀)] t) : ¬ Fault tr s m k := by
  rintro (wrong | missing)
  · apply wrong
    exact Msg.cls_eq_iff.mp (hs.trans (Msg.cls_eq_iff.mpr ((EqE.cong "sign" [] [k₀] (Msg.cls_eq_iff.mp hm.symm)).trans
      (EqE.cong "sign" [m] [] (Msg.cls_eq_iff.mp hk.symm)))))
  · apply missing
    obtain ⟨t,record⟩ := registered
    exact ⟨t, (unaryCong "pk" hk).symm ▸ record⟩

end testcases.Aggregate
