import External.securedrop.Executability.SourceKeys
import TamarinDyLean.ProtocolProofs.ConstructorVerification
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace SecureDrop.SignatureChecks
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
abbrev sym := target .signature
abbrev cols : Columns := ("LongTerm_Source_Key",[0,1,2]) :: SourceKeys.network
abbrev sites := obligations sym cols rules
set_option maxHeartbeats 1500000

private theorem verifyLaws (guard : SignatureGuard E) : (verification sym guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [verification_fst,verification_fst]
    exact respects .signature _ e he σ
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact Bool.not_or_self ..

theorem checked {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (a : Fact TheoryTerm) (mem : a ∈ r.actions)
    (x y : TheoryTerm) (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have law := adm SecureDrop.Eq.deep (List.getElem_mem (l := T.restrictions) (n := 7) (by decide)) θ env.sorted
  have seen := (fire.firingAt valid).action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (law _ (T.built_term SourceKeys.signature.natsyms fire.sorted x hx)
    _ (T.built_term SourceKeys.signature.natsyms fire.sorted y hy) _ seen)

noncomputable def targetKey (data key : C) : SignatureGuard E := by
  classical
  exact fun m k => decide (m = data ∧ k = key)

theorem origin {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (t : TheoryTerm) (selected : t ∈ select cols p) (v : Var) (site : .variable v ∈ (encode sym t).fields)
    {data key : M} (success : cls (.app "verify" [σ v,data,key]) = cls (.app "true" [])) :
    ∃ ep ∈ sites, ∃ ρ u, u < i ∧ Execution.Fired T ex u ep.1 ρ ∧
      value sym (signingGuard (targetKey (cls data) (cls key))) ρ ep.2 ≠ clear := by
  classical
  let g := targetKey (cls data) (cls key)
  have mark := markedOfVerification sym g (verifyLaws g) success (by simp [g,targetKey])
  exact earlier sym (signingGuard g) (respects .signature _) cols valid fire p mem
    (dirtyMarkedVariable (respects .signature _) cols selected site mark)

theorem matched {ρ : GSubst FV PV} {m k : TheoryTerm} {data key : C}
    (hit : value sym (signingGuard (targetKey data key)) ρ (.application [m,k]) ≠ clear) :
    cls (m.inst ρ) = data ∧ cls (pk (k.inst ρ)) = key := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext p
  apply decide_eq_false
  exact fun ⟨mEq,kEq⟩ => no ⟨mEq,(Msg.cls_app "pk" [k.inst ρ]).trans kEq⟩

theorem pkInj {x y : M} (h : cls (pk x) = cls (pk y)) : cls x = cls y :=
  (List.cons.inj (application_fields (target .publicKey) [x] [y] (respects .publicKey _) h)).1

end SecureDrop.SignatureChecks
