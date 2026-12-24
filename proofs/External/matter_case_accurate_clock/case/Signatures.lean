import External.matter_case_accurate_clock.case.FabricKeys
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace MatterCASE.Signatures
open Tamarin.Semantics GroundExecution Ephemeral FabricKeys SignatureOccurrence
set_option maxHeartbeats 1500000
abbrev pk (m : M) : M := .app "pk" [m]
abbrev pair (a b : M) : M := .app "pair" [a,b]
abbrev triple (a b c : M) := pair a (pair b c)
abbrev share (x : M) : M := .app "exp" [.pub "g".toUTF8,x]
abbrev sites := obligations rules

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

private theorem extended {e} (he : e ∈ E) : e ∈ Exposure.equations ++ [T.sig.rules[3]] := by
  exact (by decide +kernel : ∀ a ∈ E, a ∈ Exposure.equations ++ [T.sig.rules[3]]) e he

theorem symbolSound {name : String} (names : name ∈ ["pk","h","kdf","hmac"]) (g : ConstructorOccurrence.Guard E) :
    (ConstructorOccurrence.model name g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at names he
    rcases names with rfl | rfl | rfl | rfl <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact Bool.xor_comm ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

theorem injectivePk {x y : M} (eq : cls (pk x) = cls (pk y)) : cls x = cls y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "pk" [x] [y] (symbolSound (by decide) _) eq)).1

private theorem sigSound (g : Marker E) : (model g).Respects E := by
  intro e he σ
  rcases List.mem_append.mp (extended he) with std | ext
  · exact respects_standard g he std σ
  · obtain rfl := List.mem_singleton.mp ext
    apply Prod.ext
    · rw [payload,payload]
      exact Msg.cls_eq_iff.mpr (.inst he σ)
    · rfl

private theorem verifySound (g : Marker E) : (verification g).Respects E := by
  intro e he σ
  rcases List.mem_append.mp (extended he) with std | ext
  · exact verification_respects_standard g he std σ
  · obtain rfl := List.mem_singleton.mp ext
    apply Prod.ext
    · rw [verification_fst,verification_fst]
      exact sigSound _ _ he σ
    · rfl

theorem checked {ex : Execution FV PV E} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (a : Fact TheoryTerm) (mem : a ∈ r.actions)
    (x y : TheoryTerm) (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have seen := (fire.firingAt valid).action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) _ seen)

theorem origin {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (z : Var)
    (t : TheoryTerm) (arg : t ∈ p.args) (visible : .variable z ∈ (encode t).fields) {data pubKey : M}
    (success : cls (.app "verify" [σ z,data,pubKey]) = cls (.app "true" [])) :
    ∃ ep ∈ sites, ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧
      value (byPublicKey (exactPair (cls data) (cls pubKey))) τ ep.2 ≠ Exposure.clear := by
  classical
  let g := exactPair (cls data) (cls pubKey)
  have bit := congrFun (congrArg Prod.snd ((verification g).sound (verifySound g) (Msg.cls_eq_iff.mp success))) []
  change (!(g ((verification g).eval data).1.1 ((verification g).eval pubKey).1.1) ||
    ((verification g).eval (σ z)).1.2 []) = true at bit
  simp only [verification_fst,payload,show g (cls data) (cls pubKey) = true by simp [g,exactPair],
    Bool.not_true,Bool.false_or] at bit
  apply earlierIn _ (sigSound _) valid fire p hp
  intro clean
  have clear := visible_clear (sigSound (byPublicKey g)) σ arg visible clean
  exact Bool.noConfusion (bit.symm.trans (congrFun clear []))

theorem matched {m k : Ephemeral.Q} {τ : GSubst FV PV} {v w : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) τ (.signature v w) ≠ Exposure.clear) :
    cls (v.inst τ) = m ∧ cls (pk (w.inst τ)) = k := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext p
  change decide (_ ∧ MsgE.applySym "pk" [_] = k) = false
  apply decide_eq_false
  exact fun ⟨msg,key⟩ => no ⟨msg,(Msg.cls_app "pk" [w.inst τ]).trans key⟩

end MatterCASE.Signatures
