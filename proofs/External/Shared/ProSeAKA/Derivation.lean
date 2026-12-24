import External.Shared.ProSeAKA.Registration
import TamarinDyLean.ProtocolProofs.ConstructorSchedule

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence Exposure
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def columns (m : Variant) (excluded : List (String × Nat) := []) : Columns :=
  ((allRules m).flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
    (p.name,(List.range p.args.length).filter fun i => !(excluded.contains (p.name,i)))

structure Context (m : Variant) (ex : m.Exe) where
  valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules
  owner : GSubst FV PV
  enrolled : Record m ex owner
  quiet : Uncompromised m ex owner

variable {m : Variant} {ex : m.Exe} (C : Context m ex)

noncomputable def Context.keyGuard : Guard m.equations := by
  classical
  exact fun xs => decide (xs[0]? = some (m.cls (fr C.owner "k")))

theorem Context.ckPrivate : Protected ex (observe "f3") C.keyGuard (cryptoLaws m _ (by decide) _) (columns m) := by
  classical
  apply protect C.valid
  intro ep he j τ fire
  cases m with
  | cp =>
    change ep ∈ [((allRules .cp)[56],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
    obtain rfl := List.mem_singleton.mp he
    funext path
    change decide (some (Variant.cp.cls (v τ "x1")) = some (Variant.cp.cls (fr C.owner "k"))) = false
    apply decide_eq_false
    exact fun eq => unavailable C.valid C.enrolled C.quiet fire (allRules .cp)[56].premises[0] (List.getElem_mem ..) rfl eq
  | up =>
    change ep ∈ [((allRules .up)[50],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
    obtain rfl := List.mem_singleton.mp he
    funext path
    change decide (some (Variant.up.cls (v τ "x1")) = some (Variant.up.cls (fr C.owner "k"))) = false
    apply decide_eq_false
    exact fun eq => unavailable C.valid C.enrolled C.quiet fire (allRules .up)[50].premises[0] (List.getElem_mem ..) rfl eq

noncomputable def Context.ck : Layer m.theory ex := baseLayer C.ckPrivate

def seedColumns (m : Variant) := columns m (match m with
  | .cp => []
  | .up => [("St_1_HN",14),("St_2_UE",16)])

/-- CK occurs at the left of the input key pair. In the user-plane variant
the first derived key can also be held in two private protocol-state slots. -/
noncomputable def Context.seed : Layer m.theory ex :=
  C.ck.derive C.valid (observe "KDF") (seedColumns m) 0 [false] (cryptoLaws m _ (by decide) _) (by
    change (obligations (observe "KDF") (seedColumns m) (allRules m)).all (fun ep => checkedInputs (fromPremises (observe "f3") (columns m)) 0 ep.1 ep.2) = true
    cases m <;> decide +kernel)

/-- In the control plane both the authentication key and its separate AUSF
sibling are derived from the first KDF result. Neither is sent as a field. -/
noncomputable def Context.cpKeys {ex : Variant.cp.Exe} (C : Context .cp ex) : Layer Variant.cp.theory ex :=
  C.seed.derive C.valid (observe "KDF") (columns .cp) 0 [] (cryptoLaws .cp _ (by decide) _) (by
    change (obligations (observe "KDF") (columns .cp) (allRules .cp)).all (fun ep => checkedInputs
      (nestedCheck (observe "KDF") (seedColumns .cp) (checkedInputs (fromPremises (observe "f3") (columns .cp)) 0)) 0 ep.1 ep.2) = true
    decide +kernel)

end CorpusLarge.Prose.Derivation
