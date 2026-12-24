import External.tls13_draft21.proofs.auth_helpers.Theory
import External.tls13_draft21.Shared.Handshake.Finished
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.AllocationSeparation
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.SignatureExecution

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TLS13Draft21.Marks
open Tamarin.Semantics
abbrev E := sig.equations
abbrev B := TLS_13_auth_helpers.deep
abbrev R := B.rules
abbrev rules := B.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev G := GFact FV PV E
abbrev Sub := GSubst FV PV
abbrev fresh (σ : Sub) (s : String) := σ ⟨s,.fresh⟩
abbrev pub (σ : Sub) (s : String) := σ ⟨s,.pub⟩
abbrev v (σ : Sub) (s : String) := σ ⟨s,.msg⟩
abbrev pk (a : M) : M := .app "pk" [a]
abbrev lit (x : String) := Transcript.lit x
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)

def cancel (i j : Nat) : Equation :=
  ⟨.app "unmask" [.app "mask" [.var 0,.var 1],.var i],.var j⟩

private theorem eqs (e : Equation) (h : e ∈ E) :
    e ∈ Exposure.equations ∨ e = cancel 0 1 ∨ e = cancel 1 0 :=
  (show ∀ x ∈ E, x ∈ Exposure.equations ∨ x = cancel 0 1 ∨ x = cancel 1 0 by decide +kernel) e h

private theorem cancelA (x y : Bool) : ((x ^^ y) ^^ x) = y := by revert x y; decide

theorem secrets (tag : Nat) : (Exposure.model tag).Respects E := by
  intro e he σ
  rcases eqs e he with h | rfl | rfl
  · exact Exposure.respects (E := Exposure.equations) (fun _ m => m) tag e h σ
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact cancelA ..
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact Exposure.bitCancelRight ..

open SignatureOccurrence in
theorem signatures (guard : Marker E) : (SignatureOccurrence.model guard).Respects E := by
  intro e he σ
  rcases eqs e he with h | h
  · exact respects_standard guard he h σ
  apply Prod.ext
  · rw [SignatureOccurrence.payload,SignatureOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  rcases h with rfl | rfl
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact cancelA ..
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact Exposure.bitCancelRight ..

open SignatureOccurrence in
theorem checks (guard : Marker E) : (verification guard).Respects E := by
  intro e he σ
  rcases eqs e he with h | h
  · exact verification_respects_standard guard he h σ
  apply Prod.ext
  · rw [verification_fst,verification_fst]
    exact signatures _ e he σ
  rcases h with rfl | rfl
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact cancelA ..
  · funext p
    change Bool.xor (Bool.xor _ _) _ = _
    exact Exposure.bitCancelRight ..

open SignatureOccurrence in
theorem verified (guard : Marker E) (s m k : M)
    (checked : cls (.app "verify" [s,m,k]) = cls (.app "true" []))
    (selected : guard (cls m) (cls k) = true) :
    ((SignatureOccurrence.model (byPublicKey guard)).eval s).2 [] = true := by
  have eq := congrFun (congrArg Prod.snd ((verification guard).sound
    (checks guard) (Msg.cls_eq_iff.mp checked))) []
  change (!(guard ((verification guard).eval m).1.1 ((verification guard).eval k).1.1) ||
    ((verification guard).eval s).1.2 []) = true at eq
  simpa only [verification_fst,SignatureOccurrence.payload,selected,Bool.not_true,Bool.false_or] using eq

#tamarin_check_axioms verified
#tamarin_check_axioms secrets
end TLS13Draft21.Marks
