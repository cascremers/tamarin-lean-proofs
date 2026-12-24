import Distribution.examples.regression.trace.manual_variant_invalid_member.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.SymmetricAlgebra
import TamarinDyLean.Replay.Kernel

namespace ManualVariantInvalidMember
open Tamarin.Semantics GroundExecution

/-- Return the ciphertext to the ordinary decrypting member, then send
the recovered plaintext. The key-output member is never used. -/
private def steps : List (Application deep) :=
  let c : Value deep.sig := .app "senc" [.fresh 1,.fresh 0] (by decide)
  [fresh deep 0, GroundBindings.protocolStep deep 0 (by decide) {fresh := [("k",0)]},
   fresh deep 1, GroundBindings.protocolStep deep 1 (by decide) {fresh := [("k",0),("m",1)]},
   observe deep c, send deep c,
   GroundBindings.protocolStep deep 3 (by decide) {messages := [("k.1",.fresh 0),("z.2",.fresh 1)]},
   observe deep (.fresh 1), send deep (.fresh 1)]

theorem secrecy_refutation : ¬ secrecy := by
  intro h
  have valid : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) := by
    apply isTrace_distinctFresh (by decide +kernel) (by decide +kernel)
    intro i j eq
    exact Term.fresh.inj (symmetricAlgebra.sound (symmetricAlgebra_respects (E := deep.sig.equations)
      (by decide +kernel)) (Msg.cls_eq_iff.mp eq))
  have adm : deep.IsAdmissibleTrace (actionsTrace steps) := ⟨valid,by intro r hr; contradiction⟩
  let b : GroundBindings deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  apply h _ adm θ b.sorted (.fresh 1) (.fresh 1) (4 : Nat)
  · exact ⟨4,rfl,⟨by decide,by decide +kernel⟩,.head _⟩
  · exact ⟨(9 : Nat),9,rfl,⟨by decide,by decide +kernel⟩,.head _⟩

#tamarin_check_axioms secrecy_refutation
end ManualVariantInvalidMember
