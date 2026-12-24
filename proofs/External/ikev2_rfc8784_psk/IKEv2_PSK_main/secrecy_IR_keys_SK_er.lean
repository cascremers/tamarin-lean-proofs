import External.ikev2_rfc8784_psk.IKEv2_PSK_main.InitialTrafficKeys

namespace IKEv2PSK_main.secrecy_IR_keys_SK_er
open Tamarin.Semantics GroundExecution InitialTrafficKeys

theorem refutation : ¬ IKEv2PSK_main.secrecy_IR_keys_SK_er := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have hidden := claim (actionsTrace steps) admissible θ b.sorted initiator.term initiator.built
    responder.term responder.built (preshared "d").term (preshared "d").built
    (traffic "ai").term (traffic "ai").built (traffic "ar").term (traffic "ar").built
    (traffic "ei").term (traffic "ei").built (traffic "er").term (traffic "er").built
    (preshared "pi").term (preshared "pi").built (preshared "pr").term (preshared "pr").built 30 made
  exact hidden observedER

#tamarin_check_axioms refutation
end IKEv2PSK_main.secrecy_IR_keys_SK_er
