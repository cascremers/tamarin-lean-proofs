import External.ikev2_rfc8784_psk.IKEv2_PSK_main.PresharedKeys
import TamarinDyLean.Replay.Kernel

namespace IKEv2PSK_main.secrecy_IR_new_keys_SK_ei
open Tamarin.Semantics IKEv2PSK_main.PresharedKeys

theorem proof : IKEv2PSK_main.secrecy_IR_new_keys_SK_ei := by
  intro tr adm θ _ msg_I _ msg_R _ msg_SK_d _ msg_SK_ai _ msg_SK_ar _ msg_SK_ei _ msg_SK_er _ time_i seen ⟨j,known⟩
  change tr.actionOccursAt (row "NewKeysMade" [cls msg_I, cls msg_R, cls msg_SK_d, cls msg_SK_ai, cls msg_SK_ar, cls msg_SK_ei, cls msg_SK_er]) time_i at seen
  exact neverKnown adm.1 seen (x := cls msg_SK_er) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) known

#tamarin_check_axioms proof
end IKEv2PSK_main.secrecy_IR_new_keys_SK_ei
