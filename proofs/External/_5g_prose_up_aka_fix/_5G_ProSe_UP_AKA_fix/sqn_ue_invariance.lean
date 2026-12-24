import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Theory
import TamarinDyLean.ProtocolProofs.CounterInvariant
import TamarinDyLean.Replay.Kernel

namespace UP_5G_Prose_authentication_protocol.sqn_ue_invariance
open Tamarin.Semantics

theorem proof : UP_5G_Prose_authentication_protocol.sqn_ue_invariance := by
  intro tr adm θ _ first _ second _ total _ base _ count _ t seen
  have inv := SequenceCounter.invariant (T := UP_5G_Prose_authentication_protocol.deep)
    ["Sqn_UE", "Sqn_UE_Invariance"] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    adm.1 (name := "Sqn_UE_Invariance") (by decide) seen
  exact Msg.cls_eq_iff.mp ((Msg.cls_binary "union" base count).trans inv.symm)

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.sqn_ue_invariance
