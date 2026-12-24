import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Theory
import TamarinDyLean.ProtocolProofs.CounterInvariant
import TamarinDyLean.Replay.Kernel

namespace CP_5G_Prose_authentication_protocol.sqn_HN_invariance
open Tamarin.Semantics

theorem proof : CP_5G_Prose_authentication_protocol.sqn_HN_invariance := by
  intro tr adm θ _ first _ second _ total _ base _ count _ t seen
  have inv := SequenceCounter.invariant (T := CP_5G_Prose_authentication_protocol.deep)
    ["Sqn_HN", "Sqn_HN_Invariance"] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    adm.1 (name := "Sqn_HN_Invariance") (by decide) seen
  exact Msg.cls_eq_iff.mp ((Msg.cls_binary "union" base count).trans inv.symm)

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.sqn_HN_invariance
