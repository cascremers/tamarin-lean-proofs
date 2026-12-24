import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace CP_5G_Prose_authentication_protocol
open Tamarin.Semantics CausalPredecessor

theorem sqn_HN_src.proof : sqn_HN_src := by
  intro tr admissible θ _ HN _ supi _ Sqn _ sqn_root _ count _ time_i event
  let cls (m : Msg FV PV) := m.cls CP_5G_Prose_authentication_protocol.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments CP_5G_Prose_authentication_protocol.deep ⟨"Sqn_Create", false, some [0, 1, 2]⟩ ⟨"Sqn_HN_Invariance", false, some [1, 0, 3]⟩
      [⟨"St_1_HN", false, some [1, 0, 8]⟩,
      ⟨"Ltk_Sym", true, some [0, 1, 3]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls supi, cls HN, cls sqn_root]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls supi, cls HN, cls sqn_root] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"Sqn_Create", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms sqn_HN_src.proof
end CP_5G_Prose_authentication_protocol
