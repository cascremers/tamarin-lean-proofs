import External.matter_case_accurate_clock.case.Theory
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.Replay.Kernel

namespace MatterCASE.attack_expired_key_I_R
open Tamarin.Semantics GroundExecution

theorem refutation : ¬ MatterCASE.attack_expired_key_I_R := by
  rintro ⟨tr, adm, claim⟩
  let b : GroundBindings MatterCASE.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨node, hn, peer, hp, fid, _, pi, _, pr, _, rand, _, hash, _,
      i, e, k, _, seen, _, expired, _, ek, ki, _⟩ := claim θ b.sorted
  have used := Theory.coaction_prefix adm.1 "Commit_I" "UseValid" 2 (by decide +kernel) seen
  have clock := adm.2 MatterCASE.peer_not_expired.deep
    (List.getElem_mem (l := MatterCASE.deep.restrictions) (n := 3) (by decide)) θ b.sorted
  have ie := clock node hn peer hp e i ⟨expired, used⟩
  exact Rat.lt_irrefl (Std.lt_trans ie (Std.lt_trans ek ki))

#tamarin_check_axioms refutation
end MatterCASE.attack_expired_key_I_R
