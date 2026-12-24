import External.matter_case_accurate_clock.case.Theory
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

namespace MatterCASE.no_commit_after_peer_expiry_I
open Tamarin.Semantics

theorem proof : MatterCASE.no_commit_after_peer_expiry_I := by
  intro tr adm θ sorted node hn peer hp fid _ data _ i e events
  have used := Theory.coaction_prefix adm.1 "Commit_I" "UseValid" 2 (by decide +kernel) events.1
  have clock := adm.2 MatterCASE.peer_not_expired.deep
    (List.getElem_mem (l := MatterCASE.deep.restrictions) (n := 3) (by decide)) θ sorted
  exact clock node hn peer hp e i ⟨events.2, used⟩

#tamarin_check_axioms proof
end MatterCASE.no_commit_after_peer_expiry_I
