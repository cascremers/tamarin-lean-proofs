import External.matter_case.case.Variants.LKGT.Theory
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

namespace MatterCASE.lkgt_safe_after_clock_catchup_R
open Tamarin.Semantics

theorem proof : MatterCASE.lkgt_safe_after_clock_catchup_R := by
  intro tr adm θ hθ rNid h0 iNid h1 fid _ iEphpK _ rEphpK _ sk _ i k events
  have used := Theory.coaction_prefix adm.1 "Commit_R" "UseValid" 2 (by decide +kernel) events.1
  have clock := adm.2 MatterCASE.check_with_own_clock.deep
    (List.getElem_mem (l := MatterCASE.deep.restrictions) (n := 3) (by decide)) θ hθ
  exact clock rNid h0 iNid h1 i k ⟨used,events.2⟩

#tamarin_check_axioms proof
end MatterCASE.lkgt_safe_after_clock_catchup_R
