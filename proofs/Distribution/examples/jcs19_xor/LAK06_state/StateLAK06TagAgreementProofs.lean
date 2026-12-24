import Distribution.examples.jcs19_xor.LAK06_state.Theory
import Distribution.Shared.LAK06.StateAgreementInvariant

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state.TagAgreement

theorem noninjectiveagreementTAG_proof : noninjectiveagreementTAG := by
  intro tr hr _ _ t i committed
  obtain ⟨trP,rfl,inv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨_,_,_,witness⟩ := act_inv inv committed
  obtain ⟨j,run⟩ := witness t rfl
  rw [Trace.erase_prefix] at run
  exact ⟨j,(actionAt_prefix run).2⟩

end LAK06_state.TagAgreement
