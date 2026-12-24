import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.ACXorLAK06State
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.AcStateLAK06Commands
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state.NamedAgreement

run_cmd AcStateLAK06Commands.reuse .algebra "#tamarin_proof_traces" "end LAK06_state"
run_cmd AcStateLAK06Commands.reuse .invariant "run_cmd StateLAK06Commands.reuse .invariant" "run_cmd StateLAK06Commands.reuse .invariant \"theorem hashNode"
run_cmd AcStateLAK06Commands.reuse .named "theorem hashNode" "run_cmd AcLAK06Commands.reuse .invariant \"private theorem rolesDistinct"
run_cmd AcLAK06Commands.reuse .invariant "private theorem rolesDistinct" "private theorem noSecret"
run_cmd AcLAK06Commands.reuse .invariant "private theorem partInvariant" "theorem setup_ok"
run_cmd AcStateLAK06Commands.reuse .invariant "private theorem noSecret" "theorem tag_ok"
run_cmd AcStateLAK06Commands.reuse .printed "/-- Reordering" "theorem noninjectiveagreementTAG_proof"

theorem noninjectiveagreementTAG_proof : noninjectiveagreementTAG := by
  intro tr hr _ _ t i committed
  obtain ⟨trP,rfl,inv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨_,_,_,witness⟩ := act_inv inv committed
  obtain ⟨j,run⟩ := witness t rfl
  rw [Trace.erase_prefix] at run
  exact ⟨j,(actionAt_prefix run).2⟩

end LAK06_state.NamedAgreement
