import Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.Theory
import Distribution.Shared.StateLAK06Commands
import Distribution.Shared.PrintedStateLAK06Copies
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state_attack_niagree_Reader.TagAgreement

run_cmd PrintedStateLAK06Copies.invariant

theorem noninjectiveagreementTAG_proof : noninjectiveagreementTAG := by
  intro tr hr _ _ t i committed
  obtain ⟨trP,rfl,inv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨_,_,_,witness⟩ := act_inv inv committed
  obtain ⟨j,run⟩ := witness t rfl
  rw [Trace.erase_prefix] at run
  exact ⟨j,(actionAt_prefix run).2⟩

end LAK06_state_attack_niagree_Reader.TagAgreement
