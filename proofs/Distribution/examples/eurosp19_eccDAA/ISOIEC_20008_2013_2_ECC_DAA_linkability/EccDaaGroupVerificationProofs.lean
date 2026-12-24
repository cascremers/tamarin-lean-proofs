import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_linkability.ReplayModel
import Shared.Inputs.DaaGroupVerificationInputs
import Distribution.Shared.SharedProofCommands

set_option tamarin.corpusLemmas true

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay
#tamarin_model_correspondence
end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay.GroupVerification
open DY Tamarin

-- Re-elaborate the archived group's 33 steps against this source model. Each step
-- checks its bindings, its premises and its position in the source theory's rules.
run_cmd do
  let [_, tail] := DaaGroupVerificationInputs.certificate.splitOn "open DY Tamarin\n"
    | throwError "could not locate the archived witness"
  let [decls, _] := tail.splitOn "#eval IO.println (\"@@EVENTS@@"
    | throwError "could not locate the end of the archived reachability and linearity proofs"
  SharedProofCommands.check "functional_correctness_group_verification.lean" decls

theorem restrictions_hold : theoryData.restrictionsHold s33 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem functional_correctness_group_verification_proof : functional_correctness_group_verification :=
  (semantics_iff functional_correctness_group_verification.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    (by decide +kernel)).2 ⟨s33, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s33) (by native_decide)⟩

end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay.GroupVerification
