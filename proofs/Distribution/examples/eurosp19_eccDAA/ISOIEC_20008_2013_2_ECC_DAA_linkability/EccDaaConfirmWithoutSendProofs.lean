import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_linkability.ReplayModel
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_linkability.EccDaaGroupVerificationProofs

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay.GroupVerification
open DY Tamarin

/-- In the same group-signature execution, the confirming verifier never sent
    the challenge. The send belongs to the other verifier. -/
theorem functional_correctness_dishonest_send_proof : functional_correctness_dishonest_send :=
  (semantics_iff functional_correctness_dishonest_send.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    (by decide +kernel)).2 ⟨s33, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s33) (by native_decide)⟩

end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay.GroupVerification
