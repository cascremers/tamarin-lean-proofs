import Distribution.examples.features.xor.OTYT06_attacks_manual.Theory
import Distribution.Shared.RFID.ChallengeOrder
import ProofReuse.OTYT06.Authentication
import TamarinDyLean.ProtocolProofs.XorNormal
import ProofReuse.OTYT06.PrintedShared

open DY Tamarin
open Tamarin.Notation

namespace OTYT06.PrintedAuthentication
run_cmd FeatureOTYT06PrintedShared.invariant

theorem recentalive_tag_proof : recentalive_tag := by
  intro tr h _ res k i accepted
  obtain ⟨r,j,c,challenge,reply,between,before⟩ := recent h res accepted
  exact ⟨r,j,c,⟨⟨challenge,reply⟩,between⟩,before⟩

end OTYT06.PrintedAuthentication
