import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OCSPSAccountabilitySufficientProofs

namespace OCSPS

theorem acc_blamed_single_proof : acc_blamed_single := by
  obtain ⟨tr,reachable,linear,restrictions,x,t,c,i,j,unique,_⟩ := Replay.acc_blamed_suff_proof
  exact ⟨tr,reachable,linear,restrictions,x,t,c,i,j,unique⟩

end OCSPS
