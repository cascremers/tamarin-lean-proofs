import TamarinTests.SapicROCSPS
import TamarinTestsTrace.OCSPSAccountabilitySufficientProofs

namespace OCSPS

theorem acc_blamed_single_proof : acc_blamed_single := by
  obtain ⟨tr,reachable,linear,restrictions,x,t,c,i,j,unique,_⟩ := Replay.acc_blamed_suff_proof
  exact ⟨tr,reachable,linear,restrictions,x,t,c,i,j,unique⟩

end OCSPS
