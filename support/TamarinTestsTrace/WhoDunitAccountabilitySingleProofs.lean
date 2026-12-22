import TamarinTests.SapicRWhoDunit
import TamarinTestsTrace.WhoDunitAccountabilitySufficientProofs

namespace WhoDunit

theorem acc_blamed_single_proof : acc_blamed_single := by
  obtain ⟨tr,reachable,linear,restrictions,x,sid,i,unique,_⟩ := Replay.acc_blamed_suff_proof
  exact ⟨tr,reachable,linear,restrictions,x,sid,i,unique⟩

end WhoDunit
