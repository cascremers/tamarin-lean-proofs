import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsChannelPrivacy
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsExchange

namespace Bluetooth.Contents.OOB
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem agreement {s : Reading} {ex : Ex} (mode : s ≠ .nc)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts reference.sig)
    (valid : Valid s ex) (admitted : s.theory.Admits ex.trace) : Agreement s ex := by
  have privateKeys := privacy mode valid
  have one := stages θ sorts valid admitted
  refine ⟨privateKeys.safe,privateKeys.secretI,privateKeys.secretR,onceI one,onceR one,?_,?_,?_⟩
  · intro i σ step
    exact .inr (init mode valid step).2.2
  · intro i σ step
    exact .inr (Ne.symm (resp mode valid step).2.2)
  intro i j σ τ a b k
  obtain ⟨⟨localI,deriveI⟩,peerR,_⟩ := init mode valid a
  obtain ⟨⟨localR,deriveR⟩,peerI,_⟩ := resp mode valid b
  rw [k] at deriveI
  by_cases out : s = .output
  · have eq := ownI valid one localI (peerI (by intro h; cases out.symm.trans h))
    exact ⟨eq,(otherShare deriveR deriveI eq.symm).symm⟩
  · have eq := ownR valid one (peerR out) localR
    exact ⟨otherShare deriveI deriveR eq,eq⟩

end
end Bluetooth.Contents.OOB
