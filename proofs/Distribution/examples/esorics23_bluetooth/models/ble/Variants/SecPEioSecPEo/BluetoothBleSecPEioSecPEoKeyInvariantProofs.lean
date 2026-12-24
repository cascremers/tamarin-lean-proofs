import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothPEBleKeyInvariantProofs

namespace BluetoothLowEnergyPairing_SecPEioSecPEo
open Tamarin.Semantics Bluetooth.DH Bluetooth.DH.PE

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def pairing : Config deep :=
  ⟨⟨Bluetooth.DH.Ble.sound, by decide +kernel, rfl⟩, PE.Ble.sound, 6⟩

private theorem single (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    {ex : Execution FV PV deep.sig.equations} (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    (admitted : deep.Admits ex.trace) : Numeric.Single deep ex stage := by
  have h0 := Numeric.singleSetup (T := deep) valid "InitDoECDH" "InitSecPEOnlyOnce"
    (by decide +kernel) (by decide +kernel)
    (fun i j a b => admitted deep.restrictions[2] (List.getElem_mem ..) θ sorts i j ⟨a,b⟩)
  have h1 := Numeric.singleNext (T := deep) valid "InitDoECDH" "InitBeginECDH" h0 (by decide +kernel)
  have h2 := Numeric.singleNext (T := deep) valid "InitBeginECDH" "InitComputeECDH" h1 (by decide +kernel)
  have h3 := Numeric.singleNext (T := deep) valid "InitComputeECDH" "InitEndECDH" h2 (by decide +kernel)
  have h4 := Numeric.singleNext (T := deep) valid "InitEndECDH" "InitReadySecPE" h3 (by decide +kernel)
  exact Numeric.singleNext (T := deep) valid "InitReadySecPE" stage h4 (by decide +kernel)

private theorem protocol {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, keeps pairing ex r := by
  refine PE.Ble.protocol pairing.setup pairing.sound valid (chooseI := deep.rules[5])
    (chooseR := deep.rules[6]) (interact := deep.rules[33]) rfl ?_ ?_ ?_
  · intro _ σ fire _ _ _
    have h := fresh pairing valid fire "passkey" (.tail _ (.head _)) (b := false) rfl
    have mask : Masked (obs (T := deep) ex σ ⟨"passkey",.fresh⟩) := by
      rw [h]
      exact ⟨publicScalar,rfl⟩
    exact ⟨mask,trivial,trivial,trivial,trivial,trivial⟩
  · intro _ σ fire _ _ _
    have h := fresh pairing valid fire "passkey" (.tail _ (.head _)) (b := false) rfl
    have mask : Masked (obs (T := deep) ex σ ⟨"passkey",.fresh⟩) := by
      rw [h]
      exact ⟨publicScalar,rfl⟩
    exact ⟨mask,trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.2.2.2.1,pre.2.2.2.1,trivial⟩

theorem secPEio_secPEo_weaksecret_init_proof : secPEio_secPEo_weaksecret_init := by
  intro tr adm θ sorts _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact PE.hidden pairing adm protocol (single θ sorts) finish known (Msg.cls _ ltk)
    (fun _ h => h) (fun _ h => h.1)

theorem secPEio_secPEo_double_impersonation_proof : secPEio_secPEo_double_impersonation := by
  intro tr adm θ sorts _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rintro ⟨finish,_⟩ ⟨_,_,known,_⟩
  exact PE.hidden pairing adm protocol (single θ sorts) finish known (Msg.cls _ ltk)
    (fun _ h => h) (fun _ h => h.1)

end BluetoothLowEnergyPairing_SecPEioSecPEo
