import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.BluetoothSafetyProofsComparison

namespace BluetoothClassicPairing_SecNCSecNC
open Tamarin.Semantics Bluetooth.Contents

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem secNC_secNC_auth_init_proof : secNC_secNC_auth_init := by
  intro tr adm θ sorts _ _ _ a _ c _ b _ d _ p _ q _ k _ z _ t finish
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  exact authInit (s := .nc) valid (NC.agreement θ sorts valid admitted)
    (a := a) (b := b) (c := c) (d := d) (p := p) (q := q) (k := k) (z := z) finish

theorem secNC_secNC_auth_resp_proof : secNC_secNC_auth_resp := by
  intro tr adm θ sorts _ _ _ a _ c _ b _ d _ p _ q _ k _ z _ t finish
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  exact authResp (s := .nc) valid (NC.agreement θ sorts valid admitted)
    (a := a) (b := b) (c := c) (d := d) (p := p) (q := q) (k := k) (z := z) finish

end BluetoothClassicPairing_SecNCSecNC
