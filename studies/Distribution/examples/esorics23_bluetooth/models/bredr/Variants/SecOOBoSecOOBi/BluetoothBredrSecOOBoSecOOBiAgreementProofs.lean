import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecOOBi.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsChannelAgreement

namespace BluetoothClassicPairing_SecOOBoSecOOBi
open Tamarin.Semantics Bluetooth.Contents

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem secOOBo_secOOBi_auth_init_proof : secOOBo_secOOBi_auth_init := by
  intro tr adm θ sorts _ _ _ a _ c _ b _ d _ p _ q _ k _ z _ t finish
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  exact authInit (s := .output) valid (OOB.agreement (s := .output) (by intro h; cases h) θ sorts valid admitted)
    (a := a) (b := b) (c := c) (d := d) (p := p) (q := q) (k := k) (z := z) finish

theorem secOOBo_secOOBi_auth_resp_proof : secOOBo_secOOBi_auth_resp := by
  intro tr adm θ sorts _ _ _ a _ c _ b _ d _ p _ q _ k _ z _ t finish
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  exact authResp (s := .output) valid (OOB.agreement (s := .output) (by intro h; cases h) θ sorts valid admitted)
    (a := a) (b := b) (c := c) (d := d) (p := p) (q := q) (k := k) (z := z) finish

end BluetoothClassicPairing_SecOOBoSecOOBi
