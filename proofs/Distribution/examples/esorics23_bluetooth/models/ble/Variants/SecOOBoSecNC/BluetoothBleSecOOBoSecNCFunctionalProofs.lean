import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBo_secNC_functional_refutation : ¬ secOOBo_secNC_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecNC
