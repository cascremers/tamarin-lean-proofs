import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legOOB_secNC_functional_refutation : ¬ legOOB_secNC_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBSecNC
