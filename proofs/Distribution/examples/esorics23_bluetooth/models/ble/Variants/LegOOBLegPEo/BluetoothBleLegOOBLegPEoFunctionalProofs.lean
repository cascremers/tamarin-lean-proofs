import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legOOB_legPEo_functional_refutation : ¬ legOOB_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBLegPEo
