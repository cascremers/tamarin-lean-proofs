import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBLegPEi

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legOOB_legPEi_functional_refutation : ¬ legOOB_legPEi_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_legPEi_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBLegPEi
