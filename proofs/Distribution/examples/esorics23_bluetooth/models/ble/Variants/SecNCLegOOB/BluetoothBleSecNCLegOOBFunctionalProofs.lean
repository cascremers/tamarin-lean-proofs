import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secNC_legOOB_functional_refutation : ¬ secNC_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secNC_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCLegOOB
