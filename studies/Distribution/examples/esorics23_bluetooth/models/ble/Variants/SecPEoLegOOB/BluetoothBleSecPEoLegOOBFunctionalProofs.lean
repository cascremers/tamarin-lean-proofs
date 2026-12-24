import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEoLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEoLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secPEo_legOOB_functional_refutation : ¬ secPEo_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secPEo_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEoLegOOB
