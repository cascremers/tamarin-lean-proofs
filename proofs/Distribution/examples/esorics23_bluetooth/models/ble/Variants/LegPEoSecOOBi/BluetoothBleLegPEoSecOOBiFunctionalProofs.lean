import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEoSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPEo_secOOBi_functional_refutation : ¬ legPEo_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep legPEo_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoSecOOBi
