import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secOOBi_functional_refutation : ¬ legJW_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecOOBi
