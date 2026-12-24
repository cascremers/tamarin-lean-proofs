import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secOOBio_functional_refutation : ¬ legJW_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecOOBio
