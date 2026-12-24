import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINioSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINio_secOOBio_functional_refutation : ¬ legPINio_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep legPINio_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINioSecOOBio
