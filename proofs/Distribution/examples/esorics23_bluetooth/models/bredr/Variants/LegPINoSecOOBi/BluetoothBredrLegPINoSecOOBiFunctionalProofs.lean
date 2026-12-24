import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_LegPINoSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legPINo_secOOBi_functional_refutation : ¬ legPINo_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep legPINo_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecOOBi
