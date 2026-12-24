import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiLegPINi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBiLegPINi

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBi_legPINi_functional_refutation : ¬ secOOBi_legPINi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legPINi_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBiLegPINi
