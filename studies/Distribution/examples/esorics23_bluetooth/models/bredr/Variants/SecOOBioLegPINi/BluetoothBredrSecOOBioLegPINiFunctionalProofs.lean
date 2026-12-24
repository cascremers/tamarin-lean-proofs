import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioLegPINi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioLegPINi

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_legPINi_functional_refutation : ¬ secOOBio_legPINi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legPINi_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "InitWaitOOBInput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBioLegPINi
