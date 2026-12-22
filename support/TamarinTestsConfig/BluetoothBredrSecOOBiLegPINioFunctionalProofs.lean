import TamarinTestsConfig.BluetoothBredrSecOOBiLegPINio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBiLegPINio

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBi_legPINio_functional_refutation : ¬ secOOBi_legPINio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legPINio_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBiLegPINio
