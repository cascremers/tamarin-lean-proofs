import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBiLegPINo

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBi_legPINo_functional_refutation : ¬ secOOBi_legPINo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legPINo_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBiLegPINo
