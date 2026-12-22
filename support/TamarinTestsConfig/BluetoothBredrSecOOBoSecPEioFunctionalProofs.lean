import TamarinTestsConfig.BluetoothBredrSecOOBoSecPEio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBoSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBo_secPEio_functional_refutation : ¬ secOOBo_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBoSecPEio
