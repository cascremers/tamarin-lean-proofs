import TamarinTestsConfig.BluetoothBredrSecOOBoSecPEi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBoSecPEi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBo_secPEi_functional_refutation : ¬ secOOBo_secPEi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_secPEi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBoSecPEi
