import TamarinTestsConfig.BluetoothBleLegJWSecPEo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecPEo

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secPEo_functional_refutation : ¬ legJW_secPEo_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecPEo
