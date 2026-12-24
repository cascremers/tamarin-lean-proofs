import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_dev_UnsubscribeTopic
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_dev_UnsubscribeTopic :=
  incompatible (role := "dev") (who := device) (label := "unsubTopic")
    (value := topic) (i := 58) (j := 74) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_dev_UnsubscribeTopic
