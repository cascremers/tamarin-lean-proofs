import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_dev_SubscribeTopic
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_dev_SubscribeTopic :=
  incompatible (role := "dev") (who := device) (label := "subTopic")
    (value := topic) (i := 50) (j := 74) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_dev_SubscribeTopic
