import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_dev_PublishTopic
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_dev_PublishTopic :=
  incompatible (role := "dev") (who := device) (label := "pubTopic")
    (value := publication) (i := 19) (j := 62) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_dev_PublishTopic
