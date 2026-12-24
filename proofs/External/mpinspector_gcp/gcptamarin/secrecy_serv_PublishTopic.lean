import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_serv_PublishTopic
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_serv_PublishTopic :=
  incompatible (role := "serv") (who := server) (label := "pubTopic")
    (value := publication) (i := 22) (j := 62) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_serv_PublishTopic
