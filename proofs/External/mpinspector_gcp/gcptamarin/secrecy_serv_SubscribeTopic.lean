import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_serv_SubscribeTopic
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_serv_SubscribeTopic :=
  incompatible (role := "serv") (who := server) (label := "subTopic")
    (value := topic) (i := 54) (j := 74) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_serv_SubscribeTopic
