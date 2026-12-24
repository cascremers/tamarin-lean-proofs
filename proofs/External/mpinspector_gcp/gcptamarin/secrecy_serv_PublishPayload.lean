import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_serv_PublishPayload
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_serv_PublishPayload :=
  incompatible (role := "serv") (who := server) (label := "pubPayload")
    (value := payload) (i := 22) (j := 68) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_serv_PublishPayload
