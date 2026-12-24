import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_serv_ClientID
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_serv_ClientID :=
  incompatible (role := "serv") (who := server) (label := "devId")
    (value := device) (i := 13) (j := 64) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_serv_ClientID
