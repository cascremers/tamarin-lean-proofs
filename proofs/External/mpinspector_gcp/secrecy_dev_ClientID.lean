import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_dev_ClientID
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_dev_ClientID :=
  incompatible (role := "dev") (who := device) (label := "devId")
    (value := device) (i := 9) (j := 64) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_dev_ClientID
