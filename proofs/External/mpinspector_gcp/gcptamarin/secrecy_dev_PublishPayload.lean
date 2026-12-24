import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_dev_PublishPayload
open Disclosure

theorem refutation : ¬ GCPIOT.secrecy_dev_PublishPayload :=
  incompatible (role := "dev") (who := device) (label := "pubPayload")
    (value := payload) (i := 19) (j := 68) (by decide +kernel) (by decide +kernel)

#tamarin_check_axioms refutation
end GCPIOT.secrecy_dev_PublishPayload
