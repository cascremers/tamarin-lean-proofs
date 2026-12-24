import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationData

namespace spdm_pk_auth.Exchange
open Tamarin.Semantics GroundExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem deliveryValid :
    IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules (actionsTrace (witness ++ delivery)) :=
  scenarioTraceWith rep (witness ++ delivery) (by decide +kernel) (by decide +kernel)

end spdm_pk_auth.Exchange
