import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean spdm_pk_auth.deep as spdm_pk_auth.Replay

namespace spdm_pk_auth.Replay
#tamarin_model_correspondence
end spdm_pk_auth.Replay
