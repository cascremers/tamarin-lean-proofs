import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean spdm_psk_auth.deep as spdm_psk_auth.Replay

namespace spdm_psk_auth.Replay
#tamarin_model_correspondence
end spdm_psk_auth.Replay
