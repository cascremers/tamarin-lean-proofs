import External.tls13_draft10.proof_partial_mutual_secrets.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean TLS_13_secrets.deep as TLS_13_secrets.Replay

namespace TLS_13_secrets.Replay
#tamarin_model_correspondence
end TLS_13_secrets.Replay
