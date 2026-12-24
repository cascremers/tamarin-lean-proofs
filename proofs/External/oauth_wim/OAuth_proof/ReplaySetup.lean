import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean OAuth.deep as OAuth.Replay

namespace OAuth.Replay
#tamarin_model_correspondence
end OAuth.Replay
