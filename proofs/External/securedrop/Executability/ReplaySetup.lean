import External.securedrop.Executability.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean SecureDrop.deep as SecureDrop.Replay

namespace SecureDrop.Replay
#tamarin_model_correspondence
end SecureDrop.Replay
