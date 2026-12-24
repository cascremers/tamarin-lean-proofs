import External.wireguard_autotam.wg_auto_source.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean Wireguard.deep as Wireguard.Replay

namespace Wireguard.Replay
#tamarin_model_correspondence
end Wireguard.Replay
