import CorpusLarge.Ikev2Rfc8784Psk.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean IKEv2PSK_main.deep as IKEv2PSK_main.Replay

namespace IKEv2PSK_main.Replay
#tamarin_model_correspondence
end IKEv2PSK_main.Replay
