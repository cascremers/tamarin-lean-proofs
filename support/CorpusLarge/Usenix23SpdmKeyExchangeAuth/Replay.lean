import CorpusLarge.Usenix23SpdmKeyExchangeAuth.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean spdm_kex.deep as spdm_kex.Replay

namespace spdm_kex.Replay
#tamarin_model_correspondence
end spdm_kex.Replay
