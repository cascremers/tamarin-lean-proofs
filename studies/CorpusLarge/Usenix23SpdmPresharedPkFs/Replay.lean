import CorpusLarge.Usenix23SpdmPresharedPkFs.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean spdm_pk_fs.deep as spdm_pk_fs.Replay

namespace spdm_pk_fs.Replay
#tamarin_model_correspondence
end spdm_pk_fs.Replay
