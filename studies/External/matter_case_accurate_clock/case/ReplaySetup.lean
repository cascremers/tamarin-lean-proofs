import External.matter_case_accurate_clock.case.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean MatterCASE.deep as MatterCASE.Replay

namespace MatterCASE.Replay
#tamarin_model_correspondence
end MatterCASE.Replay
