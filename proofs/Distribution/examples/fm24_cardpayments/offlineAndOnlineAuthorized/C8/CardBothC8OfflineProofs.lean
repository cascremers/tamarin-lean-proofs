import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.CardBothC8ExecutableProofs

set_option tamarin.corpusLemmas true

namespace C8.Replay
open DY Tamarin

theorem offlineAuth_executable_proof : offlineAuth_executable := by
  apply (semantics_iff offlineAuth_executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s35, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s35) (by native_decide)⟩

end C8.Replay
