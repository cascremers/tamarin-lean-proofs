import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- Check the subscriber-identifier query after a home key reveal at prefix 23. -/
def stepsAsym := r#"
def bsSupi1 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"sk_HN", .fresh⟩, .fresh 6)]
def iSupi1 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSupi1, [9])⟩
def sSupi1 : ExecTrace := runStep transition s23 iSupi1
theorem rSupi1 : sSupi1.Reachable transition := reachable_step r23 iSupi1 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_sk_HN.deep bsSupi1 (by native_decide) (by native_decide))
def iSupi2 : transition.Input := ⟨.isend, (.fresh 12 : GTerm).eval sig⟩
def sSupi2 : ExecTrace := runStep transition sSupi1 iSupi2
theorem rSupi2 : sSupi2.Reachable transition := reachable_step rSupi1 iSupi2 (Deriv.sound sig sSupi1 (.app "fst" [.app "adec" [.app "fst" [.sent 23], .sent 72]]) _ (by native_decide))
theorem linearSupi2 : Linear TamarinDyLean.DFact sSupi2 := linear_of_nodup sSupi2 (by native_decide)
theorem restrictionsSupi2 : theoryData.restrictionsHold sSupi2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
