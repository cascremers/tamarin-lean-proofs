import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- Check the session-key query after a symmetric key reveal at prefix 23. -/
def stepsSym := r#"
def bsKey1 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def iKey1 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsKey1, [16])⟩
def sKey1 : ExecTrace := runStep transition s23 iKey1
theorem rKey1 : sKey1.Reachable transition := reachable_step r23 iKey1 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bsKey1 (by native_decide) (by native_decide))
def iKey2 : transition.Input := ⟨.isend, (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]] : GTerm).eval sig⟩
def sKey2 : ExecTrace := runStep transition sKey1 iKey2
theorem rKey2 : sKey2.Reachable transition := reachable_step rKey1 iKey2 (Deriv.sound sig sKey1 (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 72, .app "fst" [.sent 46]], .app "f4" [.sent 72, .app "fst" [.sent 46]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "fst" [.app "fst" [.app "snd" [.sent 46]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]]) _ (by native_decide))
theorem linearKey2 : Linear TamarinDyLean.DFact sKey2 := linear_of_nodup sKey2 (by native_decide)
theorem restrictionsKey2 : theoryData.restrictionsHold sKey2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
