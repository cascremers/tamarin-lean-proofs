import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- UE key confirmation on the symmetric-key branch. -/
def stepsBindUeKey := r#"
def bsUeKey1 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def iUeKey1 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUeKey1, [16])⟩
def sUeKey1 : ExecTrace := runStep transition s15 iUeKey1
theorem rUeKey1 : sUeKey1.Reachable transition := reachable_step r15 iUeKey1 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bsUeKey1 (by native_decide) (by native_decide))
def iUeKey2 : transition.Input := ⟨.isend, (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "SEAF"] : GTerm).eval sig⟩
def sUeKey2 : ExecTrace := runStep transition sUeKey1 iUeKey2
theorem rUeKey2 : sUeKey2.Reachable transition := reachable_step rUeKey1 iUeKey2 (Deriv.sound sig sUeKey1 (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 55, .app "fst" [.sent 47]], .app "f4" [.sent 55, .app "fst" [.sent 47]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "fst" [.app "fst" [.app "snd" [.sent 47]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]], .pub "SEAF"]) _ (by native_decide))
def bsUeKey3 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 20), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"idSN", .msg⟩, .fresh 2)]
def iUeKey3 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUeKey3, [51, 57])⟩
def sUeKey3 : ExecTrace := runStep transition sUeKey2 iUeKey3
theorem rUeKey3 : sUeKey3.Reachable transition := reachable_step rUeKey2 iUeKey3 (TamarinDyLean.Replay.wf sig «5G_aka».ue_key_confirmation.deep bsUeKey3 (by native_decide) (by native_decide))
theorem linearUeKey3 : Linear TamarinDyLean.DFact sUeKey3 := linear_of_nodup sUeKey3 (by native_decide)
theorem restrictionsUeKey3 : theoryData.restrictionsHold sUeKey3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
