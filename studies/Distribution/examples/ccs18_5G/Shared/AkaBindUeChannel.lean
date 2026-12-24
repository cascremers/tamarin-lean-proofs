import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- UE key confirmation on the channel branch. -/
def stepsBindUeChannel := r#"
def bsUeChan1 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 35, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 35], .fresh 35]]], .fresh 35], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 35]]]]]]])]
def iUeChan1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUeChan1, [42])⟩
def sUeChan1 : ExecTrace := runStep transition s11 iUeChan1
theorem rUeChan1 : sUeChan1.Reachable transition := reachable_step r11 iUeChan1 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_out.deep bsUeChan1 (by native_decide) (by native_decide))
def iUeChan2 : transition.Input := ⟨.isend, (.app "pair" [.fresh 35, .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 35]]], .app "pair" [.pub "5G", .fresh 2]]] : GTerm).eval sig⟩
def sUeChan2 : ExecTrace := runStep transition sUeChan1 iUeChan2
theorem rUeChan2 : sUeChan2.Reachable transition := reachable_step rUeChan1 iUeChan2 (Deriv.sound sig sUeChan1 (.app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 44]]], .app "pair" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 44]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]]]) _ (by native_decide))
def bsUeChan3 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 20), (⟨"RAND", .msg⟩, .fresh 35), (⟨"SqnUE", .msg⟩, .app "union" [.fresh 14, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"dif", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 2)]
def iUeChan3 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUeChan3, [22, 17, 46])⟩
def sUeChan3 : ExecTrace := runStep transition sUeChan2 iUeChan3
theorem rUeChan3 : sUeChan3.Reachable transition := reachable_step rUeChan2 iUeChan3 (TamarinDyLean.Replay.wf sig «5G_aka».ue_receive_authReq_freshness_success_send_authResp.deep bsUeChan3 (by native_decide) (by native_decide))
def iUeChan4 : transition.Input := ⟨.isend, (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "SEAF"] : GTerm).eval sig⟩
def sUeChan4 : ExecTrace := runStep transition sUeChan3 iUeChan4
theorem rUeChan4 : sUeChan4.Reachable transition := reachable_step rUeChan3 iUeChan4 (Deriv.sound sig sUeChan3 (.app "f1" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 44]]]]], .pub "SEAF"]) _ (by native_decide))
def bsUeChan5 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 20), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"idSN", .msg⟩, .fresh 2)]
def iUeChan5 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUeChan5, [48, 52])⟩
def sUeChan5 : ExecTrace := runStep transition sUeChan4 iUeChan5
theorem rUeChan5 : sUeChan5.Reachable transition := reachable_step rUeChan4 iUeChan5 (TamarinDyLean.Replay.wf sig «5G_aka».ue_key_confirmation.deep bsUeChan5 (by native_decide) (by native_decide))
theorem linearUeChan5 : Linear TamarinDyLean.DFact sUeChan5 := linear_of_nodup sUeChan5 (by native_decide)
theorem restrictionsUeChan5 : theoryData.restrictionsHold sUeChan5 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
