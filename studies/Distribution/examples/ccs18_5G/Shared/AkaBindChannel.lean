import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- Check the two SEAF agreement formulas on the binding-channel continuation. -/
def stepsBindChannel := r#"
def bsSeafChannel1 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 35, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 35], .fresh 35]]], .fresh 35], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 35], .app "f4" [.fresh 13, .fresh 35]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 35], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 35]]]]]]])]
def iSeafChannel1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel1, [42])⟩
def sSeafChannel1 : ExecTrace := runStep transition s11 iSeafChannel1
theorem rSeafChannel1 : sSeafChannel1.Reachable transition := reachable_step r11 iSeafChannel1 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_out.deep bsSeafChannel1 (by native_decide) (by native_decide))
def iSeafChannel2 : transition.Input := ⟨.isend, (.app "pair" [.fresh 27, .app "pair" [.fresh 7, .app "pair" [.fresh 2, .app "pair" [.pub "aia", .app "pair" [.fresh 35, .app "pair" [.app "SHA256" [.pub "1", .fresh 35], .app "pair" [.pub "1", .pub "1"]]]]]]] : GTerm).eval sig⟩
def sSeafChannel2 : ExecTrace := runStep transition sSeafChannel1 iSeafChannel2
theorem rSeafChannel2 : sSeafChannel2.Reachable transition := reachable_step rSeafChannel1 iSeafChannel2 (Deriv.sound sig sSeafChannel1 (.app "pair" [.app "fst" [.sent 44], .app "pair" [.app "fst" [.sent 11], .app "pair" [.app "snd" [.sent 5], .app "pair" [.pub "aia", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 44]]], .app "pair" [.app "SHA256" [.pub "1", .app "fst" [.app "snd" [.app "snd" [.sent 44]]]], .app "pair" [.pub "1", .pub "1"]]]]]]]) _ (by native_decide))
def bsSeafChannel3 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 35, .app "pair" [.app "SHA256" [.pub "1", .fresh 35], .app "pair" [.pub "1", .pub "1"]]]])]
def iSeafChannel3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel3, [46])⟩
def sSeafChannel3 : ExecTrace := runStep transition sSeafChannel2 iSeafChannel3
theorem rSeafChannel3 : sSeafChannel3.Reachable transition := reachable_step rSeafChannel2 iSeafChannel3 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bsSeafChannel3 (by native_decide) (by native_decide))
def bsSeafChannel4 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 35, .app "pair" [.app "SHA256" [.pub "1", .fresh 35], .app "pair" [.pub "1", .pub "1"]]]])]
def iSeafChannel4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel4, [48])⟩
def sSeafChannel4 : ExecTrace := runStep transition sSeafChannel3 iSeafChannel4
theorem rSeafChannel4 : sSeafChannel4.Reachable transition := reachable_step rSeafChannel3 iSeafChannel4 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsSeafChannel4 (by native_decide) (by native_decide))
def bsSeafChannel5 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"AUTN", .msg⟩, .pub "1"), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.pub "1", .fresh 35]), (⟨"K_seaf", .msg⟩, .pub "1"), (⟨"RAND", .msg⟩, .fresh 35), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def iSeafChannel5 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel5, [29, 50])⟩
def sSeafChannel5 : ExecTrace := runStep transition sSeafChannel4 iSeafChannel5
theorem rSeafChannel5 : sSeafChannel5.Reachable transition := reachable_step rSeafChannel4 iSeafChannel5 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bsSeafChannel5 (by native_decide) (by native_decide))
def iSeafChannel6 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def sSeafChannel6 : ExecTrace := runStep transition sSeafChannel5 iSeafChannel6
theorem rSeafChannel6 : sSeafChannel6.Reachable transition := reachable_step rSeafChannel5 iSeafChannel6 (Deriv.sound sig sSeafChannel5 (.pub "1") _ (by native_decide))
def bsSeafChannel7 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .pub "1"), (⟨"RAND", .msg⟩, .fresh 35), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def iSeafChannel7 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel7, [52, 55])⟩
def sSeafChannel7 : ExecTrace := runStep transition sSeafChannel6 iSeafChannel7
theorem rSeafChannel7 : sSeafChannel7.Reachable transition := reachable_step rSeafChannel6 iSeafChannel7 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bsSeafChannel7 (by native_decide) (by native_decide))
def iSeafChannel8 : transition.Input := ⟨.isend, (.app "pair" [.fresh 27, .app "pair" [.fresh 7, .app "pair" [.fresh 2, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]]]]] : GTerm).eval sig⟩
def sSeafChannel8 : ExecTrace := runStep transition sSeafChannel7 iSeafChannel8
theorem rSeafChannel8 : sSeafChannel8.Reachable transition := reachable_step rSeafChannel7 iSeafChannel8 (Deriv.sound sig sSeafChannel7 (.app "pair" [.app "fst" [.sent 44], .app "pair" [.app "fst" [.sent 11], .app "pair" [.app "snd" [.sent 5], .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]]]]]) _ (by native_decide))
def bsSeafChannel9 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]])]
def iSeafChannel9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel9, [60])⟩
def sSeafChannel9 : ExecTrace := runStep transition sSeafChannel8 iSeafChannel9
theorem rSeafChannel9 : sSeafChannel9.Reachable transition := reachable_step rSeafChannel8 iSeafChannel9 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bsSeafChannel9 (by native_decide) (by native_decide))
def bsSeafChannel10 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 27), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]])]
def iSeafChannel10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel10, [62])⟩
def sSeafChannel10 : ExecTrace := runStep transition sSeafChannel9 iSeafChannel10
theorem rSeafChannel10 : sSeafChannel10.Reachable transition := reachable_step rSeafChannel9 iSeafChannel10 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsSeafChannel10 (by native_decide) (by native_decide))
def bsSeafChannel11 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 35), (⟨"cid", .fresh⟩, .fresh 27), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .pub "1"), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7), (⟨"supi", .msg⟩, .pub "1")]
def iSeafChannel11 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel11, [57, 64])⟩
def sSeafChannel11 : ExecTrace := runStep transition sSeafChannel10 iSeafChannel11
theorem rSeafChannel11 : sSeafChannel11.Reachable transition := reachable_step rSeafChannel10 iSeafChannel11 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bsSeafChannel11 (by native_decide) (by native_decide))
def iSeafChannel12 : transition.Input := ⟨.isend, (.app "f1" [.pub "1", .pub "UE"] : GTerm).eval sig⟩
def sSeafChannel12 : ExecTrace := runStep transition sSeafChannel11 iSeafChannel12
theorem rSeafChannel12 : sSeafChannel12.Reachable transition := reachable_step rSeafChannel11 iSeafChannel12 (Deriv.sound sig sSeafChannel11 (.app "f1" [.pub "1", .pub "UE"]) _ (by native_decide))
def bsSeafChannel13 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 35), (⟨"cid", .fresh⟩, .fresh 27), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .pub "1"), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7), (⟨"supi", .msg⟩, .pub "1")]
def iSeafChannel13 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafChannel13, [66, 69])⟩
def sSeafChannel13 : ExecTrace := runStep transition sSeafChannel12 iSeafChannel13
theorem rSeafChannel13 : sSeafChannel13.Reachable transition := reachable_step rSeafChannel12 iSeafChannel13 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_key_confirmation_check.deep bsSeafChannel13 (by native_decide) (by native_decide))
theorem linearSeafChannel13 : Linear TamarinDyLean.DFact sSeafChannel13 := linear_of_nodup sSeafChannel13 (by native_decide)
theorem restrictionsSeafChannel13 : theoryData.restrictionsHold sSeafChannel13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
