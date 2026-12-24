import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- SEAF key confirmation on the nonbinding trace. -/
def stepsSeafKey := r#"
def bsSeafKey1 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def iSeafKey1 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey1, [16])⟩
def sSeafKey1 : ExecTrace := runStep transition s13 iSeafKey1
theorem rSeafKey1 : sSeafKey1.Reachable transition := reachable_step r13 iSeafKey1 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bsSeafKey1 (by native_decide) (by native_decide))
def iSeafKey2 : transition.Input := ⟨.isend, (.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]] : GTerm).eval sig⟩
def sSeafKey2 : ExecTrace := runStep transition sSeafKey1 iSeafKey2
theorem rSeafKey2 : sSeafKey2.Reachable transition := reachable_step rSeafKey1 iSeafKey2 (Deriv.sound sig sSeafKey1 (.app "KDF" [.app "pair" [.app "f3" [.sent 48, .app "fst" [.sent 46]], .app "f4" [.sent 48, .app "fst" [.sent 46]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "pair" [.app "f2" [.sent 48, .app "fst" [.sent 46]], .app "fst" [.sent 46]]]]) _ (by native_decide))
def bsSeafKey3 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RAND", .msg⟩, .fresh 34), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]]), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def iSeafKey3 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey3, [45, 50])⟩
def sSeafKey3 : ExecTrace := runStep transition sSeafKey2 iSeafKey3
theorem rSeafKey3 : sSeafKey3.Reachable transition := reachable_step rSeafKey2 iSeafKey3 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bsSeafKey3 (by native_decide) (by native_decide))
def bsSeafKey4 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def iSeafKey4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey4, [53])⟩
def sSeafKey4 : ExecTrace := runStep transition sSeafKey3 iSeafKey4
theorem rSeafKey4 : sSeafKey4.Reachable transition := reachable_step rSeafKey3 iSeafKey4 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bsSeafKey4 (by native_decide) (by native_decide))
def bsSeafKey5 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def iSeafKey5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey5, [55])⟩
def sSeafKey5 : ExecTrace := runStep transition sSeafKey4 iSeafKey5
theorem rSeafKey5 : sSeafKey5.Reachable transition := reachable_step rSeafKey4 iSeafKey5 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsSeafKey5 (by native_decide) (by native_decide))
def bsSeafKey6 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sk_HN", .fresh⟩, .fresh 6), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 35), (⟨"Sqn", .msg⟩, .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]), (⟨"XRES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]]), (⟨"idSN", .msg⟩, .fresh 2), (⟨"suci", .msg⟩, .app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7])]
def iSeafKey6 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey6, [37, 57])⟩
def sSeafKey6 : ExecTrace := runStep transition sSeafKey5 iSeafKey6
theorem rSeafKey6 : sSeafKey6.Reachable transition := reachable_step rSeafKey5 iSeafKey6 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_ac_send_aca.deep bsSeafKey6 (by native_decide) (by native_decide))
def bsSeafKey7 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 12]])]
def iSeafKey7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey7, [59])⟩
def sSeafKey7 : ExecTrace := runStep transition sSeafKey6 iSeafKey7
theorem rSeafKey7 : sSeafKey7.Reachable transition := reachable_step rSeafKey6 iSeafKey7 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bsSeafKey7 (by native_decide) (by native_decide))
def bsSeafKey8 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 12]])]
def iSeafKey8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey8, [61])⟩
def sSeafKey8 : ExecTrace := runStep transition sSeafKey7 iSeafKey8
theorem rSeafKey8 : sSeafKey8.Reachable transition := reachable_step rSeafKey7 iSeafKey8 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsSeafKey8 (by native_decide) (by native_decide))
def bsSeafKey9 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7), (⟨"supi", .msg⟩, .fresh 12)]
def iSeafKey9 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey9, [52, 63])⟩
def sSeafKey9 : ExecTrace := runStep transition sSeafKey8 iSeafKey9
theorem rSeafKey9 : sSeafKey9.Reachable transition := reachable_step rSeafKey8 iSeafKey9 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bsSeafKey9 (by native_decide) (by native_decide))
def iSeafKey10 : transition.Input := ⟨.isend, (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "UE"] : GTerm).eval sig⟩
def sSeafKey10 : ExecTrace := runStep transition sSeafKey9 iSeafKey10
theorem rSeafKey10 : sSeafKey10.Reachable transition := reachable_step rSeafKey9 iSeafKey10 (Deriv.sound sig sSeafKey9 (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 48, .app "fst" [.sent 46]], .app "f4" [.sent 48, .app "fst" [.sent 46]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "fst" [.app "fst" [.app "snd" [.sent 46]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]], .pub "UE"]) _ (by native_decide))
def bsSeafKey11 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 26), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]]), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7), (⟨"supi", .msg⟩, .fresh 12)]
def iSeafKey11 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsSeafKey11, [65, 68])⟩
def sSeafKey11 : ExecTrace := runStep transition sSeafKey10 iSeafKey11
theorem rSeafKey11 : sSeafKey11.Reachable transition := reachable_step rSeafKey10 iSeafKey11 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_key_confirmation_check.deep bsSeafKey11 (by native_decide) (by native_decide))
theorem linearSeafKey11 : Linear TamarinDyLean.DFact sSeafKey11 := linear_of_nodup sSeafKey11 (by native_decide)
theorem restrictionsSeafKey11 : theoryData.restrictionsHold sSeafKey11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
