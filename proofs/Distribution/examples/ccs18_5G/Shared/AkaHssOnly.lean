import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- Reach the HSS commitment on the alternate branch without a corresponding running action. -/
def stepsHssOnly := r#"
def bsBack1 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 34, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .fresh 34], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 34]]]]]]])]
def iBack1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsBack1, [41])⟩
def sBack1 : ExecTrace := runStep transition s11 iBack1
theorem rBack1 : sBack1.Reachable transition := reachable_step r11 iBack1 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_out.deep bsBack1 (by native_decide) (by native_decide))
def iBack2 : transition.Input := ⟨.isend, (.app "pair" [.fresh 34, .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 34]]], .app "pair" [.pub "5G", .fresh 2]]] : GTerm).eval sig⟩
def sBack2 : ExecTrace := runStep transition sBack1 iBack2
theorem rBack2 : sBack2.Reachable transition := reachable_step rBack1 iBack2 (Deriv.sound sig sBack1 (.app "pair" [.app "fst" [.app "snd" [.sent 43]], .app "pair" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 43]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]]]) _ (by native_decide))
def bsBack3 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 20), (⟨"RAND", .msg⟩, .fresh 34), (⟨"SqnUE", .msg⟩, .app "union" [.fresh 14, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"dif", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 2)]
def iBack3 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsBack3, [22, 17, 45])⟩
def sBack3 : ExecTrace := runStep transition sBack2 iBack3
theorem rBack3 : sBack3.Reachable transition := reachable_step rBack2 iBack3 (TamarinDyLean.Replay.wf sig «5G_aka».ue_receive_authReq_freshness_success_send_authResp.deep bsBack3 (by native_decide) (by native_decide))
def iBack4 : transition.Input := ⟨.isend, (.app "pair" [.fresh 2, .app "pair" [.fresh 7, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]]]] : GTerm).eval sig⟩
def sBack4 : ExecTrace := runStep transition sBack3 iBack4
theorem rBack4 : sBack4.Reachable transition := reachable_step rBack3 iBack4 (Deriv.sound sig sBack3 (.app "pair" [.app "snd" [.sent 5], .app "pair" [.app "fst" [.sent 11], .app "pair" [.pub "ac", .app "pair" [.sent 49, .app "pair" [.sent 23, .app "pair" [.pub "5G", .app "snd" [.sent 5]]]]]]]) _ (by native_decide))
def bsBack5 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"x", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def iBack5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsBack5, [51])⟩
def sBack5 : ExecTrace := runStep transition sBack4 iBack5
theorem rBack5 : sBack5.Reachable transition := reachable_step rBack4 iBack5 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bsBack5 (by native_decide) (by native_decide))
def bsBack6 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def iBack6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsBack6, [53])⟩
def sBack6 : ExecTrace := runStep transition sBack5 iBack6
theorem rBack6 : sBack6.Reachable transition := reachable_step rBack5 iBack6 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsBack6 (by native_decide) (by native_decide))
def bsBack7 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sk_HN", .fresh⟩, .fresh 6), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 35), (⟨"Sqn", .msg⟩, .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]), (⟨"XRES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 34], .fresh 34]]]), (⟨"idSN", .msg⟩, .fresh 2), (⟨"suci", .msg⟩, .app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 19], .app "pk" [.fresh 6]], .fresh 7])]
def iBack7 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsBack7, [37, 55])⟩
def sBack7 : ExecTrace := runStep transition sBack6 iBack7
theorem rBack7 : sBack7.Reachable transition := reachable_step rBack6 iBack7 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_ac_send_aca.deep bsBack7 (by native_decide) (by native_decide))
def iBack8 : transition.Input := ⟨.isend, (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]] : GTerm).eval sig⟩
def sBack8 : ExecTrace := runStep transition sBack7 iBack8
theorem rBack8 : sBack8.Reachable transition := reachable_step rBack7 iBack8 (Deriv.sound sig sBack7 (.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 43]]]]) _ (by native_decide))
theorem linearBack8 : Linear TamarinDyLean.DFact sBack8 := linear_of_nodup sBack8 (by native_decide)
theorem restrictionsBack8 : theoryData.restrictionsHold sBack8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
