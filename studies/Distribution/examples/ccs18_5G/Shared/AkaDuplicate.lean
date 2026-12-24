import Distribution.examples.ccs18_5G.Shared.AkaSuffix

namespace AkaSuffix

/-- Check whether both SEAF commitments to a common key can be injective. -/
def stepsDuplicate := r#"
def bsDuplicate1 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def iDuplicate1 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate1, [16])⟩
def sDuplicate1 : ExecTrace := runStep transition s27 iDuplicate1
theorem rDuplicate1 : sDuplicate1.Reachable transition := reachable_step r27 iDuplicate1 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bsDuplicate1 (by native_decide) (by native_decide))
def iDuplicate2 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .pub "other"] : GTerm).eval sig⟩
def sDuplicate2 : ExecTrace := runStep transition sDuplicate1 iDuplicate2
theorem rDuplicate2 : sDuplicate2.Reachable transition := reachable_step rDuplicate1 iDuplicate2 (Deriv.sound sig sDuplicate1 (.app "pair" [.pub "1", .pub "other"]) _ (by native_decide))
def bsDuplicate3 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 82), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .pub "1"), (⟨"idHN", .msg⟩, .pub "other")]
def iDuplicate3 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate3, [4, 81])⟩
def sDuplicate3 : ExecTrace := runStep transition sDuplicate2 iDuplicate3
theorem rDuplicate3 : sDuplicate3.Reachable transition := reachable_step rDuplicate2 iDuplicate3 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bsDuplicate3 (by native_decide) (by native_decide))
def iDuplicate4 : transition.Input := ⟨.isend, (.app "pair" [.pub "other", .app "pair" [.fresh 2, .app "pair" [.pub "aia", .app "pair" [.fresh 34, .app "pair" [.app "SHA256" [.pub "1", .fresh 34], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "1"]]]]]] : GTerm).eval sig⟩
def sDuplicate4 : ExecTrace := runStep transition sDuplicate3 iDuplicate4
theorem rDuplicate4 : sDuplicate4.Reachable transition := reachable_step rDuplicate3 iDuplicate4 (Deriv.sound sig sDuplicate3 (.app "pair" [.pub "other", .app "pair" [.app "snd" [.sent 5], .app "pair" [.pub "aia", .app "pair" [.app "fst" [.sent 46], .app "pair" [.app "SHA256" [.pub "1", .app "fst" [.sent 46]], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 79, .app "fst" [.sent 46]], .app "f4" [.sent 79, .app "fst" [.sent 46]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "fst" [.app "fst" [.app "snd" [.sent 46]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]], .pub "1"]]]]]]) _ (by native_decide))
def bsDuplicate5 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "other"), (⟨"B", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 34, .app "pair" [.app "SHA256" [.pub "1", .fresh 34], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "1"]]]])]
def iDuplicate5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate5, [87])⟩
def sDuplicate5 : ExecTrace := runStep transition sDuplicate4 iDuplicate5
theorem rDuplicate5 : sDuplicate5.Reachable transition := reachable_step rDuplicate4 iDuplicate5 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bsDuplicate5 (by native_decide) (by native_decide))
def bsDuplicate6 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "other"), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 34, .app "pair" [.app "SHA256" [.pub "1", .fresh 34], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "1"]]]])]
def iDuplicate6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate6, [89])⟩
def sDuplicate6 : ExecTrace := runStep transition sDuplicate5 iDuplicate6
theorem rDuplicate6 : sDuplicate6.Reachable transition := reachable_step rDuplicate5 iDuplicate6 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsDuplicate6 (by native_decide) (by native_decide))
def bsDuplicate7 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 82), (⟨"AUTN", .msg⟩, .pub "1"), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.pub "1", .fresh 34]), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RAND", .msg⟩, .fresh 34), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .pub "1"), (⟨"idHN", .msg⟩, .pub "other")]
def iDuplicate7 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate7, [84, 91])⟩
def sDuplicate7 : ExecTrace := runStep transition sDuplicate6 iDuplicate7
theorem rDuplicate7 : sDuplicate7.Reachable transition := reachable_step rDuplicate6 iDuplicate7 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bsDuplicate7 (by native_decide) (by native_decide))
def iDuplicate8 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def sDuplicate8 : ExecTrace := runStep transition sDuplicate7 iDuplicate8
theorem rDuplicate8 : sDuplicate8.Reachable transition := reachable_step rDuplicate7 iDuplicate8 (Deriv.sound sig sDuplicate7 (.pub "1") _ (by native_decide))
def bsDuplicate9 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 82), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RAND", .msg⟩, .fresh 34), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .pub "1"), (⟨"idHN", .msg⟩, .pub "other")]
def iDuplicate9 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate9, [93, 96])⟩
def sDuplicate9 : ExecTrace := runStep transition sDuplicate8 iDuplicate9
theorem rDuplicate9 : sDuplicate9.Reachable transition := reachable_step rDuplicate8 iDuplicate9 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bsDuplicate9 (by native_decide) (by native_decide))
def iDuplicate10 : transition.Input := ⟨.isend, (.app "pair" [.pub "other", .app "pair" [.fresh 2, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]]]] : GTerm).eval sig⟩
def sDuplicate10 : ExecTrace := runStep transition sDuplicate9 iDuplicate10
theorem rDuplicate10 : sDuplicate10.Reachable transition := reachable_step rDuplicate9 iDuplicate10 (Deriv.sound sig sDuplicate9 (.app "pair" [.pub "other", .app "pair" [.app "snd" [.sent 5], .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]]]]) _ (by native_decide))
def bsDuplicate11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "other"), (⟨"B", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]])]
def iDuplicate11 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate11, [101])⟩
def sDuplicate11 : ExecTrace := runStep transition sDuplicate10 iDuplicate11
theorem rDuplicate11 : sDuplicate11.Reachable transition := reachable_step rDuplicate10 iDuplicate11 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bsDuplicate11 (by native_decide) (by native_decide))
def bsDuplicate12 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "other"), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "1"]])]
def iDuplicate12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate12, [103])⟩
def sDuplicate12 : ExecTrace := runStep transition sDuplicate11 iDuplicate12
theorem rDuplicate12 : sDuplicate12.Reachable transition := reachable_step rDuplicate11 iDuplicate12 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bsDuplicate12 (by native_decide) (by native_decide))
def bsDuplicate13 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 82), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"conc_supi", .msg⟩, .pub "1"), (⟨"idHN", .msg⟩, .pub "other"), (⟨"supi", .msg⟩, .pub "1")]
def iDuplicate13 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate13, [98, 105])⟩
def sDuplicate13 : ExecTrace := runStep transition sDuplicate12 iDuplicate13
theorem rDuplicate13 : sDuplicate13.Reachable transition := reachable_step rDuplicate12 iDuplicate13 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bsDuplicate13 (by native_decide) (by native_decide))
def iDuplicate14 : transition.Input := ⟨.isend, (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .pub "UE"] : GTerm).eval sig⟩
def sDuplicate14 : ExecTrace := runStep transition sDuplicate13 iDuplicate14
theorem rDuplicate14 : sDuplicate14.Reachable transition := reachable_step rDuplicate13 iDuplicate14 (Deriv.sound sig sDuplicate13 (.app "f1" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 79, .app "fst" [.sent 46]], .app "f4" [.sent 79, .app "fst" [.sent 46]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "fst" [.app "fst" [.app "snd" [.sent 46]]]]], .app "pair" [.pub "5G", .app "snd" [.sent 5]]], .pub "UE"]) _ (by native_decide))
def bsDuplicate15 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 34), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 82), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 34], .app "f4" [.fresh 13, .fresh 34]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RES_star", .msg⟩, .pub "1"), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .pub "1"), (⟨"idHN", .msg⟩, .pub "other"), (⟨"supi", .msg⟩, .pub "1")]
def iDuplicate15 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsDuplicate15, [107, 110])⟩
def sDuplicate15 : ExecTrace := runStep transition sDuplicate14 iDuplicate15
theorem rDuplicate15 : sDuplicate15.Reachable transition := reachable_step rDuplicate14 iDuplicate15 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_key_confirmation_check.deep bsDuplicate15 (by native_decide) (by native_decide))
theorem linearDuplicate15 : Linear TamarinDyLean.DFact sDuplicate15 := linear_of_nodup sDuplicate15 (by native_decide)
theorem restrictionsDuplicate15 : theoryData.restrictionsHold sDuplicate15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
