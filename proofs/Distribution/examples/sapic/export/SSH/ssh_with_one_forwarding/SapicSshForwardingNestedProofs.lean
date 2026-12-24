import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicSshForwarding
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicSshForwardingSourceProofs

namespace SSH.Replay
open DY Tamarin

/-- eventKeySAb_0_111111111112111111111111111 in the honest SSH handshake. -/
def bs56 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i56 : transition.Input := ⟨.rule ⟨64, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs56, [123])⟩
def s56 : ExecTrace := runStep transition s55 i56
theorem r56 : s56.Reachable transition := reachable_step r55 i56
  (TamarinDyLean.Replay.wf sig eventKeySAb_0_111111111112111111111111111.deep bs56 (by decide +kernel) (by native_decide))

/-- ifnestlvlsource_0_1111111111121111111111111111 in the honest SSH handshake. -/
def bs57 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i57 : transition.Input := ⟨.rule ⟨65, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs57, [125])⟩
def s57 : ExecTrace := runStep transition s56 i57
theorem r57 : s57.Reachable transition := reachable_step r56 i57
  (TamarinDyLean.Replay.wf sig ifnestlvlsource_0_1111111111121111111111111111.deep bs57 (by decide +kernel) (by native_decide))

/-- outremotechannelpkskPbA_0_11111111111211111111111111111 in the honest SSH handshake. -/
def bs58 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i58 : transition.Input := ⟨.rule ⟨67, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs58, [127])⟩
def s58 : ExecTrace := runStep transition s57 i58
theorem r58 : s58.Reachable transition := reachable_step r57 i58
  (TamarinDyLean.Replay.wf sig outremotechannelpkskPbA_0_11111111111211111111111111111.deep bs58 (by decide +kernel) (by native_decide))

/-- remotePpkskSremotechannel_0_11111111112 in the honest SSH handshake. -/
def bs59 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i59 : transition.Input := ⟨.rule ⟨72, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs59, [35])⟩
def s59 : ExecTrace := runStep transition s58 i59
theorem r59 : s59.Reachable transition := reachable_step r58 i59
  (TamarinDyLean.Replay.wf sig remotePpkskSremotechannel_0_11111111112.deep bs59 (by decide +kernel) (by native_decide))

def pairTerm12 : GTerm := .app "pair" [.fresh 57, .app "exp" [.pub "g", .fresh 41]]
/-- inremotechannelpkPbA_0_111111111121 in the honest SSH handshake. -/
def bs60 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"x.2", .msg⟩, .app "pair" [.app "pk" [.fresh 21], pairTerm12])]
def i60 : transition.Input := ⟨.rule ⟨73, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs60, [132, 129])⟩
def s60 : ExecTrace := runStep transition s59 i60
theorem r60 : s60.Reachable transition := reachable_step r59 i60
  (TamarinDyLean.Replay.wf sig inremotechannelpkPbA_0_111111111121.deep bs60 (by decide +kernel) (by native_decide))

/-- inremotechannelpkPbA_1_111111111121 in the honest SSH handshake. -/
def bs61 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i61 : transition.Input := ⟨.rule ⟨74, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs61, [134])⟩
def s61 : ExecTrace := runStep transition s60 i61
theorem r61 : s61.Reachable transition := reachable_step r60 i61
  (TamarinDyLean.Replay.wf sig inremotechannelpkPbA_1_111111111121.deep bs61 (by decide +kernel) (by native_decide))

/-- newaR_0_1111111111211 in the honest SSH handshake. -/
def bs62 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"aR.1", .fresh⟩, .fresh 138)]
def i62 : transition.Input := ⟨.rule ⟨75, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs62, [137])⟩
def s62 : ExecTrace := runStep transition s61 i62
theorem r62 : s62.Reachable transition := reachable_step r61 i62
  (TamarinDyLean.Replay.wf sig newaR_0_1111111111211.deep bs62 (by decide +kernel) (by native_decide))

/-- eventShareaR_0_11111111112111 in the honest SSH handshake. -/
def bs63 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21])]
def i63 : transition.Input := ⟨.rule ⟨76, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs63, [140])⟩
def s63 : ExecTrace := runStep transition s62 i63
theorem r63 : s63.Reachable transition := reachable_step r62 i63
  (TamarinDyLean.Replay.wf sig eventShareaR_0_11111111112111.deep bs63 (by decide +kernel) (by native_decide))

/-- eventHonnestgaR_0_111111111121111 in the honest SSH handshake. -/
def bs64 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21])]
def i64 : transition.Input := ⟨.rule ⟨77, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs64, [142])⟩
def s64 : ExecTrace := runStep transition s63 i64
theorem r64 : s64.Reachable transition := reachable_step r63 i64
  (TamarinDyLean.Replay.wf sig eventHonnestgaR_0_111111111121111.deep bs64 (by decide +kernel) (by native_decide))

/-- outgaR_0_1111111111211111 in the honest SSH handshake. -/
def bs65 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21])]
def i65 : transition.Input := ⟨.rule ⟨78, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs65, [144])⟩
def s65 : ExecTrace := runStep transition s64 i65
theorem r65 : s65.Reachable transition := reachable_step r64 i65
  (TamarinDyLean.Replay.wf sig outgaR_0_1111111111211111.deep bs65 (by decide +kernel) (by native_decide))

def i66 : transition.Input :=
  ⟨.isend, (.app "exp" [.pub "g", .fresh 138] : GTerm).eval sig⟩
def s66 : ExecTrace := runStep transition s65 i66
theorem r66 : s66.Reachable transition := reachable_step r65 i66
  (Deriv.sound sig s65 (.sent 147) _ (by native_decide))

/-- p_1_111111111 in the honest SSH handshake. -/
def bs67 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i67 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs67, [30])⟩
def s67 : ExecTrace := runStep transition s66 i67
theorem r67 : s67.Reachable transition := reachable_step r66 i67
  (TamarinDyLean.Replay.wf sig p_1_111111111.deep bs67 (by decide +kernel) (by native_decide))

/-- p_0_1111111111 in the honest SSH handshake. -/
def bs68 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i68 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs68, [151])⟩
def s68 : ExecTrace := runStep transition s67 i68
theorem r68 : s68.Reachable transition := reachable_step r67 i68
  (TamarinDyLean.Replay.wf sig p_0_1111111111.deep bs68 (by decide +kernel) (by native_decide))

/-- p_0_11111111111 in the honest SSH handshake. -/
def bs69 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i69 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs69, [153])⟩
def s69 : ExecTrace := runStep transition s68 i69
theorem r69 : s69.Reachable transition := reachable_step r68 i69
  (TamarinDyLean.Replay.wf sig p_0_11111111111.deep bs69 (by decide +kernel) (by native_decide))

/-- SskSpkskSpkskPremotechannel_0_111111111112 in the honest SSH handshake. -/
def bs70 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i70 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs70, [157])⟩
def s70 : ExecTrace := runStep transition s69 i70
theorem r70 : s70.Reachable transition := reachable_step r69 i70
  (TamarinDyLean.Replay.wf sig SskSpkskSpkskPremotechannel_0_111111111112.deep bs70 (by decide +kernel) (by native_decide))

/-- inA_0_1111111111121 in the honest SSH handshake. -/
def bs71 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i71 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs71, [159, 149])⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (TamarinDyLean.Replay.wf sig inA_0_1111111111121.deep bs71 (by decide +kernel) (by native_decide))

/-- newb_0_11111111111211 in the honest SSH handshake. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"b.1", .fresh⟩, .fresh 162)]
def i72 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [161])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig newb_0_11111111111211.deep bs72 (by decide +kernel) (by native_decide))

/-- eventShareb_0_111111111112111 in the honest SSH handshake. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i73 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [164])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig eventShareb_0_111111111112111.deep bs73 (by decide +kernel) (by native_decide))

/-- eventAcceptSAgbpkskSpkskP_0_1111111111121111 in the honest SSH handshake. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i74 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [166])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig eventAcceptSAgbpkskSpkskP_0_1111111111121111.deep bs74 (by decide +kernel) (by native_decide))

/-- eventSigsignserversignhashpkskSAgbskS_0_11111111111211111 in the honest SSH handshake. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i75 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [168])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig eventSigsignserversignhashpkskSAgbskS_0_11111111111211111.deep bs75 (by decide +kernel) (by native_decide))

/-- outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111 in the honest SSH handshake. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i76 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [170])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111.deep bs76 (by decide +kernel) (by native_decide))

def i77 : transition.Input :=
  ⟨.isend, (.app "pair" [.app "sign" [.app "pair" [.pub "server_sign", .app "hash" [.app "pair" [.app "pk" [.fresh 9], .app "pair" [.app "exp" [.pub "g", .fresh 138], .app "exp" [.pub "g", .fresh 162]]]]], .fresh 9], .app "pair" [.app "pk" [.fresh 9], .app "exp" [.pub "g", .fresh 162]]] : GTerm).eval sig⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (Deriv.sound sig s76 (.sent 173) _ (by native_decide))

def pairTerm13 : GTerm := .app "pair" [.app "exp" [.pub "g", .fresh 138], .app "exp" [.pub "g", .fresh 162]]
def hashTerm14 : GTerm := .app "hash" [.app "pair" [.app "pk" [.fresh 9], pairTerm13]]
def signTerm15 : GTerm := .app "sign" [.app "pair" [.pub "server_sign", hashTerm14], .fresh 9]
/-- insigpkskSB_0_11111111112111111 in the honest SSH handshake. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162])]
def i78 : transition.Input := ⟨.rule ⟨79, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [146, 175])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig insigpkskSB_0_11111111112111111.deep bs78 (by decide +kernel) (by native_decide))

/-- ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111 in the honest SSH handshake. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i79 : transition.Input := ⟨.rule ⟨80, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [177])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111.deep bs79 (by decide +kernel) (by native_decide))

/-- eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111 in the honest SSH handshake. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i80 : transition.Input := ⟨.rule ⟨82, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [179])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111.deep bs80 (by decide +kernel) (by native_decide))

/-- eventKeyPBaR_0_11111111112111111111 in the honest SSH handshake. -/
def bs81 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i81 : transition.Input := ⟨.rule ⟨83, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs81, [181])⟩
def s81 : ExecTrace := runStep transition s80 i81
theorem r81 : s81.Reachable transition := reachable_step r80 i81
  (TamarinDyLean.Replay.wf sig eventKeyPBaR_0_11111111112111111111.deep bs81 (by decide +kernel) (by native_decide))

/-- outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111 in the honest SSH handshake. -/
def bs82 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i82 : transition.Input := ⟨.rule ⟨84, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs82, [183])⟩
def s82 : ExecTrace := runStep transition s81 i82
theorem r82 : s82.Reachable transition := reachable_step r81 i82
  (TamarinDyLean.Replay.wf sig outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111.deep bs82 (by decide +kernel) (by native_decide))

def i83 : transition.Input :=
  ⟨.isend, (.app "senc" [pairTerm4, .app "kdfPtoS" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 162], .fresh 138], hashTerm14]]] : GTerm).eval sig⟩
def s83 : ExecTrace := runStep transition s82 i83
theorem r83 : s83.Reachable transition := reachable_step r82 i83
  (Deriv.sound sig s82 (.sent 186) _ (by native_decide))

def expTerm16 : GTerm := .app "exp" [.app "exp" [.pub "g", .fresh 162], .fresh 138]
def kdfPtoSTerm17 : GTerm := .app "kdfPtoS" [.app "pair" [expTerm16, hashTerm14]]
/-- inuserauth_0_1111111111121111111 in the honest SSH handshake. -/
def bs84 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17])]
def i84 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs84, [172, 188])⟩
def s84 : ExecTrace := runStep transition s83 i84
theorem r84 : s84.Reachable transition := reachable_step r83 i84
  (TamarinDyLean.Replay.wf sig inuserauth_0_1111111111121111111.deep bs84 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111 in the honest SSH handshake. -/
def bs85 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i85 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs85, [190])⟩
def s85 : ExecTrace := runStep transition s84 i85
theorem r85 : s85.Reachable transition := reachable_step r84 i85
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111.deep bs85 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111 in the honest SSH handshake. -/
def bs86 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, pairTerm4),
   (⟨"x.5", .msg⟩, kdfPtoSTerm17),
   (⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i86 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs86, [192])⟩
def s86 : ExecTrace := runStep transition s85 i86
theorem r86 : s86.Reachable transition := reachable_step r85 i86
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111.deep bs86 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111 in the honest SSH handshake. -/
def bs87 : TamarinDyLean.Replay.Bindings :=
  [(⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i87 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs87, [194])⟩
def s87 : ExecTrace := runStep transition s86 i87
theorem r87 : s87.Reachable transition := reachable_step r86 i87
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111.deep bs87 (by decide +kernel) (by native_decide))

/-- outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111 in the honest SSH handshake. -/
def bs88 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i88 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs88, [196])⟩
def s88 : ExecTrace := runStep transition s87 i88
theorem r88 : s88.Reachable transition := reachable_step r87 i88
  (TamarinDyLean.Replay.wf sig outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111.deep bs88 (by decide +kernel) (by native_decide))

def i89 : transition.Input :=
  ⟨.isend, (.app "senc" [.pub "userauth_pk_ok", .app "kdfStoP" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 138], .fresh 162], hashTerm14]]] : GTerm).eval sig⟩
def s89 : ExecTrace := runStep transition s88 i89
theorem r89 : s89.Reachable transition := reachable_step r88 i89
  (Deriv.sound sig s88 (.sent 199) _ (by native_decide))

def expTerm18 : GTerm := .app "exp" [.app "exp" [.pub "g", .fresh 138], .fresh 162]
def kdfStoPTerm19 : GTerm := .app "kdfStoP" [.app "pair" [expTerm18, hashTerm14]]
def sencTerm20 : GTerm := .app "senc" [.pub "userauth_pk_ok", kdfStoPTerm19]
/-- inuserauthanswer_0_1111111111211111111111 in the honest SSH handshake. -/
def bs90 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20)]
def i90 : transition.Input := ⟨.rule ⟨85, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs90, [185, 201])⟩
def s90 : ExecTrace := runStep transition s89 i90
theorem r90 : s90.Reachable transition := reachable_step r89 i90
  (TamarinDyLean.Replay.wf sig inuserauthanswer_0_1111111111211111111111.deep bs90 (by decide +kernel) (by native_decide))

/-- ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111 in the honest SSH handshake. -/
def bs91 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i91 : transition.Input := ⟨.rule ⟨86, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs91, [203])⟩
def s91 : ExecTrace := runStep transition s90 i91
theorem r91 : s91.Reachable transition := reachable_step r90 i91
  (TamarinDyLean.Replay.wf sig ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111.deep bs91 (by decide +kernel) (by native_decide))

/-- outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111 in the honest SSH handshake. -/
def bs92 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i92 : transition.Input := ⟨.rule ⟨88, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs92, [205])⟩
def s92 : ExecTrace := runStep transition s91 i92
theorem r92 : s92.Reachable transition := reachable_step r91 i92
  (TamarinDyLean.Replay.wf sig outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111.deep bs92 (by decide +kernel) (by native_decide))

def i93 : transition.Input :=
  ⟨.isend, (.app "senc" [.app "pair" [.pub "nested", .app "pair" [hashTerm14, .pub "sign_req"]], kdfStoPTerm8] : GTerm).eval sig⟩
def s93 : ExecTrace := runStep transition s92 i93
theorem r93 : s93.Reachable transition := reachable_step r92 i93
  (Deriv.sound sig s92 (.sent 208) _ (by native_decide))

/-- p_0_111111111111111111111111111 in the honest SSH handshake. -/
def bs94 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i94 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs94, [106])⟩
def s94 : ExecTrace := runStep transition s93 i94
theorem r94 : s94.Reachable transition := reachable_step r93 i94
  (TamarinDyLean.Replay.wf sig p_0_111111111111111111111111111.deep bs94 (by decide +kernel) (by native_decide))

/-- p_1_111111111111111111111111111 in the honest SSH handshake. -/
def bs95 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i95 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs95, [212])⟩
def s95 : ExecTrace := runStep transition s94 i95
theorem r95 : s95.Reachable transition := reachable_step r94 i95
  (TamarinDyLean.Replay.wf sig p_1_111111111111111111111111111.deep bs95 (by decide +kernel) (by native_decide))

def pairTerm21 : GTerm := .app "pair" [.pub "nested", .app "pair" [hashTerm14, .pub "sign_req"]]
/-- insignreq_0_1111111111111111111111111111 in the honest SSH handshake. -/
def bs96 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8])]
def i96 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs96, [214, 210])⟩
def s96 : ExecTrace := runStep transition s95 i96
theorem r96 : s96.Reachable transition := reachable_step r95 i96
  (TamarinDyLean.Replay.wf sig insignreq_0_1111111111111111111111111111.deep bs96 (by decide +kernel) (by native_decide))

/-- letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111 in the honest SSH handshake. -/
def bs97 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8]),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i97 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs97, [216])⟩
def s97 : ExecTrace := runStep transition s96 i97
theorem r97 : s97.Reachable transition := reachable_step r96 i97
  (TamarinDyLean.Replay.wf sig letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111.deep bs97 (by decide +kernel) (by native_decide))

/-- letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111 in the honest SSH handshake. -/
def bs98 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, pairTerm21),
   (⟨"x.5", .msg⟩, kdfStoPTerm8),
   (⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8]),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i98 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs98, [218])⟩
def s98 : ExecTrace := runStep transition s97 i98
theorem r98 : s98.Reachable transition := reachable_step r97 i98
  (TamarinDyLean.Replay.wf sig letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111.deep bs98 (by decide +kernel) (by native_decide))

/-- letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111 in the honest SSH handshake. -/
def bs99 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ms.1", .msg⟩, hashTerm14),
   (⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8]),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i99 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs99, [220])⟩
def s99 : ExecTrace := runStep transition s98 i99
theorem r99 : s99.Reachable transition := reachable_step r98 i99
  (TamarinDyLean.Replay.wf sig letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111.deep bs99 (by decide +kernel) (by native_decide))

/-- eventSigsignnestedmsskP_0_111111111111111111111111111111 in the honest SSH handshake. -/
def bs100 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"ms.1", .msg⟩, hashTerm14),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8]),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i100 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs100, [222])⟩
def s100 : ExecTrace := runStep transition s99 i100
theorem r100 : s100.Reachable transition := reachable_step r99 i100
  (TamarinDyLean.Replay.wf sig eventSigsignnestedmsskP_0_111111111111111111111111111111.deep bs100 (by decide +kernel) (by native_decide))

/-- outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111 in the honest SSH handshake. -/
def bs101 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"ms.1", .msg⟩, hashTerm14),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"signreq.1", .msg⟩, .app "senc" [pairTerm21, kdfStoPTerm8]),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i101 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs101, [224])⟩
def s101 : ExecTrace := runStep transition s100 i101
theorem r101 : s101.Reachable transition := reachable_step r100 i101
  (TamarinDyLean.Replay.wf sig outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111.deep bs101 (by decide +kernel) (by native_decide))

def i102 : transition.Input :=
  ⟨.isend, (.app "senc" [.app "pair" [.app "sign" [.app "pair" [.pub "nested", hashTerm14], .fresh 21], .pub "sign_ans"], kdfPtoSTerm6] : GTerm).eval sig⟩
def s102 : ExecTrace := runStep transition s101 i102
theorem r102 : s102.Reachable transition := reachable_step r101 i102
  (Deriv.sound sig s101 (.sent 227) _ (by native_decide))

def signTerm22 : GTerm := .app "sign" [.app "pair" [.pub "nested", hashTerm14], .fresh 21]
def sencTerm23 : GTerm := .app "senc" [.app "pair" [signTerm22, .pub "sign_ans"], kdfPtoSTerm6]
/-- insignans_0_1111111111211111111111111 in the honest SSH handshake. -/
def bs103 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"signans.2", .msg⟩, sencTerm23)]
def i103 : transition.Input := ⟨.rule ⟨89, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs103, [207, 229])⟩
def s103 : ExecTrace := runStep transition s102 i103
theorem r103 : s103.Reachable transition := reachable_step r102 i103
  (TamarinDyLean.Replay.wf sig insignans_0_1111111111211111111111111.deep bs103 (by decide +kernel) (by native_decide))

/-- letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111 in the honest SSH handshake. -/
def bs104 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i104 : transition.Input := ⟨.rule ⟨90, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs104, [231])⟩
def s104 : ExecTrace := runStep transition s103 i104
theorem r104 : s104.Reachable transition := reachable_step r103 i104
  (TamarinDyLean.Replay.wf sig letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111.deep bs104 (by decide +kernel) (by native_decide))

/-- letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111 in the honest SSH handshake. -/
def bs105 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, .app "pair" [signTerm22, .pub "sign_ans"]),
   (⟨"x.5", .msg⟩, kdfPtoSTerm6),
   (⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i105 : transition.Input := ⟨.rule ⟨91, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs105, [233])⟩
def s105 : ExecTrace := runStep transition s104 i105
theorem r105 : s105.Reachable transition := reachable_step r104 i105
  (TamarinDyLean.Replay.wf sig letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111.deep bs105 (by decide +kernel) (by native_decide))

/-- letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111 in the honest SSH handshake. -/
def bs106 : TamarinDyLean.Replay.Bindings :=
  [(⟨"sig2.3", .msg⟩, signTerm22),
   (⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15)]
def i106 : transition.Input := ⟨.rule ⟨92, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs106, [235])⟩
def s106 : ExecTrace := runStep transition s105 i106
theorem r106 : s106.Reachable transition := reachable_step r105 i106
  (TamarinDyLean.Replay.wf sig letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111.deep bs106 (by decide +kernel) (by native_decide))

/-- ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111 in the honest SSH handshake. -/
def bs107 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"sig2.3", .msg⟩, signTerm22)]
def i107 : transition.Input := ⟨.rule ⟨93, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs107, [237])⟩
def s107 : ExecTrace := runStep transition s106 i107
theorem r107 : s107.Reachable transition := reachable_step r106 i107
  (TamarinDyLean.Replay.wf sig ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111.deep bs107 (by decide +kernel) (by native_decide))

/-- eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111 in the honest SSH handshake. -/
def bs108 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"sig2.3", .msg⟩, signTerm22)]
def i108 : transition.Input := ⟨.rule ⟨95, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs108, [239])⟩
def s108 : ExecTrace := runStep transition s107 i108
theorem r108 : s108.Reachable transition := reachable_step r107 i108
  (TamarinDyLean.Replay.wf sig eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111.deep bs108 (by decide +kernel) (by native_decide))

/-- outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111 in the honest SSH handshake. -/
def bs109 : TamarinDyLean.Replay.Bindings :=
  [(⟨"aR.1", .fresh⟩, .fresh 138),
   (⟨"b2.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A2.1", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"pkP.1", .msg⟩, .app "pk" [.fresh 21]),
   (⟨"signans.2", .msg⟩, sencTerm23),
   (⟨"userauth_answer.2", .msg⟩, sencTerm20),
   (⟨"B.3", .msg⟩, .app "exp" [.pub "g", .fresh 162]),
   (⟨"sig.3", .msg⟩, signTerm15),
   (⟨"sig2.3", .msg⟩, signTerm22)]
def i109 : transition.Input := ⟨.rule ⟨96, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs109, [241])⟩
def s109 : ExecTrace := runStep transition s108 i109
theorem r109 : s109.Reachable transition := reachable_step r108 i109
  (TamarinDyLean.Replay.wf sig outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111.deep bs109 (by decide +kernel) (by native_decide))

def i110 : transition.Input :=
  ⟨.isend, (.app "senc" [.app "pair" [.pub "user_answer", .app "pair" [.pub "nested", signTerm22]], kdfPtoSTerm17] : GTerm).eval sig⟩
def s110 : ExecTrace := runStep transition s109 i110
theorem r110 : s110.Reachable transition := reachable_step r109 i110
  (Deriv.sound sig s109 (.sent 244) _ (by native_decide))

def pairTerm24 : GTerm := .app "pair" [.pub "user_answer", .app "pair" [.pub "nested", signTerm22]]
/-- insignans_0_1111111111121111111111 in the honest SSH handshake. -/
def bs111 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17])]
def i111 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs111, [198, 246])⟩
def s111 : ExecTrace := runStep transition s110 i111
theorem r111 : s111.Reachable transition := reachable_step r110 i111
  (TamarinDyLean.Replay.wf sig insignans_0_1111111111121111111111.deep bs111 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111 in the honest SSH handshake. -/
def bs112 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i112 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs112, [248])⟩
def s112 : ExecTrace := runStep transition s111 i112
theorem r112 : s112.Reachable transition := reachable_step r111 i112
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111.deep bs112 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111 in the honest SSH handshake. -/
def bs113 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, pairTerm24),
   (⟨"x.5", .msg⟩, kdfPtoSTerm17),
   (⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i113 : transition.Input := ⟨.rule ⟨58, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs113, [250])⟩
def s113 : ExecTrace := runStep transition s112 i113
theorem r113 : s113.Reachable transition := reachable_step r112 i113
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111.deep bs113 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111 in the honest SSH handshake. -/
def bs114 : TamarinDyLean.Replay.Bindings :=
  [(⟨"nestlvl.1", .msg⟩, .pub "nested"),
   (⟨"sig2.2", .msg⟩, signTerm22),
   (⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138])]
def i114 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs114, [252])⟩
def s114 : ExecTrace := runStep transition s113 i114
theorem r114 : s114.Reachable transition := reachable_step r113 i114
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111.deep bs114 (by decide +kernel) (by native_decide))

/-- eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111 in the honest SSH handshake. -/
def bs115 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "nested"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"sig2.2", .msg⟩, signTerm22)]
def i115 : transition.Input := ⟨.rule ⟨60, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs115, [254])⟩
def s115 : ExecTrace := runStep transition s114 i115
theorem r115 : s115.Reachable transition := reachable_step r114 i115
  (TamarinDyLean.Replay.wf sig eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111.deep bs115 (by decide +kernel) (by native_decide))

/-- ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111 in the honest SSH handshake. -/
def bs116 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "nested"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"sig2.2", .msg⟩, signTerm22)]
def i116 : transition.Input := ⟨.rule ⟨61, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs116, [256])⟩
def s116 : ExecTrace := runStep transition s115 i116
theorem r116 : s116.Reachable transition := reachable_step r115 i116
  (TamarinDyLean.Replay.wf sig ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111.deep bs116 (by decide +kernel) (by native_decide))

/-- eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111 in the honest SSH handshake. -/
def bs117 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 162),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "nested"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm24, kdfPtoSTerm17]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm17]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 138]),
   (⟨"sig2.2", .msg⟩, signTerm22)]
def i117 : transition.Input := ⟨.rule ⟨63, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs117, [258])⟩
def s117 : ExecTrace := runStep transition s116 i117
theorem r117 : s117.Reachable transition := reachable_step r116 i117
  (TamarinDyLean.Replay.wf sig eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111.deep bs117 (by decide +kernel) (by native_decide))

theorem reach_nested_proof : reach_nested := by
  apply (semantics_iff reach_nested.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s117, r117, linear_of_nodup s117 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s117) (by native_decide)⟩

end SSH.Replay
