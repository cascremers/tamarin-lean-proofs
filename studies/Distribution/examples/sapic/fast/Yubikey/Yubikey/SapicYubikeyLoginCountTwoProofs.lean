import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicYubikeyLogin
import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicYubikeyLoginSetup

namespace Yubikey.Replay.SecondCounter
open DY Tamarin

/-- lockYLpid_0_1111111121111111111 in the honest login. -/
def bs25 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"lock.1", .msg⟩, .fresh 58)]
def i25 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [56])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25
  (TamarinDyLean.Replay.wf sig lockYLpid_0_1111111121111111111.deep bs25 (by decide +kernel) (by native_decide))

/-- lookupYLpidassc_0_11111111211111111111 in the honest login. -/
def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"sc.1", .msg⟩, .app "union" [.pub "one", .pub "zero"]),
   (⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"lock.1", .msg⟩, .fresh 58),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i26 : transition.Input := ⟨.rule ⟨43, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [60])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition := reachable_step r25 i26
  (TamarinDyLean.Replay.wf sig lookupYLpidassc_0_11111111211111111111.deep bs26 (by decide +kernel) (by native_decide))

def i27 : transition.Input :=
  ⟨.isend, (.app "union" [.pub "one", .pub "zero"] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition := reachable_step r26 i27
  (Deriv.sound sig s26 (.app "union" [.pub "one", .pub "zero"]) _ (by native_decide))

/-- insc_0_111111112111111111111 in the honest login. -/
def bs28 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"lock.1", .msg⟩, .fresh 58),
   (⟨"sc.1", .msg⟩, .app "union" [.pub "one", .pub "zero"]),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i28 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [62, 64])⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition := reachable_step r27 i28
  (TamarinDyLean.Replay.wf sig insc_0_111111112111111111111.deep bs28 (by decide +kernel) (by native_decide))

/-- insertYLpidonesc_0_1111111121111111111111 in the honest login. -/
def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"lock.1", .msg⟩, .fresh 58),
   (⟨"sc.1", .msg⟩, .app "union" [.pub "one", .pub "zero"]),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i29 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [66])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition := reachable_step r28 i29
  (TamarinDyLean.Replay.wf sig insertYLpidonesc_0_1111111121111111111111.deep bs29 (by decide +kernel) (by native_decide))

/-- unlockYLpid_0_11111111211111111111111 in the honest login. -/
def bs30 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"lock.1", .msg⟩, .fresh 58),
   (⟨"sc.1", .msg⟩, .app "union" [.pub "one", .pub "zero"]),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i30 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [68])⟩
def s30 : ExecTrace := runStep transition s29 i30
theorem r30 : s30.Reachable transition := reachable_step r29 i30
  (TamarinDyLean.Replay.wf sig unlockYLpid_0_11111111211111111111111.deep bs30 (by decide +kernel) (by native_decide))

/-- lockYLpid_0_1111111121111111112 in the honest login. -/
def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"lock.2", .msg⟩, .fresh 71)]
def i31 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [57])⟩
def s31 : ExecTrace := runStep transition s30 i31
theorem r31 : s31.Reachable transition := reachable_step r30 i31
  (TamarinDyLean.Replay.wf sig lockYLpid_0_1111111121111111112.deep bs31 (by decide +kernel) (by native_decide))

/-- lookupYLpidastc_0_11111111211111111121 in the honest login. -/
def bs32 : TamarinDyLean.Replay.Bindings :=
  [(⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i32 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [73])⟩
def s32 : ExecTrace := runStep transition s31 i32
theorem r32 : s32.Reachable transition := reachable_step r31 i32
  (TamarinDyLean.Replay.wf sig lookupYLpidastc_0_11111111211111111121.deep bs32 (by decide +kernel) (by native_decide))

def i33 : transition.Input :=
  ⟨.isend, (.pub "zero" : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
theorem r33 : s33.Reachable transition := reachable_step r32 i33
  (Deriv.sound sig s32 (.pub "zero") _ (by native_decide))

/-- insc_0_111111112111111111211 in the honest login. -/
def bs34 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"sc.2", .msg⟩, .pub "zero")]
def i34 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [75, 77])⟩
def s34 : ExecTrace := runStep transition s33 i34
theorem r34 : s34.Reachable transition := reachable_step r33 i34
  (TamarinDyLean.Replay.wf sig insc_0_111111112111111111211.deep bs34 (by decide +kernel) (by native_decide))

/-- newnonce_0_1111111121111111112111 in the honest login. -/
def bs35 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"sc.2", .msg⟩, .pub "zero"),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"nonce.2", .msg⟩, .fresh 80)]
def i35 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [79])⟩
def s35 : ExecTrace := runStep transition s34 i35
theorem r35 : s35.Reachable transition := reachable_step r34 i35
  (TamarinDyLean.Replay.wf sig newnonce_0_1111111121111111112111.deep bs35 (by decide +kernel) (by native_decide))

/-- newnpr_0_11111111211111111121111 in the honest login. -/
def bs36 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"nonce.2", .msg⟩, .fresh 80),
   (⟨"sc.2", .msg⟩, .pub "zero"),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"npr.2", .msg⟩, .fresh 83)]
def i36 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [82])⟩
def s36 : ExecTrace := runStep transition s35 i36
theorem r36 : s36.Reachable transition := reachable_step r35 i36
  (TamarinDyLean.Replay.wf sig newnpr_0_11111111211111111121111.deep bs36 (by decide +kernel) (by native_decide))

/-- eventYubiPressLpidsecretidktc_0_111111112111111111211111 in the honest login. -/
def bs37 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"nonce.2", .msg⟩, .fresh 80),
   (⟨"npr.2", .msg⟩, .fresh 83),
   (⟨"sc.2", .msg⟩, .pub "zero"),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]])]
def i37 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [85])⟩
def s37 : ExecTrace := runStep transition s36 i37
theorem r37 : s37.Reachable transition := reachable_step r36 i37
  (TamarinDyLean.Replay.wf sig eventYubiPressLpidsecretidktc_0_111111112111111111211111.deep bs37 (by decide +kernel) (by native_decide))

/-- outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111 in the honest login. -/
def bs38 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"lock.2", .msg⟩, .fresh 71),
   (⟨"nonce.2", .msg⟩, .fresh 80),
   (⟨"npr.2", .msg⟩, .fresh 83),
   (⟨"sc.2", .msg⟩, .pub "zero"),
   (⟨"secretid.2", .msg⟩, .fresh 36),
   (⟨"tc.2", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]])]
def i38 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [87])⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r38 : s38.Reachable transition := reachable_step r37 i38
  (TamarinDyLean.Replay.wf sig outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111.deep bs38 (by decide +kernel) (by native_decide))

def i39 : transition.Input :=
  ⟨.isend, (.app "pair" [.fresh 18, .app "pair" [.fresh 80, .app "senc" [.app "pair" [.fresh 36, .app "pair" [.app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]], .fresh 83]], .fresh 31]]] : GTerm).eval sig⟩
def s39 : ExecTrace := runStep transition s38 i39
theorem r39 : s39.Reachable transition := reachable_step r38 i39
  (Deriv.sound sig s38 (.sent 90) _ (by native_decide))

/-- ServerSLpidLpid_0_111111111 in the honest login. -/
def bs40 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i40 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [29])⟩
def s40 : ExecTrace := runStep transition s39 i40
theorem r40 : s40.Reachable transition := reachable_step r39 i40
  (TamarinDyLean.Replay.wf sig ServerSLpidLpid_0_111111111.deep bs40 (by decide +kernel) (by native_decide))

/-- inLpidnoncesencsecretidtcnprk_0_1111111111 in the honest login. -/
def bs41 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"k.1", .msg⟩, .fresh 31)]
def i41 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [94, 92])⟩
def s41 : ExecTrace := runStep transition s40 i41
theorem r41 : s41.Reachable transition := reachable_step r40 i41
  (TamarinDyLean.Replay.wf sig inLpidnoncesencsecretidtcnprk_0_1111111111.deep bs41 (by decide +kernel) (by native_decide))

/-- lockSLpid_0_11111111111 in the honest login. -/
def bs42 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"lock", .msg⟩, .fresh 97)]
def i42 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [96])⟩
def s42 : ExecTrace := runStep transition s41 i42
theorem r42 : s42.Reachable transition := reachable_step r41 i42
  (TamarinDyLean.Replay.wf sig lockSLpid_0_11111111111.deep bs42 (by decide +kernel) (by native_decide))

/-- lookupSLpidastuple_0_111111111111 in the honest login. -/
def bs43 : TamarinDyLean.Replay.Bindings :=
  [(⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]]),
   (⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]])]
def i43 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [99])⟩
def s43 : ExecTrace := runStep transition s42 i43
theorem r43 : s43.Reachable transition := reachable_step r42 i43
  (TamarinDyLean.Replay.wf sig lookupSLpidastuple_0_111111111111.deep bs43 (by decide +kernel) (by native_decide))

def i44 : transition.Input :=
  ⟨.isend, (.pub "zero" : GTerm).eval sig⟩
def s44 : ExecTrace := runStep transition s43 i44
theorem r44 : s44.Reachable transition := reachable_step r43 i44
  (Deriv.sound sig s43 (.pub "zero") _ (by native_decide))

/-- inotc_0_1111111111111 in the honest login. -/
def bs45 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]]),
   (⟨"otc.1", .msg⟩, .pub "zero")]
def i45 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [101, 103])⟩
def s45 : ExecTrace := runStep transition s44 i45
theorem r45 : s45.Reachable transition := reachable_step r44 i45
  (TamarinDyLean.Replay.wf sig inotc_0_1111111111111.deep bs45 (by decide +kernel) (by native_decide))

/-- iftuplesecretidkotc_0_11111111111111 in the honest login. -/
def bs46 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"otc.1", .msg⟩, .pub "zero"),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]])]
def i46 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [105])⟩
def s46 : ExecTrace := runStep transition s45 i46
theorem r46 : s46.Reachable transition := reachable_step r45 i46
  (TamarinDyLean.Replay.wf sig iftuplesecretidkotc_0_11111111111111.deep bs46 (by decide +kernel) (by native_decide))

/-- ifSmallerotctc_0_111111111111111 in the honest login. -/
def bs47 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"otc.1", .msg⟩, .pub "zero"),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]])]
def i47 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [107])⟩
def s47 : ExecTrace := runStep transition s46 i47
theorem r47 : s47.Reachable transition := reachable_step r46 i47
  (TamarinDyLean.Replay.wf sig ifSmallerotctc_0_111111111111111.deep bs47 (by decide +kernel) (by native_decide))

/-- eventInitStuffLpidsecretidktupleotctc_0_1111111111111111 in the honest login. -/
def bs48 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"otc.1", .msg⟩, .pub "zero"),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]])]
def i48 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs48, [109])⟩
def s48 : ExecTrace := runStep transition s47 i48
theorem r48 : s48.Reachable transition := reachable_step r47 i48
  (TamarinDyLean.Replay.wf sig eventInitStuffLpidsecretidktupleotctc_0_1111111111111111.deep bs48 (by decide +kernel) (by native_decide))

/-- eventLoginLpidktc_0_11111111111111111 in the honest login. -/
def bs49 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"lock", .msg⟩, .fresh 97),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.1", .msg⟩, .fresh 31),
   (⟨"nonce.1", .msg⟩, .fresh 80),
   (⟨"npr.1", .msg⟩, .fresh 83),
   (⟨"otc.1", .msg⟩, .pub "zero"),
   (⟨"secretid.1", .msg⟩, .fresh 36),
   (⟨"tc.1", .msg⟩, .app "union" [.pub "one", .app "union" [.pub "one", .pub "zero"]]),
   (⟨"tuple.1", .msg⟩, .app "pair" [.fresh 36, .app "pair" [.fresh 31, .pub "zero"]])]
def i49 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs49, [111])⟩
def s49 : ExecTrace := runStep transition s48 i49
theorem r49 : s49.Reachable transition := reachable_step r48 i49
  (TamarinDyLean.Replay.wf sig eventLoginLpidktc_0_11111111111111111.deep bs49 (by decide +kernel) (by native_decide))

theorem Login_reachable_two_proof : Login_reachable_two := by
  apply (semantics_iff Login_reachable_two.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s49, r49, linear_of_nodup s49 (by native_decide),
    login_restrictions _ (.app "union" [.pub "one", .pub "one"]) (by native_decide) (by native_decide) (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s49) (by native_decide)⟩

end Yubikey.Replay.SecondCounter
