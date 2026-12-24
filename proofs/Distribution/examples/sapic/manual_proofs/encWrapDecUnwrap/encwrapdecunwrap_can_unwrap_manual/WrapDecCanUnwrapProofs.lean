import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.ReplayModel
import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.Replay.can_set_wrap

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192

namespace EncWrapDecUnwrap.Replay
open DY Tamarin

namespace CanUnwrap

private abbrev h1 : GTerm := .fresh 36
private abbrev k1 : GTerm := .fresh 42
private abbrev vInit : GTerm := .app "pair" [k1, .pub "init"]
private abbrev vWrap : GTerm := .app "pair" [k1, .pub "wrap"]

private def bsUnlock1 : TamarinDyLean.Replay.Bindings :=
  [(⟨"lock8", .fresh⟩, .fresh 70), (⟨"L_h", .msg⟩, h1), (⟨"v", .msg⟩, vInit)]
private def bsWrap : TamarinDyLean.Replay.Bindings :=
  [(⟨"lock9", .fresh⟩, .fresh 89), (⟨"L_h1", .msg⟩, h1), (⟨"L_h2", .msg⟩, h1),
   (⟨"v1", .msg⟩, vWrap), (⟨"v2", .msg⟩, vWrap)]
private def bsUnwrap : TamarinDyLean.Replay.Bindings :=
  [(⟨"lock10", .fresh⟩, .fresh 111), (⟨"L_h", .msg⟩, h1), (⟨"L_h2", .msg⟩, .fresh 120),
   (⟨"k", .msg⟩, k1), (⟨"m", .msg⟩, k1), (⟨"v", .msg⟩, vWrap)]

def i34 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnlock1, [82])⟩
def s34 : ExecTrace := runStep transition s33 i34
theorem r34 : s34.Reachable transition := reachable_step r33 i34
  (TamarinDyLean.Replay.wf sig unlock_L_h_11111121111111.deep bsUnlock1 (by native_decide) (by native_decide))

def i35 : transition.Input := ⟨.isend, (.app "pair" [h1, h1] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
theorem r35 : s35.Reachable transition := reachable_step r34 i35
  (Deriv.sound sig s34 (.app "pair" [.sent 51, .sent 51]) _ (by native_decide))

def i36 : transition.Input := ⟨.rule ⟨70, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [13, 86])⟩
def s36 : ExecTrace := runStep transition s35 i36
theorem r36 : s36.Reachable transition := reachable_step r35 i36
  (TamarinDyLean.Replay.wf sig in_L_h1_L_h2__112.deep bsWrap (by native_decide) (by native_decide))

def i37 : transition.Input := ⟨.rule ⟨71, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [88])⟩
def s37 : ExecTrace := runStep transition s36 i37
theorem r37 : s37.Reachable transition := reachable_step r36 i37
  (TamarinDyLean.Replay.wf sig lock_L_h1_1121.deep bsWrap (by native_decide) (by native_decide))

def i38 : transition.Input := ⟨.rule ⟨72, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [91])⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r38 : s38.Reachable transition := reachable_step r37 i38
  (TamarinDyLean.Replay.wf sig lookup_L_h1_as_v1_0_11211.deep bsWrap (by native_decide) (by native_decide))

def i39 : transition.Input := ⟨.rule ⟨74, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [93])⟩
def s39 : ExecTrace := runStep transition s38 i39
theorem r39 : s39.Reachable transition := reachable_step r38 i39
  (TamarinDyLean.Replay.wf sig if_eqattv1_wrap__0_112111.deep bsWrap (by native_decide) (by native_decide))

def i40 : transition.Input := ⟨.rule ⟨76, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [95])⟩
def s40 : ExecTrace := runStep transition s39 i40
theorem r40 : s40.Reachable transition := reachable_step r39 i40
  (TamarinDyLean.Replay.wf sig lookup_L_h2_as_v2_0_1121111.deep bsWrap (by native_decide) (by native_decide))

def i41 : transition.Input := ⟨.rule ⟨78, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [97])⟩
def s41 : ExecTrace := runStep transition s40 i41
theorem r41 : s41.Reachable transition := reachable_step r40 i41
  (TamarinDyLean.Replay.wf sig if_eqattv2_wrap__0_11211111.deep bsWrap (by native_decide) (by native_decide))

def i42 : transition.Input := ⟨.rule ⟨80, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [99])⟩
def s42 : ExecTrace := runStep transition s41 i42
theorem r42 : s42.Reachable transition := reachable_step r41 i42
  (TamarinDyLean.Replay.wf sig event_Wrapkeyv1_keyv2_112111111.deep bsWrap (by native_decide) (by native_decide))

def i43 : transition.Input := ⟨.rule ⟨81, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [101])⟩
def s43 : ExecTrace := runStep transition s42 i43
theorem r43 : s43.Reachable transition := reachable_step r42 i43
  (TamarinDyLean.Replay.wf sig out_senckeyv2_keyv1_1121111111.deep bsWrap (by native_decide) (by native_decide))

def i44 : transition.Input := ⟨.rule ⟨82, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsWrap, [103])⟩
def s44 : ExecTrace := runStep transition s43 i44
theorem r44 : s44.Reachable transition := reachable_step r43 i44
  (TamarinDyLean.Replay.wf sig unlock_L_h1_11211111111.deep bsWrap (by native_decide) (by native_decide))

def i45 : transition.Input := ⟨.isend, (.app "pair" [h1, .app "senc" [k1, k1]] : GTerm).eval sig⟩
def s45 : ExecTrace := runStep transition s44 i45
theorem r45 : s45.Reachable transition := reachable_step r44 i45
  (Deriv.sound sig s44 (.app "pair" [.sent 51, .sent 104]) _ (by native_decide))

def i46 : transition.Input := ⟨.rule ⟨88, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [10, 108])⟩
def s46 : ExecTrace := runStep transition s45 i46
theorem r46 : s46.Reachable transition := reachable_step r45 i46
  (TamarinDyLean.Replay.wf sig in_L_h_sencm_k__12.deep bsUnwrap (by native_decide) (by native_decide))

def i47 : transition.Input := ⟨.rule ⟨89, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [110])⟩
def s47 : ExecTrace := runStep transition s46 i47
theorem r47 : s47.Reachable transition := reachable_step r46 i47
  (TamarinDyLean.Replay.wf sig lock_L_h_121.deep bsUnwrap (by native_decide) (by native_decide))

def i48 : transition.Input := ⟨.rule ⟨90, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [113])⟩
def s48 : ExecTrace := runStep transition s47 i48
theorem r48 : s48.Reachable transition := reachable_step r47 i48
  (TamarinDyLean.Replay.wf sig lookup_L_h_as_v_0_1211.deep bsUnwrap (by native_decide) (by native_decide))

def i49 : transition.Input := ⟨.rule ⟨92, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [115])⟩
def s49 : ExecTrace := runStep transition s48 i49
theorem r49 : s49.Reachable transition := reachable_step r48 i49
  (TamarinDyLean.Replay.wf sig if_eqattv_wrap__0_12111.deep bsUnwrap (by native_decide) (by native_decide))

def i50 : transition.Input := ⟨.rule ⟨94, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [117])⟩
def s50 : ExecTrace := runStep transition s49 i50
theorem r50 : s50.Reachable transition := reachable_step r49 i50
  (TamarinDyLean.Replay.wf sig if_eqkeyv_k_0_121111.deep bsUnwrap (by native_decide) (by native_decide))

def i51 : transition.Input := ⟨.rule ⟨96, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [119])⟩
def s51 : ExecTrace := runStep transition s50 i51
theorem r51 : s51.Reachable transition := reachable_step r50 i51
  (TamarinDyLean.Replay.wf sig new_L_h2_1211111.deep bsUnwrap (by native_decide) (by native_decide))

def i52 : transition.Input := ⟨.rule ⟨97, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [122])⟩
def s52 : ExecTrace := runStep transition s51 i52
theorem r52 : s52.Reachable transition := reachable_step r51 i52
  (TamarinDyLean.Replay.wf sig event_UnwrappedL_h2_m_12111111.deep bsUnwrap (by native_decide) (by native_decide))

def i53 : transition.Input := ⟨.rule ⟨98, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [124])⟩
def s53 : ExecTrace := runStep transition s52 i53
theorem r53 : s53.Reachable transition := reachable_step r52 i53
  (TamarinDyLean.Replay.wf sig insert_L_h2_m_wrap__121111111.deep bsUnwrap (by native_decide) (by native_decide))

def i54 : transition.Input := ⟨.rule ⟨99, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [126])⟩
def s54 : ExecTrace := runStep transition s53 i54
theorem r54 : s54.Reachable transition := reachable_step r53 i54
  (TamarinDyLean.Replay.wf sig out_L_h2_1211111111.deep bsUnwrap (by native_decide) (by native_decide))

def i55 : transition.Input := ⟨.rule ⟨100, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsUnwrap, [128])⟩
def s55 : ExecTrace := runStep transition s54 i55
theorem r55 : s55.Reachable transition := reachable_step r54 i55
  (TamarinDyLean.Replay.wf sig unlock_L_h_12111111111.deep bsUnwrap (by native_decide) (by native_decide))

theorem linear : Linear TamarinDyLean.DFact s55 := linear_of_nodup s55 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s55 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end CanUnwrap

theorem can_unwrap_proof : can_unwrap :=
  (semantics_iff can_unwrap.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨CanUnwrap.s55, CanUnwrap.r55, CanUnwrap.linear, CanUnwrap.restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff CanUnwrap.s55) (by native_decide)⟩

end EncWrapDecUnwrap.Replay
