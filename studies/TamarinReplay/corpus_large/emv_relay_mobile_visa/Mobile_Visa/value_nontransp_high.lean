-- The replay of Tamarin's trace for lemma `value_nontransp_high` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa

set_option tamarin.corpusLemmas true

namespace Mobile_Visa_EMV_with_MagicBytes.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"amount", .pub⟩, .pub "$amount")]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := []
def i4 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"val1", .msg⟩, .pub "a"), (⟨"val2", .msg⟩, .pub "b"), (⟨"Terminal", .pub⟩, .pub "$Terminal.1")]
def i5 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [3, 7, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 14), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"value", .msg⟩, .pub "High"), (⟨"Terminal", .pub⟩, .pub "$Terminal"), (⟨"amount", .pub⟩, .pub "$amount")]
def i6 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [1, 12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"UN", .msg⟩, .fresh 14), (⟨"country", .msg⟩, .app "country" [.pub "a"]), (⟨"currency", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"amount", .pub⟩, .pub "$amount")]
def i8 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [20])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 24), (⟨"CA", .pub⟩, .pub "$CA")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 29), (⟨"privkCA", .fresh⟩, .fresh 24), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 38), (⟨"PAN", .fresh⟩, .fresh 35), (⟨"expDate", .fresh⟩, .fresh 36), (⟨"privkBank", .fresh⟩, .fresh 29), (⟨"privkCard", .fresh⟩, .fresh 37), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 29], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 29], .pub "$CA"]]], .fresh 24]]), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i11 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [31, 32, 33])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 48)]
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 38), (⟨"PAN", .fresh⟩, .fresh 35), (⟨"expDate", .fresh⟩, .fresh 36), (⟨"privkCard", .fresh⟩, .fresh 37), (⟨"ATC", .msg⟩, .fresh 48), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "Auth"), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"UN", .msg⟩, .fresh 14), (⟨"country", .msg⟩, .app "country" [.pub "a"]), (⟨"currency", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"perceivedAppMode", .msg⟩, .pub "nontransport"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "High"), (⟨"valueType", .msg⟩, .pub "High"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"amount", .pub⟩, .pub "$amount"), (⟨"furtherData", .pub⟩, .pub "$furtherData")]
def i13 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [22, 43, 41, 40, 42, 44, 50])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_Amount_High.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ModeSelector.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Terminal.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Sends_GPO_AnyValue_AnyMode_Visa.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 18]]]]]]]]]]]]]]]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_NonTransport_High.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_CA.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Bank.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Card_Visa.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high := (semantics_iff Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end Mobile_Visa_EMV_with_MagicBytes.Replay
