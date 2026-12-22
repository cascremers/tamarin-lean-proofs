-- The replay of Tamarin's trace for lemma `correctness_apple_high_transport_noAuth` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa

set_option tamarin.corpusLemmas true

namespace Mobile_Visa_EMV_with_MagicBytes.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.pub "?country", .app "pair" [.pub "?currency", .app "pair" [.pub "?date", .app "pair" [.pub "?typeP", .pub "?UN"]]]]]]]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "?TTQ"), (⟨"UN", .msg⟩, .pub "?UN"), (⟨"country", .msg⟩, .pub "?country"), (⟨"currency", .msg⟩, .pub "?currency"), (⟨"date", .msg⟩, .pub "?date"), (⟨"typeP", .msg⟩, .pub "?typeP"), (⟨"value", .msg⟩, .pub "High"), (⟨"amount", .pub⟩, .pub "$amount")]
def i3 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"amount", .pub⟩, .pub "$amount.1")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 14), (⟨"CA", .pub⟩, .pub "$CA")]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 19), (⟨"privkCA", .fresh⟩, .fresh 14), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 28), (⟨"PAN", .fresh⟩, .fresh 25), (⟨"expDate", .fresh⟩, .fresh 26), (⟨"privkBank", .fresh⟩, .fresh 19), (⟨"privkCard", .fresh⟩, .fresh 27), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 19], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 19], .pub "$CA"]]], .fresh 14]]), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i8 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [21, 22, 23])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 28), (⟨"PAN", .fresh⟩, .fresh 25), (⟨"expDate", .fresh⟩, .fresh 26), (⟨"privkCard", .fresh⟩, .fresh 27), (⟨"ATC", .msg⟩, .fresh 8), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"TTQ", .msg⟩, .pub "?TTQ"), (⟨"UN", .msg⟩, .pub "?UN"), (⟨"country", .msg⟩, .pub "?country"), (⟨"currency", .msg⟩, .pub "?currency"), (⟨"date", .msg⟩, .pub "?date"), (⟨"perceivedAppMode", .msg⟩, .pub "transport"), (⟨"typeP", .msg⟩, .pub "?typeP"), (⟨"value", .msg⟩, .pub "High"), (⟨"valueType", .msg⟩, .pub "High"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"amount", .pub⟩, .pub "$amount"), (⟨"furtherData", .pub⟩, .pub "$furtherData")]
def i9 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [6, 33, 31, 30, 32, 34, 10])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.fresh 25, .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "noAuth", .pub "?cardValue"], .pub "?format"]]], .app "pair" [.pub "?AC", .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "noAuth"]]]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := []
def i11 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := []
def i12 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"mode", .msg⟩, .pub "transport"), (⟨"optBytes", .msg⟩, .pub "MagicBytes"), (⟨"val1", .msg⟩, .pub "a"), (⟨"val2", .msg⟩, .pub "b"), (⟨"Terminal", .pub⟩, .pub "$Terminal.2")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [44, 48, 3])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 52), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"mode", .msg⟩, .pub "transport"), (⟨"optBytes", .msg⟩, .pub "MagicBytes"), (⟨"value", .msg⟩, .pub "High"), (⟨"Terminal", .pub⟩, .pub "$Terminal.1"), (⟨"amount", .pub⟩, .pub "$amount.1")]
def i14 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [13, 50])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 52), (⟨"channelID", .fresh⟩, .fresh 57), (⟨"AC", .msg⟩, .pub "?AC"), (⟨"ATC", .msg⟩, .pub "?ATC.1"), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"CID", .msg⟩, .pub "?CID"), (⟨"CTQ", .msg⟩, .pub "noAuth"), (⟨"PAN", .msg⟩, .fresh 25), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"amount", .msg⟩, .pub "$amount.1"), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"expDate", .msg⟩, .pub "?expDate.1"), (⟨"furtherData", .msg⟩, .pub "?furtherData.1"), (⟨"mode", .msg⟩, .pub "transport"), (⟨"perceivedAppMode", .msg⟩, .pub "?format"), (⟨"pubkBank", .msg⟩, .app "pk" [.fresh 19]), (⟨"sign2", .msg⟩, .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 19], .pub "$CA"]]], .fresh 14]), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "High"), (⟨"valueType", .msg⟩, .pub "?cardValue"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA"), (⟨"Terminal", .pub⟩, .pub "$Terminal")]
def i15 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [42, 55, 34, 22])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Terminal"), (⟨"channelID", .msg⟩, .app "pair" [.fresh 57, .app "pair" [.pub "Visa", .pub "1"]]), (⟨"msg", .msg⟩, .app "pair" [.fresh 25, .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.app "pair" [.pub "noAuth", .pub "?cardValue"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount.1", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 52]]]]]]], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "?AC", .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "noAuth", .pub "?cardValue"], .pub "?format"]]], .pub "transport"]]]]]]])]
def i16 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [60])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 28), (⟨"PAN", .fresh⟩, .fresh 25), (⟨"AC", .msg⟩, .pub "?AC"), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "?furtherData.1"]), (⟨"ATC", .msg⟩, .pub "?ATC.1"), (⟨"CID", .msg⟩, .pub "?CID"), (⟨"CVM", .msg⟩, .app "pair" [.pub "noAuth", .pub "?cardValue"]), (⟨"MCC", .msg⟩, .pub "transport"), (⟨"UN", .msg⟩, .fresh 52), (⟨"amount", .msg⟩, .pub "$amount.1"), (⟨"cardValidation", .msg⟩, .pub "noAuth"), (⟨"cardValue", .msg⟩, .pub "?cardValue"), (⟨"channelID", .msg⟩, .fresh 57), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"format", .msg⟩, .pub "?format"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "High"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Terminal", .pub⟩, .pub "$Terminal")]
def i17 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [62, 33, 34])⟩
def s17 : ExecTrace := runStep transition s16 i17

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.pub "?country", .app "pair" [.pub "?currency", .app "pair" [.pub "?date", .app "pair" [.pub "?typeP", .pub "?UN"]]]]]]]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ModeSelector.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_Transport.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_Amount_High.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_CA.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Bank.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Card_Visa.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.app "snd" [.sent 40]]]], .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "noAuth", .pub "?cardValue"], .pub "?format"]]], .app "pair" [.pub "?AC", .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "noAuth"]]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Terminal.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Sends_GPO_AnyValue_AnyMode_Visa.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.NonTransportTerminal_Receives_Records_EMV_Visa.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Bank_Network.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Bank_Receives_AC_Visa_noIAD_check.deep bs17 (by native_decide) (by native_decide))

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s17).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s17 Mobile_Visa_EMV_with_MagicBytes.correctness_apple_high_transport_noAuth.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s17))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Mobile_Visa_EMV_with_MagicBytes.correctness_apple_high_transport_noAuth := (semantics_iff Mobile_Visa_EMV_with_MagicBytes.correctness_apple_high_transport_noAuth.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s17, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s17) (by native_decide)⟩
end Mobile_Visa_EMV_with_MagicBytes.Replay
