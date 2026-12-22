-- The replay of Tamarin's trace for lemma `correctness_general` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa

set_option tamarin.corpusLemmas true

namespace Mobile_Visa_EMV_with_MagicBytes.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"val1", .msg⟩, .pub "a"), (⟨"val2", .msg⟩, .pub "b"), (⟨"Terminal", .pub⟩, .pub "$Terminal")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 5, 8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"amount", .pub⟩, .pub "$amount")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 14), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"value", .msg⟩, .pub "High"), (⟨"Terminal", .pub⟩, .pub "$Terminal.1"), (⟨"amount", .pub⟩, .pub "$amount")]
def i6 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 10])⟩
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
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 38), (⟨"PAN", .fresh⟩, .fresh 35), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i14 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [44, 43])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.fresh 35, .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]], .app "pair" [.app "MAC" [.app "f" [.fresh 38, .pub "?ATC.1"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]]]]]], .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "Auth"]]]]]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 14), (⟨"channelID", .fresh⟩, .fresh 59), (⟨"AC", .msg⟩, .app "MAC" [.app "f" [.fresh 38, .pub "?ATC.1"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]]]]]]), (⟨"ATC", .msg⟩, .pub "?ATC.1"), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "Auth"), (⟨"CID", .msg⟩, .pub "?CID"), (⟨"CTQ", .msg⟩, .pub "Auth"), (⟨"PAN", .msg⟩, .fresh 35), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"amount", .msg⟩, .pub "$amount"), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"expDate", .msg⟩, .pub "?expDate.1"), (⟨"furtherData", .msg⟩, .pub "?furtherData.1"), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"perceivedAppMode", .msg⟩, .pub "nontransport"), (⟨"pubkBank", .msg⟩, .app "pk" [.fresh 29]), (⟨"sign2", .msg⟩, .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 29], .pub "$CA"]]], .fresh 24]), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "High"), (⟨"valueType", .msg⟩, .pub "?cardValue"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA"), (⟨"Terminal", .pub⟩, .pub "$Terminal.2")]
def i16 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [58, 17, 44, 32])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Terminal.2"), (⟨"channelID", .msg⟩, .app "pair" [.fresh 59, .app "pair" [.pub "Visa", .pub "1"]]), (⟨"msg", .msg⟩, .app "pair" [.fresh 35, .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]], .app "pair" [.pub "?ATC.1", .app "pair" [.app "MAC" [.app "f" [.fresh 38, .pub "?ATC.1"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]]]]]], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]], .pub "nontransport"]]]]]]])]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [62])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 38), (⟨"PAN", .fresh⟩, .fresh 35), (⟨"AC", .msg⟩, .app "MAC" [.app "f" [.fresh 38, .pub "?ATC.1"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 14]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "?furtherData.1"]), (⟨"ATC", .msg⟩, .pub "?ATC.1"), (⟨"CID", .msg⟩, .pub "?CID"), (⟨"CVM", .msg⟩, .app "pair" [.pub "Auth", .pub "?cardValue"]), (⟨"MCC", .msg⟩, .pub "nontransport"), (⟨"UN", .msg⟩, .fresh 14), (⟨"amount", .msg⟩, .pub "$amount"), (⟨"cardValidation", .msg⟩, .pub "Auth"), (⟨"cardValue", .msg⟩, .pub "?cardValue"), (⟨"channelID", .msg⟩, .fresh 59), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"format", .msg⟩, .pub "nontransport"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "High"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Terminal", .pub⟩, .pub "$Terminal.2")]
def i18 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [64, 43, 44])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ModeSelector.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Terminal.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_Amount_High.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Sends_GPO_AnyValue_AnyMode_Visa.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 18]]]]]]]]]]]]]]]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_NonTransport_High.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_CA.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Bank.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Card_Visa.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Compromise_Bank_Card_ShK.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.app "snd" [.sent 54]]]], .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]], .app "pair" [.app "MAC" [.app "f" [.sent 56, .pub "?ATC.1"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "High", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 18]]]]]]]]]]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "?ATC.1", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "Auth", .pub "?cardValue"], .pub "nontransport"]]]]]]], .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "Auth"]]]]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.NonTransportTerminal_Receives_Records_EMV_Visa.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Bank_Network.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Bank_ChecksMCC_noCheckCVR.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 Mobile_Visa_EMV_with_MagicBytes.correctness_general.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Mobile_Visa_EMV_with_MagicBytes.correctness_general := (semantics_iff Mobile_Visa_EMV_with_MagicBytes.correctness_general.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s18, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s18) (by native_decide)⟩
end Mobile_Visa_EMV_with_MagicBytes.Replay
