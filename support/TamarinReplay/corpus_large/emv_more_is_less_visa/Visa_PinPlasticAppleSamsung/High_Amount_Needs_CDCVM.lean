-- The replay of Tamarin's trace for lemma `High_Amount_Needs_CDCVM` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung

set_option tamarin.corpusLemmas true

namespace Visa_PinPlasticAppleSamsung.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "VISA_AID" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "no_cvm_req", .pub "notset"], .app "pair" [.pub "?amount", .pub "?UN.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 4), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 9), (⟨"CA", .pub⟩, .pub "$CA")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := []
def i5 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 18), (⟨"privkCA", .fresh⟩, .fresh 4), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 24), (⟨"privkCA", .fresh⟩, .fresh 9), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := []
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 36), (⟨"PIN", .fresh⟩, .fresh 38), (⟨"Track2", .fresh⟩, .fresh 35), (⟨"privkBank", .fresh⟩, .fresh 18), (⟨"privkCard", .fresh⟩, .fresh 37), (⟨"DeviceType", .msg⟩, .pub "TapnPinPlastic"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .fresh 9]]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [20, 27, 34])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 42), (⟨"PIN", .fresh⟩, .fresh 38), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"KM", .msg⟩, .fresh 36), (⟨"Track2", .msg⟩, .fresh 35), (⟨"UN", .msg⟩, .pub "?UN.1"), (⟨"amount", .msg⟩, .pub "?amount"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .fresh 9]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .fresh 18]]), (⟨"privkCard", .msg⟩, .fresh 37), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 37]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i10 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [3, 40])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := []
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"mccType", .msg⟩, .pub "retail"), (⟨"Term", .pub⟩, .pub "$Term")]
def i12 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [47])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 50), (⟨"Term", .pub⟩, .pub "$Term")]
def i13 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [1, 49, 15])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 50]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 56), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"KM", .msg⟩, .fresh 36), (⟨"PIN", .msg⟩, .fresh 38), (⟨"Track2", .msg⟩, .fresh 35), (⟨"UN", .msg⟩, .fresh 50), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .fresh 9]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .fresh 18]]), (⟨"privkCard", .msg⟩, .fresh 37), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 37]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i15 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [55, 40])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 56, .fresh 36], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 50]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 56, .app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"]]]]], .app "pair" [.fresh 56, .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .fresh 35]]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"sessionID", .fresh⟩, .fresh 61), (⟨"AC", .msg⟩, .app "MAC" [.app "aenc" [.fresh 56, .fresh 36], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 50]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 56, .app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 56), (⟨"IAD", .msg⟩, .app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"]), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 35), (⟨"UN", .msg⟩, .fresh 50), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i17 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [60, 52, 41])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Term"), (⟨"channelID", .msg⟩, .fresh 61), (⟨"msg", .msg⟩, .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 50]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 56, .fresh 36], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 50]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 56, .app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"]]]]], .app "pair" [.fresh 56, .app "pair" [.fresh 35, .pub "retail"]]]]]])]
def i18 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [63])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 56), (⟨"DeviceType", .msg⟩, .pub "TapnPinPlastic"), (⟨"IAD", .msg⟩, .app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"]), (⟨"KM", .msg⟩, .fresh 36), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"PIN", .msg⟩, .fresh 38), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 35), (⟨"UN", .msg⟩, .fresh 50), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 24], .pub "$CA"]]], .fresh 9]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 35, .app "pair" [.app "pk" [.fresh 37], .pub "$Bank"]]], .fresh 18]]), (⟨"privkCard", .msg⟩, .fresh 37), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 37]), (⟨"sessionID", .msg⟩, .fresh 61), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i19 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [66, 40])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "VISA_AID") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "no_cvm_req", .pub "notset"], .app "pair" [.pub "?amount", .pub "?UN.1"]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Amounts.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.DeviceType.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Visa_notAuthenticatedAIP.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Card_TapnPin_Responds_To_GPO_noCDCVM_Visa.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.MCCcodes.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Terminal.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_GPO_High_Retail_Visa.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .app "snd" [.app "snd" [.app "snd" [.sent 53]]]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Card_TapnPin_Responds_To_GPO_noCDCVM_cvmreq_Online_Pin_Req_Visa.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "TapnPinPlastic", .pub "NoCDCVM"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 58]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 58]]]], .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 44]]]]]]]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Process_AC_High_CDCVM_EMVmode.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Bank_Network.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Bank_response_to_Terminal_NoPIN.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM := fun h => TamarinDyLean.ev_false (actionAt_iff s19) (by native_decide) (((semantics_iff Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s19 reachable linear restrictions_hold)
end Visa_PinPlasticAppleSamsung.Replay
