-- The replay of Tamarin's trace for lemma `Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung

set_option tamarin.corpusLemmas true

namespace Visa_PinPlasticAppleSamsung.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "VISA_AID" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "someMagic" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?WUPA" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.pub "READRECORD" : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := []
def i5 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := []
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"mccType", .msg⟩, .pub "transit"), (⟨"Term", .pub⟩, .pub "$Term")]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"Term", .pub⟩, .pub "$Term")]
def i8 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 20), (⟨"Term", .pub⟩, .pub "$Term")]
def i9 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [1, 16, 9])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 26), (⟨"CA", .pub⟩, .pub "$CA")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 31), (⟨"privkCA", .fresh⟩, .fresh 26), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := []
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 43), (⟨"PIN", .fresh⟩, .fresh 45), (⟨"Track2", .fresh⟩, .fresh 42), (⟨"privkBank", .fresh⟩, .fresh 31), (⟨"privkCard", .fresh⟩, .fresh 44), (⟨"DeviceType", .msg⟩, .pub "Apple"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i14 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [33, 34, 39])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 43), (⟨"PIN", .fresh⟩, .fresh 45), (⟨"Track2", .fresh⟩, .fresh 42), (⟨"privkCard", .fresh⟩, .fresh 44), (⟨"WUPA", .msg⟩, .pub "?WUPA"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 44]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [3, 5, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 52), (⟨"Nc", .fresh⟩, .fresh 53), (⟨"PIN", .fresh⟩, .fresh 45), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"KM", .msg⟩, .fresh 43), (⟨"Track2", .msg⟩, .fresh 42), (⟨"UN", .msg⟩, .fresh 20), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]]), (⟨"cvmReq", .msg⟩, .pub "cvm_req"), (⟨"privkCard", .msg⟩, .fresh 44), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 44]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i16 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [25, 47, 50])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Apple", .pub "NoCDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 52, .fresh 43], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 52, .app "pair" [.pub "Apple", .pub "NoCDCVM"]]]]], .app "pair" [.fresh 52, .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"], .app "pair" [.app "sign" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "h" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "pair" [.fresh 20, .app "pair" [.pub "amount_high", .app "pair" [.fresh 53, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]]]]]]]]], .fresh 44], .fresh 42]]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"AC", .msg⟩, .app "MAC" [.app "aenc" [.fresh 52, .fresh 43], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 52, .app "pair" [.pub "Apple", .pub "NoCDCVM"]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 52), (⟨"CTQ", .msg⟩, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]), (⟨"IAD", .msg⟩, .app "pair" [.pub "Apple", .pub "NoCDCVM"]), (⟨"MCC", .msg⟩, .pub "transit"), (⟨"PDOL_DATA", .msg⟩, .app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]]), (⟨"SDAD", .msg⟩, .app "sign" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "h" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "pair" [.fresh 20, .app "pair" [.pub "amount_high", .app "pair" [.fresh 53, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]]]]]]]]], .fresh 44]), (⟨"Track2", .msg⟩, .fresh 42), (⟨"Term", .pub⟩, .pub "$Term")]
def i18 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [58, 22])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"PIN", .fresh⟩, .fresh 45), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"CTQ", .msg⟩, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]), (⟨"DeviceType", .msg⟩, .pub "Apple"), (⟨"KM", .msg⟩, .fresh 43), (⟨"Nc", .msg⟩, .fresh 53), (⟨"Track2", .msg⟩, .fresh 42), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]]), (⟨"privkCard", .msg⟩, .fresh 44), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 44]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i19 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [47, 7, 55])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "pair" [.fresh 42, .app "pair" [.app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]], .app "pair" [.app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]], .app "pair" [.fresh 53, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]]]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"sessionID", .fresh⟩, .fresh 66), (⟨"AC", .msg⟩, .app "MAC" [.app "aenc" [.fresh 52, .fresh 43], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 52, .app "pair" [.pub "Apple", .pub "NoCDCVM"]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 52), (⟨"CTQ", .msg⟩, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]), (⟨"IAD", .msg⟩, .app "pair" [.pub "Apple", .pub "NoCDCVM"]), (⟨"MCC", .msg⟩, .pub "transit"), (⟨"Nc", .msg⟩, .fresh 53), (⟨"SDAD", .msg⟩, .app "sign" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "h" [.app "pair" [.pub "95", .app "pair" [.fresh 52, .app "pair" [.fresh 20, .app "pair" [.pub "amount_high", .app "pair" [.fresh 53, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]]]]]]]]], .fresh 44]), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "onlineOffline"]), (⟨"Track2", .msg⟩, .fresh 42), (⟨"UN", .msg⟩, .fresh 20), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"pubkBank", .msg⟩, .app "pk" [.fresh 31]), (⟨"pubkCA", .msg⟩, .app "pk" [.fresh 26]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 44]), (⟨"sigBank", .msg⟩, .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]), (⟨"sigCA", .msg⟩, .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]), (⟨"sign1", .msg⟩, .app "sign" [.app "pair" [.pub "03", .app "pair" [.pub "$CA", .app "pair" [.app "pk" [.fresh 26], .pub "$CA"]]], .fresh 26]), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA"), (⟨"Term", .pub⟩, .pub "$Term")]
def i21 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [60, 65, 29])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Term"), (⟨"channelID", .msg⟩, .fresh 66), (⟨"msg", .msg⟩, .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Apple", .pub "NoCDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 52, .fresh 43], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .fresh 20]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 52, .app "pair" [.pub "Apple", .pub "NoCDCVM"]]]]], .app "pair" [.fresh 52, .app "pair" [.fresh 42, .pub "transit"]]]]]])]
def i22 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [68])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 52), (⟨"DeviceType", .msg⟩, .pub "Apple"), (⟨"IAD", .msg⟩, .app "pair" [.pub "Apple", .pub "NoCDCVM"]), (⟨"KM", .msg⟩, .fresh 43), (⟨"MCC", .msg⟩, .pub "transit"), (⟨"PIN", .msg⟩, .fresh 45), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "onlineOffline"]), (⟨"Track2", .msg⟩, .fresh 42), (⟨"UN", .msg⟩, .fresh 20), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 31], .pub "$CA"]]], .fresh 26]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 42, .app "pair" [.app "pk" [.fresh 44], .pub "$Bank"]]], .fresh 31]]), (⟨"privkCard", .msg⟩, .fresh 44), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 44]), (⟨"sessionID", .msg⟩, .fresh 66), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i23 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [71, 47])⟩
def s23 : ExecTrace := runStep transition s22 i23

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "VISA_AID") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "someMagic") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?WUPA") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "READRECORD") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Amounts.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.MCCcodes.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Terminal.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_PreTransaction_NFC_Data_Transit.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_GPO_H_Transit_Visa.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "onlineOffline"], .app "pair" [.pub "amount_high", .app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.DeviceType.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Visa_notAuthenticatedAIP.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Apple_Locked_Processes_MagicBytes_WUPA.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Apple", .pub "NoCDCVM"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 56]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 56]]]], .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 56]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 56]]]]]]]]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Process_AC_fDDAmode.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Card_Responds_To_READRECORD.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 56]]]]]], .app "pair" [.app "pair" [.app "pair" [.pub "04", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 56]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "fst" [.app "fst" [.app "snd" [.sent 63]]]]]], .pub "$Bank"]]], .app "snd" [.app "fst" [.app "snd" [.sent 63]]]], .app "pair" [.app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "fst" [.app "fst" [.app "snd" [.app "snd" [.sent 63]]]]]]], .pub "$CA"]]], .app "snd" [.app "fst" [.app "snd" [.app "snd" [.sent 63]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 63]]]], .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]]]]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Checks_SDAD_Without_authAIP.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Bank_Network.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Bank_response_to_Terminal_NoPIN.deep bs23 (by native_decide) (by native_decide))

theorem reachable : s23.Reachable transition := r23

theorem linear : Linear TamarinDyLean.DFact s23 := linear_of_nodup s23 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s23).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s23 Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s23))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s23 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic := (semantics_iff Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s23, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s23) (by native_decide)⟩
end Visa_PinPlasticAppleSamsung.Replay
