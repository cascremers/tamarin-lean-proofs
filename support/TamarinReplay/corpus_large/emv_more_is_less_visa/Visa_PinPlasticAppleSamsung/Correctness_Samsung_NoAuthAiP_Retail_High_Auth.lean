-- The replay of Tamarin's trace for lemma `Correctness_Samsung_NoAuthAiP_Retail_High_Auth` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung

set_option tamarin.corpusLemmas true

namespace Visa_PinPlasticAppleSamsung.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?WUPA" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "VISA_AID" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "READRECORD" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "?cvmReq", .pub "onlineOffline"], .app "pair" [.pub "amount_zero", .pub "?UN.1"]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.pub "?WUPA.1" : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 10), (⟨"CA", .pub⟩, .pub "$CA")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 15), (⟨"privkCA", .fresh⟩, .fresh 10), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := []
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 27), (⟨"PIN", .fresh⟩, .fresh 29), (⟨"Track2", .fresh⟩, .fresh 26), (⟨"privkBank", .fresh⟩, .fresh 15), (⟨"privkCard", .fresh⟩, .fresh 28), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17, 18, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 27), (⟨"PIN", .fresh⟩, .fresh 29), (⟨"Track2", .fresh⟩, .fresh 26), (⟨"privkCard", .fresh⟩, .fresh 28), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"WUPA", .msg⟩, .pub "?WUPA.1"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i10 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [9, 31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 36), (⟨"Nc", .fresh⟩, .fresh 37), (⟨"PIN", .fresh⟩, .fresh 29), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"KM", .msg⟩, .fresh 27), (⟨"MagicBytes", .msg⟩, .pub "ignoredMagic"), (⟨"Track2", .msg⟩, .fresh 26), (⟨"UN", .msg⟩, .pub "?UN.1"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"cvmReq", .msg⟩, .pub "?cvmReq"), (⟨"privkCard", .msg⟩, .fresh 28), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i11 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [7, 31, 34])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := []
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"mccType", .msg⟩, .pub "retail"), (⟨"Term", .pub⟩, .pub "$Term")]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [43])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"Term", .pub⟩, .pub "$Term")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [45])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 27), (⟨"PIN", .fresh⟩, .fresh 29), (⟨"Track2", .fresh⟩, .fresh 26), (⟨"privkCard", .fresh⟩, .fresh 28), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"WUPA", .msg⟩, .pub "?WUPA"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i15 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [1, 31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := []
def i16 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 55), (⟨"Term", .pub⟩, .pub "$Term")]
def i17 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [3, 45, 52])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 55]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 61), (⟨"PIN", .fresh⟩, .fresh 29), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"KM", .msg⟩, .fresh 27), (⟨"MagicBytes", .msg⟩, .pub "ignoredMagic"), (⟨"Track2", .msg⟩, .fresh 26), (⟨"UN", .msg⟩, .fresh 55), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"cvmReq", .msg⟩, .pub "cvm_req"), (⟨"privkCard", .msg⟩, .fresh 28), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i19 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [60, 31, 49])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"PIN", .fresh⟩, .fresh 29), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"CTQ", .msg⟩, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"KM", .msg⟩, .fresh 27), (⟨"Nc", .msg⟩, .fresh 37), (⟨"Track2", .msg⟩, .fresh 26), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"privkCard", .msg⟩, .fresh 28), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i20 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [31, 5, 39])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 61, .fresh 27], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 55]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 61, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]], .app "pair" [.fresh 61, .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .fresh 26]]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"sessionID", .fresh⟩, .fresh 68), (⟨"AC", .msg⟩, .app "MAC" [.app "aenc" [.fresh 61, .fresh 27], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 55]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 61, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 61), (⟨"IAD", .msg⟩, .app "pair" [.pub "Samsung", .pub "CDCVM"]), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 26), (⟨"UN", .msg⟩, .fresh 55), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i22 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [67, 57, 32])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Term"), (⟨"channelID", .msg⟩, .fresh 68), (⟨"msg", .msg⟩, .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 55]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 61, .fresh 27], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 55]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 61, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]], .app "pair" [.fresh 61, .app "pair" [.fresh 26, .pub "retail"]]]]]])]
def i23 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [70])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 61), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"IAD", .msg⟩, .app "pair" [.pub "Samsung", .pub "CDCVM"]), (⟨"KM", .msg⟩, .fresh 27), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"PIN", .msg⟩, .fresh 29), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 26), (⟨"UN", .msg⟩, .fresh 55), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 15], .pub "$CA"]]], .fresh 10]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 26, .app "pair" [.app "pk" [.fresh 28], .pub "$Bank"]]], .fresh 15]]), (⟨"privkCard", .msg⟩, .fresh 28), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 28]), (⟨"sessionID", .msg⟩, .fresh 68), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i24 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [73, 31])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?WUPA") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "VISA_AID") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "READRECORD") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "?cvmReq", .pub "onlineOffline"], .app "pair" [.pub "amount_zero", .pub "?UN.1"]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.pub "?WUPA.1") _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.DeviceType.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Visa_notAuthenticatedAIP.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Ignores_MagicBytes_SamsungOrPlastic_locked_Processes_WUPA.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Samsung_Responds_To_GPO_Zero_noCDCVM_Transit_Visa.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.MCCcodes.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Terminal.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_PreTransaction_NFC_Data_Retail.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Amounts.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_GPO_High_Retail_Visa.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .app "snd" [.app "snd" [.app "snd" [.sent 58]]]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Card_Responds_To_READRECORD.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 63]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 63]]]], .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .app "fst" [.sent 65]]]]]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Process_AC_High_CDCVM_EMVmode.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Bank_Network.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Bank_response_to_Terminal_NoPIN.deep bs24 (by native_decide) (by native_decide))

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s24).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s24 Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s24))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth := (semantics_iff Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s24, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s24) (by native_decide)⟩
end Visa_PinPlasticAppleSamsung.Replay
