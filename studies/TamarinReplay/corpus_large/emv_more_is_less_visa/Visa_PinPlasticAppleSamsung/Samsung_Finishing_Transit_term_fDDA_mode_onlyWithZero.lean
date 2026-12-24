-- The replay of Tamarin's trace for lemma `Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` (spthy2lean replay,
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
def i6 : transition.Input := ⟨.isend, (.pub "?WUPA.2" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := []
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"mccType", .msg⟩, .pub "transit"), (⟨"Term", .pub⟩, .pub "$Term.1")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"Term", .pub⟩, .pub "$Term.1")]
def i9 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [16])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := []
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := []
def i11 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := []
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"mccType", .msg⟩, .pub "retail"), (⟨"Term", .pub⟩, .pub "$Term")]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [31])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 34), (⟨"Term", .pub⟩, .pub "$Term")]
def i14 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [3, 33, 21])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 38), (⟨"CA", .pub⟩, .pub "$CA.3")]
def i15 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 43), (⟨"privkCA", .fresh⟩, .fresh 38), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA.3")]
def i16 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [40])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 49), (⟨"CA", .pub⟩, .pub "$CA")]
def i17 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 54), (⟨"privkCA", .fresh⟩, .fresh 49), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA")]
def i18 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [51])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 61), (⟨"PIN", .fresh⟩, .fresh 63), (⟨"Track2", .fresh⟩, .fresh 60), (⟨"privkBank", .fresh⟩, .fresh 43), (⟨"privkCard", .fresh⟩, .fresh 62), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i19 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [45, 57, 25])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 61), (⟨"PIN", .fresh⟩, .fresh 63), (⟨"Track2", .fresh⟩, .fresh 60), (⟨"privkCard", .fresh⟩, .fresh 62), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"WUPA", .msg⟩, .pub "?WUPA.1"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i20 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [9, 65])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 70), (⟨"Nc", .fresh⟩, .fresh 71), (⟨"PIN", .fresh⟩, .fresh 63), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"KM", .msg⟩, .fresh 61), (⟨"MagicBytes", .msg⟩, .pub "ignoredMagic"), (⟨"Track2", .msg⟩, .fresh 60), (⟨"UN", .msg⟩, .pub "?UN.1"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"cvmReq", .msg⟩, .pub "?cvmReq"), (⟨"privkCard", .msg⟩, .fresh 62), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [7, 65, 68])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"PIN", .fresh⟩, .fresh 63), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"CTQ", .msg⟩, .app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_not_used"]), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"KM", .msg⟩, .fresh 61), (⟨"Nc", .msg⟩, .fresh 71), (⟨"Track2", .msg⟩, .fresh 60), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"privkCard", .msg⟩, .fresh 62), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i22 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [65, 5, 73])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 61), (⟨"PIN", .fresh⟩, .fresh 63), (⟨"Track2", .fresh⟩, .fresh 60), (⟨"privkCard", .fresh⟩, .fresh 62), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"WUPA", .msg⟩, .pub "?WUPA.2"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i23 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [11, 65])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 34]]] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 82), (⟨"PIN", .fresh⟩, .fresh 63), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"KM", .msg⟩, .fresh 61), (⟨"MagicBytes", .msg⟩, .pub "ignoredMagic"), (⟨"Track2", .msg⟩, .fresh 60), (⟨"UN", .msg⟩, .fresh 34), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"cvmReq", .msg⟩, .pub "cvm_req"), (⟨"privkCard", .msg⟩, .fresh 62), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i25 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [81, 65, 78])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 82, .fresh 61], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 34]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 82, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]], .app "pair" [.fresh 82, .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .fresh 60]]]]] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := []
def i27 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 92), (⟨"CA", .pub⟩, .pub "$CA.2")]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 97), (⟨"privkCA", .fresh⟩, .fresh 92), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"CA", .pub⟩, .pub "$CA.2")]
def i29 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [94])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 103), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i30 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 108), (⟨"privkCA", .fresh⟩, .fresh 103), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i31 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [105])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 115), (⟨"PIN", .fresh⟩, .fresh 117), (⟨"Track2", .fresh⟩, .fresh 114), (⟨"privkBank", .fresh⟩, .fresh 97), (⟨"privkCard", .fresh⟩, .fresh 116), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 108], .pub "$CA.1"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 108], .pub "$CA.1"]]], .fresh 103]]), (⟨"Bank", .pub⟩, .pub "$Bank.1")]
def i32 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [99, 111, 88])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"KM", .fresh⟩, .fresh 115), (⟨"PIN", .fresh⟩, .fresh 117), (⟨"Track2", .fresh⟩, .fresh 114), (⟨"privkCard", .fresh⟩, .fresh 116), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"WUPA", .msg⟩, .pub "?WUPA"), (⟨"cardAIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 108], .pub "$CA.1"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 108], .pub "$CA.1"]]], .fresh 103]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 114, .app "pair" [.app "pk" [.fresh 116], .pub "$Bank.1"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 114, .app "pair" [.app "pk" [.fresh 116], .pub "$Bank.1"]]], .fresh 97]]), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 116]), (⟨"Bank", .pub⟩, .pub "$Bank.1")]
def i33 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [1, 119])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"sessionID", .fresh⟩, .fresh 124), (⟨"AC", .msg⟩, .app "MAC" [.app "aenc" [.fresh 82, .fresh 61], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 34]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 82, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 82), (⟨"IAD", .msg⟩, .app "pair" [.pub "Samsung", .pub "CDCVM"]), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 60), (⟨"UN", .msg⟩, .fresh 34), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i34 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [86, 36, 66])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Term"), (⟨"channelID", .msg⟩, .fresh 124), (⟨"msg", .msg⟩, .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 34]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "MAC" [.app "aenc" [.fresh 82, .fresh 61], .app "pair" [.app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .fresh 34]], .app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.fresh 82, .app "pair" [.pub "Samsung", .pub "CDCVM"]]]]], .app "pair" [.fresh 82, .app "pair" [.fresh 60, .pub "retail"]]]]]])]
def i35 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [126])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "DDA"]), (⟨"ATC", .msg⟩, .fresh 82), (⟨"DeviceType", .msg⟩, .pub "Samsung"), (⟨"IAD", .msg⟩, .app "pair" [.pub "Samsung", .pub "CDCVM"]), (⟨"KM", .msg⟩, .fresh 61), (⟨"MCC", .msg⟩, .pub "retail"), (⟨"PIN", .msg⟩, .fresh 63), (⟨"TTQ", .msg⟩, .app "pair" [.pub "cvm_req", .pub "notset"]), (⟨"Track2", .msg⟩, .fresh 60), (⟨"UN", .msg⟩, .fresh 34), (⟨"amount", .msg⟩, .pub "amount_high"), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 54], .pub "$CA"]]], .fresh 49]]), (⟨"certCard", .msg⟩, .app "pair" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .app "sign" [.app "pair" [.pub "04", .app "pair" [.fresh 60, .app "pair" [.app "pk" [.fresh 62], .pub "$Bank"]]], .fresh 43]]), (⟨"privkCard", .msg⟩, .fresh 62), (⟨"pubkCard", .msg⟩, .app "pk" [.fresh 62]), (⟨"sessionID", .msg⟩, .fresh 124), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Term", .pub⟩, .pub "$Term")]
def i36 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [129, 65])⟩
def s36 : ExecTrace := runStep transition s35 i36

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?WUPA") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "VISA_AID") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "READRECORD") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "?cvmReq", .pub "onlineOffline"], .app "pair" [.pub "amount_zero", .pub "?UN.1"]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.pub "?WUPA.1") _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.pub "?WUPA.2") _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.MCCcodes.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Terminal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_PreTransaction_NFC_Data_Transit.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Amounts.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.DeviceType.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.MCCcodes.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Terminal.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Sends_GPO_High_Retail_Visa.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Visa_notAuthenticatedAIP.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Ignores_MagicBytes_SamsungOrPlastic_locked_Processes_WUPA.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Samsung_Responds_To_GPO_Zero_noCDCVM_Transit_Visa.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Card_Responds_To_READRECORD.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.app "pair" [.pub "GPO", .app "pair" [.app "pair" [.pub "cvm_req", .pub "notset"], .app "pair" [.pub "amount_high", .app "snd" [.app "snd" [.app "snd" [.sent 37]]]]]]) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.app "pair" [.app "pair" [.pub "EMV", .pub "DDA"], .app "pair" [.app "pair" [.pub "Samsung", .pub "CDCVM"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 84]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 84]]]], .app "pair" [.app "pair" [.pub "Online_Not_Pin_Req", .pub "CTQ_CDCVM_used"], .app "fst" [.sent 76]]]]]]) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.DeviceType.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_CA.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Bank.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Create_Visa_notAuthenticatedAIP.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Process_AC_High_CDCVM_EMVmode.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Terminal_Bank_Network.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig Visa_PinPlasticAppleSamsung.Bank_response_to_Terminal_NoPIN.deep bs36 (by native_decide) (by native_decide))

theorem reachable : s36.Reachable transition := r36

theorem linear : Linear TamarinDyLean.DFact s36 := linear_of_nodup s36 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s36).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s36 Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s36))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s36 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero := fun h => TamarinDyLean.ev_false (actionAt_iff s36) (by native_decide) (((semantics_iff Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s36 reachable linear restrictions_hold)
end Visa_PinPlasticAppleSamsung.Replay
