-- The replay of Tamarin's trace for lemma `bank_checking_MCC_allows_RelayToSameMCC` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.emv_relay_mobile_visa.Mobile_Visa

set_option tamarin.corpusLemmas true

namespace Mobile_Visa_EMV_with_MagicBytes.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ", .app "pair" [.pub "$amount.2", .app "pair" [.pub "Low", .app "pair" [.pub "?country", .app "pair" [.pub "?currency", .app "pair" [.pub "?date", .app "pair" [.pub "?typeP", .pub "?UN.2"]]]]]]]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ.2", .app "pair" [.pub "$amount.4", .app "pair" [.pub "?value.1", .app "pair" [.pub "?country.2", .app "pair" [.pub "?currency.2", .app "pair" [.pub "?date.2", .app "pair" [.pub "?typeP.2", .pub "?UN.4"]]]]]]]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ.1", .app "pair" [.pub "$amount.3", .app "pair" [.pub "?value", .app "pair" [.pub "?country.1", .app "pair" [.pub "?currency.1", .app "pair" [.pub "?date.1", .app "pair" [.pub "?typeP.1", .pub "?UN.3"]]]]]]]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"amount", .pub⟩, .pub "$amount")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 8), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 13), (⟨"privkCA", .fresh⟩, .fresh 8), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 22), (⟨"PAN", .fresh⟩, .fresh 19), (⟨"expDate", .fresh⟩, .fresh 20), (⟨"privkBank", .fresh⟩, .fresh 13), (⟨"privkCard", .fresh⟩, .fresh 21), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 13], .pub "$CA.1"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 13], .pub "$CA.1"]]], .fresh 8]]), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA.1")]
def i7 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15, 16, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 32)]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"privkCA", .fresh⟩, .fresh 36), (⟨"CA", .pub⟩, .pub "$CA")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"privkBank", .fresh⟩, .fresh 41), (⟨"privkCA", .fresh⟩, .fresh 36), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"CA", .pub⟩, .pub "$CA")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [38])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 50), (⟨"PAN", .fresh⟩, .fresh 47), (⟨"expDate", .fresh⟩, .fresh 48), (⟨"privkBank", .fresh⟩, .fresh 41), (⟨"privkCard", .fresh⟩, .fresh 49), (⟨"certBank", .msg⟩, .app "pair" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 41], .pub "$CA"]]], .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 41], .pub "$CA"]]], .fresh 36]]), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"CA", .pub⟩, .pub "$CA")]
def i11 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [43, 44, 45])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := []
def i12 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "?TTQ.1"), (⟨"UN", .msg⟩, .pub "?UN.3"), (⟨"country", .msg⟩, .pub "?country.1"), (⟨"currency", .msg⟩, .pub "?currency.1"), (⟨"date", .msg⟩, .pub "?date.1"), (⟨"typeP", .msg⟩, .pub "?typeP.1"), (⟨"value", .msg⟩, .pub "?value"), (⟨"amount", .pub⟩, .pub "$amount.3")]
def i13 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [5])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 66)]
def i14 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 50), (⟨"PAN", .fresh⟩, .fresh 47), (⟨"expDate", .fresh⟩, .fresh 48), (⟨"privkCard", .fresh⟩, .fresh 49), (⟨"ATC", .msg⟩, .fresh 66), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"TTQ", .msg⟩, .pub "?TTQ.1"), (⟨"UN", .msg⟩, .pub "?UN.3"), (⟨"country", .msg⟩, .pub "?country.1"), (⟨"currency", .msg⟩, .pub "?currency.1"), (⟨"date", .msg⟩, .pub "?date.1"), (⟨"perceivedAppMode", .msg⟩, .pub "transport"), (⟨"typeP", .msg⟩, .pub "?typeP.1"), (⟨"value", .msg⟩, .pub "?value"), (⟨"valueType", .msg⟩, .pub "?value"), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"amount", .pub⟩, .pub "$amount.3"), (⟨"furtherData", .pub⟩, .pub "$furtherData.3")]
def i15 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [64, 55, 53, 52, 54, 56, 68])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.fresh 47, .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "noAuth", .pub "?valueType"], .pub "?perceivedAppMode"]]], .app "pair" [.pub "?AC", .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "noAuth"]]]]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 22), (⟨"PAN", .fresh⟩, .fresh 19), (⟨"Bank", .pub⟩, .pub "$Bank")]
def i17 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [28, 27])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := []
def i18 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "?TTQ.2"), (⟨"UN", .msg⟩, .pub "?UN.4"), (⟨"country", .msg⟩, .pub "?country.2"), (⟨"currency", .msg⟩, .pub "?currency.2"), (⟨"date", .msg⟩, .pub "?date.2"), (⟨"typeP", .msg⟩, .pub "?typeP.2"), (⟨"value", .msg⟩, .pub "?value.1"), (⟨"amount", .pub⟩, .pub "$amount.4")]
def i19 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [3])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"ATC", .fresh⟩, .fresh 83)]
def i20 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 22), (⟨"PAN", .fresh⟩, .fresh 19), (⟨"expDate", .fresh⟩, .fresh 20), (⟨"privkCard", .fresh⟩, .fresh 21), (⟨"ATC", .msg⟩, .fresh 83), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"TTQ", .msg⟩, .pub "?TTQ.2"), (⟨"UN", .msg⟩, .pub "?UN.4"), (⟨"country", .msg⟩, .pub "?country.2"), (⟨"currency", .msg⟩, .pub "?currency.2"), (⟨"date", .msg⟩, .pub "?date.2"), (⟨"perceivedAppMode", .msg⟩, .pub "transport"), (⟨"typeP", .msg⟩, .pub "?typeP.2"), (⟨"value", .msg⟩, .pub "?value.1"), (⟨"valueType", .msg⟩, .pub "?value.1"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"amount", .pub⟩, .pub "$amount.4"), (⟨"furtherData", .pub⟩, .pub "$furtherData.4")]
def i21 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [81, 27, 25, 24, 26, 28, 85])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := []
def i22 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"val1", .msg⟩, .pub "a"), (⟨"val2", .msg⟩, .pub "b"), (⟨"Terminal", .pub⟩, .pub "$Terminal.4")]
def i23 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [61, 79, 92])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 96), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"value", .msg⟩, .pub "Low"), (⟨"Terminal", .pub⟩, .pub "$Terminal"), (⟨"amount", .pub⟩, .pub "$amount")]
def i24 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [7, 94])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"amount", .pub⟩, .pub "$amount.1")]
def i25 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.fresh 19, .pub "?expDate.3"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]], .app "pair" [.app "MAC" [.app "f" [.fresh 22, .pub "?ATC.2"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 96]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "?ATC.2", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]]]]]], .app "pair" [.pub "?CID.1", .app "pair" [.pub "?ATC.2", .pub "?cardValidation"]]]]]]] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 96), (⟨"channelID", .fresh⟩, .fresh 105), (⟨"AC", .msg⟩, .app "MAC" [.app "f" [.fresh 22, .pub "?ATC.2"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 96]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "?ATC.2", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]]]]]]), (⟨"ATC", .msg⟩, .pub "?ATC.2"), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "?cardValidation"), (⟨"CID", .msg⟩, .pub "?CID.1"), (⟨"CTQ", .msg⟩, .pub "?cardValidation"), (⟨"PAN", .msg⟩, .fresh 19), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"amount", .msg⟩, .pub "$amount"), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"expDate", .msg⟩, .pub "?expDate.3"), (⟨"furtherData", .msg⟩, .pub "?furtherData.2"), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"perceivedAppMode", .msg⟩, .pub "nontransport"), (⟨"pubkBank", .msg⟩, .app "pk" [.fresh 13]), (⟨"sign2", .msg⟩, .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank", .app "pair" [.app "pk" [.fresh 13], .pub "$CA.1"]]], .fresh 8]), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "Low"), (⟨"valueType", .msg⟩, .pub "Low"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"CA", .pub⟩, .pub "$CA.1"), (⟨"Terminal", .pub⟩, .pub "$Terminal.3")]
def i27 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [104, 99, 28, 16])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "$Bank"), (⟨"S", .msg⟩, .pub "$Terminal.3"), (⟨"channelID", .msg⟩, .app "pair" [.fresh 105, .app "pair" [.pub "Visa", .pub "1"]]), (⟨"msg", .msg⟩, .app "pair" [.fresh 19, .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 96]]]]]]], .app "pair" [.pub "?ATC.2", .app "pair" [.app "MAC" [.app "f" [.fresh 22, .pub "?ATC.2"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 96]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "?ATC.2", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]]]]]], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]], .pub "nontransport"]]]]]]])]
def i28 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [108])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := []
def i29 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := []
def i30 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := []
def i31 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"val1", .msg⟩, .pub "a"), (⟨"val2", .msg⟩, .pub "b"), (⟨"Terminal", .pub⟩, .pub "$Terminal.5")]
def i32 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [112, 116, 119])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 123), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"optBytes", .msg⟩, .pub "NoMagicBytes"), (⟨"value", .msg⟩, .pub "Low"), (⟨"Terminal", .pub⟩, .pub "$Terminal.1"), (⟨"amount", .pub⟩, .pub "$amount.1")]
def i33 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [102, 121])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "?TTQ"), (⟨"UN", .msg⟩, .pub "?UN.2"), (⟨"country", .msg⟩, .pub "?country"), (⟨"currency", .msg⟩, .pub "?currency"), (⟨"date", .msg⟩, .pub "?date"), (⟨"typeP", .msg⟩, .pub "?typeP"), (⟨"amount", .pub⟩, .pub "$amount.2")]
def i34 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [1])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "ARQC", .app "pair" [.pub "$amount.1", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 123]]]]]]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"UN", .msg⟩, .fresh 123), (⟨"country", .msg⟩, .app "country" [.pub "a"]), (⟨"currency", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"amount", .pub⟩, .pub "$amount.1")]
def i36 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [132])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 22), (⟨"PAN", .fresh⟩, .fresh 19), (⟨"expDate", .fresh⟩, .fresh 20), (⟨"privkCard", .fresh⟩, .fresh 21), (⟨"ATC", .msg⟩, .fresh 32), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"UN", .msg⟩, .fresh 123), (⟨"country", .msg⟩, .app "country" [.pub "a"]), (⟨"currency", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"perceivedAppMode", .msg⟩, .pub "nontransport"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "Low"), (⟨"valueType", .msg⟩, .pub "Zero_Low"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"amount", .pub⟩, .pub "$amount.1"), (⟨"furtherData", .pub⟩, .pub "$furtherData")]
def i37 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [134, 27, 25, 24, 26, 28, 34])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"UN", .fresh⟩, .fresh 123), (⟨"channelID", .fresh⟩, .fresh 139), (⟨"AC", .msg⟩, .pub "?AC"), (⟨"ATC", .msg⟩, .pub "?ATC.1"), (⟨"CDCVM_noCDCVM", .msg⟩, .pub "noAuth"), (⟨"CID", .msg⟩, .pub "?CID"), (⟨"CTQ", .msg⟩, .pub "noAuth"), (⟨"PAN", .msg⟩, .fresh 47), (⟨"TTQ", .msg⟩, .pub "ARQC"), (⟨"amount", .msg⟩, .pub "$amount.1"), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"expDate", .msg⟩, .pub "?expDate.1"), (⟨"furtherData", .msg⟩, .pub "?furtherData.1"), (⟨"mode", .msg⟩, .pub "nontransport"), (⟨"perceivedAppMode", .msg⟩, .pub "?perceivedAppMode"), (⟨"pubkBank", .msg⟩, .app "pk" [.fresh 41]), (⟨"sign2", .msg⟩, .app "sign" [.app "pair" [.pub "02", .app "pair" [.pub "$Bank.1", .app "pair" [.app "pk" [.fresh 41], .pub "$CA"]]], .fresh 36]), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "Low"), (⟨"valueType", .msg⟩, .pub "?valueType"), (⟨"Bank", .pub⟩, .pub "$Bank.1"), (⟨"CA", .pub⟩, .pub "$CA"), (⟨"Terminal", .pub⟩, .pub "$Terminal.2")]
def i38 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [74, 126, 56, 44])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"MK", .fresh⟩, .fresh 22), (⟨"PAN", .fresh⟩, .fresh 19), (⟨"AC", .msg⟩, .app "MAC" [.app "f" [.fresh 22, .pub "?ATC.2"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .fresh 96]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "?ATC.2", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]]]]]]), (⟨"AIP", .msg⟩, .app "pair" [.pub "EMV", .pub "?furtherData.2"]), (⟨"ATC", .msg⟩, .pub "?ATC.2"), (⟨"CID", .msg⟩, .pub "?CID.1"), (⟨"CVM", .msg⟩, .app "pair" [.pub "?cardValidation", .pub "Low"]), (⟨"MCC", .msg⟩, .pub "nontransport"), (⟨"UN", .msg⟩, .fresh 96), (⟨"amount", .msg⟩, .pub "$amount"), (⟨"cardValidation", .msg⟩, .pub "?cardValidation"), (⟨"cardValue", .msg⟩, .pub "Low"), (⟨"channelID", .msg⟩, .fresh 105), (⟨"cty", .msg⟩, .app "country" [.pub "a"]), (⟨"curr", .msg⟩, .app "currency" [.pub "b"]), (⟨"date", .msg⟩, .pub "YYMMDD"), (⟨"format", .msg⟩, .pub "nontransport"), (⟨"typeP", .msg⟩, .pub "Purchase"), (⟨"value", .msg⟩, .pub "Low"), (⟨"Bank", .pub⟩, .pub "$Bank"), (⟨"Terminal", .pub⟩, .pub "$Terminal.3")]
def i39 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [110, 27, 28])⟩
def s39 : ExecTrace := runStep transition s38 i39

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ", .app "pair" [.pub "$amount.2", .app "pair" [.pub "Low", .app "pair" [.pub "?country", .app "pair" [.pub "?currency", .app "pair" [.pub "?date", .app "pair" [.pub "?typeP", .pub "?UN.2"]]]]]]]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ.2", .app "pair" [.pub "$amount.4", .app "pair" [.pub "?value.1", .app "pair" [.pub "?country.2", .app "pair" [.pub "?currency.2", .app "pair" [.pub "?date.2", .app "pair" [.pub "?typeP.2", .pub "?UN.4"]]]]]]]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "MagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "?TTQ.1", .app "pair" [.pub "$amount.3", .app "pair" [.pub "?value", .app "pair" [.pub "?country.1", .app "pair" [.pub "?currency.1", .app "pair" [.pub "?date.1", .app "pair" [.pub "?typeP.1", .pub "?UN.3"]]]]]]]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_Amount_Low.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_CA.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Bank.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Card_Visa.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_CA.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Bank.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Card_Visa.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_Transport.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.1"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.app "snd" [.sent 72]]]], .pub "?expDate.1"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID", .app "pair" [.app "pair" [.pub "noAuth", .pub "?valueType"], .pub "?perceivedAppMode"]]], .app "pair" [.pub "?AC", .app "pair" [.pub "?CID", .app "pair" [.pub "?ATC.1", .pub "noAuth"]]]]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Compromise_Bank_Card_ShK.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_Transport.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_ATC.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ModeSelector.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Terminal.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Sends_GPO_AnyValue_AnyMode_Visa.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Generate_Amount_Low.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "AFL", .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.app "snd" [.sent 89]]]], .pub "?expDate.3"], .app "pair" [.app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]], .app "pair" [.app "MAC" [.app "f" [.sent 76, .pub "?ATC.2"], .app "pair" [.app "pair" [.pub "ARQC", .app "pair" [.pub "$amount", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 100]]]]]]]]]]]]]]]], .app "pair" [.app "pair" [.pub "EMV", .pub "?furtherData.2"], .app "pair" [.pub "?ATC.2", .app "pair" [.pub "IADmobile", .app "pair" [.pub "?CID.1", .app "pair" [.app "pair" [.pub "?cardValidation", .pub "Low"], .pub "nontransport"]]]]]]], .app "pair" [.pub "?CID.1", .app "pair" [.pub "?ATC.2", .pub "?cardValidation"]]]]]]]) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.NonTransportTerminal_Receives_Records_EMV_Visa.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Bank_Network.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ValueSelector.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.ModeSelector.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Create_Terminal.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Terminal_Sends_GPO_AnyValue_AnyMode_Visa.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_Low_NonTransport.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.app "pair" [.pub "NoMagicBytes", .app "pair" [.pub "GET_PROCESSING_OPTIONS", .app "pair" [.pub "ARQC", .app "pair" [.pub "$amount.1", .app "pair" [.pub "Low", .app "pair" [.app "country" [.pub "a"], .app "pair" [.app "currency" [.pub "b"], .app "pair" [.pub "YYMMDD", .app "pair" [.pub "Purchase", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 127]]]]]]]]]]]]]]]]]]) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.computeCVR_Low_NonTransport.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Card_Responds_To_GPO_EMV_Visa_Apple.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.NonTransportTerminal_Receives_Records_EMV_Visa.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig Mobile_Visa_EMV_with_MagicBytes.Bank_ChecksMCC_noCheckCVR.deep bs39 (by native_decide) (by native_decide))

theorem reachable : s39.Reachable transition := r39

theorem linear : Linear TamarinDyLean.DFact s39 := linear_of_nodup s39 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s39).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s39 Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s39))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s39 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC := (semantics_iff Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s39, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s39) (by native_decide)⟩
end Mobile_Visa_EMV_with_MagicBytes.Replay
