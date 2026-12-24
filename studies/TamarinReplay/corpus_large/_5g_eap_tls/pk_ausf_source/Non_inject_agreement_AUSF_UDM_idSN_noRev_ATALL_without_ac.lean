-- The replay of Tamarin's trace for lemma `Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large._5g_eap_tls.pk_ausf_source`. Regenerate instead of editing.
import TamarinCorpus.corpus_large._5g_eap_tls.pk_ausf_source

set_option tamarin.corpusLemmas true

namespace «5G_EAP_TLS».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "?conc_supi", .pub "$idUDM"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .pub⟩, .pub "$idSN.2")]
def i2 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .pub⟩, .pub "$idSN.1")]
def i3 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .pub⟩, .pub "$idSN")]
def i4 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i5 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 15), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UE", .fresh⟩, .fresh 21), (⟨"supi", .fresh⟩, .fresh 20), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sign_CA", .msg⟩, .app "sign" [.app "pair" [.pub "$idCA", .app "pk" [.fresh 15]], .fresh 15]), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUE", .pub⟩, .pub "$idUE")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUE"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idUE", .app "pk" [.fresh 21]]])]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [24])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUE"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idUE", .app "pk" [.fresh 21]]])]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [27])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 15), (⟨"pk_A", .msg⟩, .app "pk" [.fresh 21]), (⟨"A", .pub⟩, .pub "$idUE"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [29, 17])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idUE"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .pub "$idCA"]], .fresh 15]]]]])]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [31])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idUE"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .pub "$idCA"]], .fresh 15]]]]])]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [33])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"sk_UE", .fresh⟩, .fresh 21), (⟨"supi", .fresh⟩, .fresh 20), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sign_UE", .msg⟩, .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .pub "$idCA"]], .fresh 15]), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUDM", .pub⟩, .pub "$idUDM"), (⟨"idUE", .pub⟩, .pub "$idUE")]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [23, 13, 35])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"Rue", .fresh⟩, .fresh 39), (⟨"UE_tid", .fresh⟩, .fresh 40), (⟨"cert_UE", .msg⟩, .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 21], .pub "$idCA"]], .fresh 15]]]]), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"idUE", .msg⟩, .pub "$idUE"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"pk_UDM", .msg⟩, .app "pk" [.fresh 11]), (⟨"sk_UE", .msg⟩, .fresh 21), (⟨"supi", .msg⟩, .fresh 20)]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [38])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]], .pub "$idUDM"] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 46), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sign_CA", .msg⟩, .app "sign" [.app "pair" [.pub "$idCA", .app "pk" [.fresh 15]], .fresh 15]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i16 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [18])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idAUSF", .app "pk" [.fresh 46]]])]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [49])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idAUSF", .app "pk" [.fresh 46]]])]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [52])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 15), (⟨"pk_A", .msg⟩, .app "pk" [.fresh 46]), (⟨"A", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i19 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [54, 17])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]])]
def i20 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [56])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]])]
def i21 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [58])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 46), (⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sign_AUSF", .msg⟩, .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i22 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [48, 13, 60])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 46), (⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idSN", .pub⟩, .pub "$idSN"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i23 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [62, 9, 13])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 46), (⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.2"]]), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idSN", .pub⟩, .pub "$idSN.2"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i24 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [62, 3, 13])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 46), (⟨"sk_UDM", .fresh⟩, .fresh 11), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idSN", .pub⟩, .pub "$idSN.1"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i25 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [62, 6, 13])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"SEAF_tid", .fresh⟩, .fresh 75), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM")]
def i26 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [65, 1])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.pub "?conc_supi", .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]])]
def i27 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [78])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.pub "?conc_supi", .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]])]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [80])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"AUSF_tid", .fresh⟩, .fresh 83), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sk_AUSF", .msg⟩, .fresh 46)]
def i29 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [64, 82])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"SEAF_tid", .fresh⟩, .fresh 87), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]]), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN.1"), (⟨"idUDM", .msg⟩, .pub "$idUDM")]
def i30 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [73, 45])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN.1"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]], .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]]])]
def i31 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [90])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN.1"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]], .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]]])]
def i32 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [92])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"AUSF_tid", .fresh⟩, .fresh 95), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]]), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN.1"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sk_AUSF", .msg⟩, .fresh 46)]
def i33 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [72, 94])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idUDM"), (⟨"ReceiveType", .msg⟩, .pub "UDM"), (⟨"SendType", .msg⟩, .pub "AUSF"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agr", .app "pair" [.app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]], .app "pair" [.pub "$idUDM", .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]]]])]
def i34 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [98])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idUDM"), (⟨"ReceiveType", .msg⟩, .pub "UDM"), (⟨"SendType", .msg⟩, .pub "AUSF"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agr", .app "pair" [.app "aenc" [.app "pair" [.fresh 20, .fresh 39], .app "pk" [.fresh 11]], .app "pair" [.pub "$idUDM", .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]]]])]
def i35 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [100])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"UDM_tid", .fresh⟩, .fresh 103), (⟨"Rue", .msg⟩, .fresh 39), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN.1"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"idUE", .msg⟩, .pub "$idUE"), (⟨"pk_UE", .msg⟩, .app "pk" [.fresh 21]), (⟨"sk_UDM", .msg⟩, .fresh 11), (⟨"supi", .msg⟩, .fresh 20)]
def i36 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [13, 70, 37, 102])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUDM"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "UDM"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agresp", .app "pair" [.pub "$idUE", .app "pair" [.fresh 20, .pub "Use_EAP_TLS"]]])]
def i37 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [106])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUDM"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "UDM"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agresp", .app "pair" [.pub "$idUE", .app "pair" [.fresh 20, .pub "Use_EAP_TLS"]]])]
def i38 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [108])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"AUSF_tid", .msg⟩, .fresh 83), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 46], .pub "$idCA"]], .fresh 15]]]]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"idUE", .msg⟩, .pub "$idUE"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 15]), (⟨"sk_AUSF", .msg⟩, .fresh 46), (⟨"supi", .msg⟩, .fresh 20)]
def i39 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [85, 110])⟩
def s39 : ExecTrace := runStep transition s38 i39

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "?conc_supi", .pub "$idUDM"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_servNet.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_servNet.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_servNet.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_UDM.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA_register.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».UE_register.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_UE.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ue_send_regReq.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.app "fst" [.sent 43], .pub "$idUDM"]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».AUSF_register.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_AUSF.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».Associate_SAU.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».Associate_SAU.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».Associate_SAU.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».seaf_receive_regReq_send_air.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ausf_receive_air_send_agr.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».seaf_receive_regReq_send_air.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ausf_receive_air_send_agr.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».UDM_receive_air_send_agresp.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ausf_receive_agresp_send_authReq.deep bs39 (by native_decide) (by native_decide))

theorem reachable : s39.Reachable transition := r39

theorem linear : Linear TamarinDyLean.DFact s39 := linear_of_nodup s39 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s39).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s39 «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s39))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s39 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac := fun h => TamarinDyLean.ev_false (actionAt_iff s39) (by native_decide) (((semantics_iff «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s39 reachable linear restrictions_hold)
end «5G_EAP_TLS».Replay
