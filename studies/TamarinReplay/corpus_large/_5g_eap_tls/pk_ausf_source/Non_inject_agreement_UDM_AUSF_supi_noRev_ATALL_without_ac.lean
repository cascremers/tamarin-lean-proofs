-- The replay of Tamarin's trace for lemma `Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large._5g_eap_tls.pk_ausf_source`. Regenerate instead of editing.
import TamarinCorpus.corpus_large._5g_eap_tls.pk_ausf_source

set_option tamarin.corpusLemmas true

namespace «5G_EAP_TLS».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .pub⟩, .pub "$idSN.1")]
def i1 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .pub⟩, .pub "$idSN")]
def i2 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UDM", .fresh⟩, .fresh 6), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i3 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 10), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UE", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 15), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"sign_CA", .msg⟩, .app "sign" [.app "pair" [.pub "$idCA", .app "pk" [.fresh 10]], .fresh 10]), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUE", .pub⟩, .pub "$idUE")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUE"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idUE", .app "pk" [.fresh 16]]])]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [19])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idUE"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idUE", .app "pk" [.fresh 16]]])]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [22])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 10), (⟨"pk_A", .msg⟩, .app "pk" [.fresh 16]), (⟨"A", .pub⟩, .pub "$idUE"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [24, 12])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idUE"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .pub "$idCA"]], .fresh 10]]]]])]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [26])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idUE"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .pub "$idCA"]], .fresh 10]]]]])]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [28])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"sk_UDM", .fresh⟩, .fresh 6), (⟨"sk_UE", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 15), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"sign_UE", .msg⟩, .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .pub "$idCA"]], .fresh 10]), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUDM", .pub⟩, .pub "$idUDM"), (⟨"idUE", .pub⟩, .pub "$idUE")]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [18, 8, 30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"Rue", .fresh⟩, .fresh 34), (⟨"UE_tid", .fresh⟩, .fresh 35), (⟨"cert_UE", .msg⟩, .app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idUE", .app "pair" [.app "pk" [.fresh 16], .pub "$idCA"]], .fresh 10]]]]), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"idUE", .msg⟩, .pub "$idUE"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"pk_UDM", .msg⟩, .app "pk" [.fresh 6]), (⟨"sk_UE", .msg⟩, .fresh 16), (⟨"supi", .msg⟩, .fresh 15)]
def i12 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [33])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]], .pub "$idUDM"] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 41), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"sign_CA", .msg⟩, .app "sign" [.app "pair" [.pub "$idCA", .app "pk" [.fresh 10]], .fresh 10]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i14 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [13])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idAUSF", .app "pk" [.fresh 41]]])]
def i15 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [44])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idCA"), (⟨"ReceiveType", .msg⟩, .pub "CA"), (⟨"SendType", .msg⟩, .pub "Agent"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certReq", .app "pair" [.pub "$idAUSF", .app "pk" [.fresh 41]]])]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [47])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"sk_CA", .fresh⟩, .fresh 10), (⟨"pk_A", .msg⟩, .app "pk" [.fresh 41]), (⟨"A", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA")]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [49, 12])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]]]]])]
def i18 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [51])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idCA"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "Agent"), (⟨"SendType", .msg⟩, .pub "CA"), (⟨"channelname", .msg⟩, .pub "Cert_Channel"), (⟨"m", .msg⟩, .app "pair" [.pub "certResp", .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]]]]])]
def i19 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [53])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 41), (⟨"sk_UDM", .fresh⟩, .fresh 6), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"sign_AUSF", .msg⟩, .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idCA", .pub⟩, .pub "$idCA"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [43, 8, 55])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 41), (⟨"sk_UDM", .fresh⟩, .fresh 6), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN.1"]]), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]]]]), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idSN", .pub⟩, .pub "$idSN.1"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [57, 1, 8])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"sk_AUSF", .fresh⟩, .fresh 41), (⟨"sk_UDM", .fresh⟩, .fresh 6), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]]]]), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"idAUSF", .pub⟩, .pub "$idAUSF"), (⟨"idSN", .pub⟩, .pub "$idSN"), (⟨"idUDM", .pub⟩, .pub "$idUDM")]
def i22 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [57, 4, 8])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"SEAF_tid", .fresh⟩, .fresh 66), (⟨"SNName", .msg⟩, .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]]), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM")]
def i23 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [64, 40])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]], .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]])]
def i24 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [69])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idSN"), (⟨"B", .msg⟩, .pub "$idAUSF"), (⟨"ReceiveType", .msg⟩, .pub "AUSF"), (⟨"SendType", .msg⟩, .pub "SEAF"), (⟨"channelname", .msg⟩, .pub "SEAF_AUSF"), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]], .pub "$idUDM"], .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]])]
def i25 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [71])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"AUSF_tid", .fresh⟩, .fresh 74), (⟨"cert_AUSF", .msg⟩, .app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .app "pair" [.pub "$idCA", .app "sign" [.app "pair" [.pub "$idAUSF", .app "pair" [.app "pk" [.fresh 41], .pub "$idCA"]], .fresh 10]]]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]]), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"pk_CA", .msg⟩, .app "pk" [.fresh 10]), (⟨"sk_AUSF", .msg⟩, .fresh 41)]
def i26 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [63, 73])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idUDM"), (⟨"ReceiveType", .msg⟩, .pub "UDM"), (⟨"SendType", .msg⟩, .pub "AUSF"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agr", .app "pair" [.app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]], .app "pair" [.pub "$idUDM", .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]]])]
def i27 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [77])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$idAUSF"), (⟨"B", .msg⟩, .pub "$idUDM"), (⟨"ReceiveType", .msg⟩, .pub "UDM"), (⟨"SendType", .msg⟩, .pub "AUSF"), (⟨"channelname", .msg⟩, .pub "AUSF_UDM"), (⟨"m", .msg⟩, .app "pair" [.pub "agr", .app "pair" [.app "aenc" [.app "pair" [.fresh 15, .fresh 34], .app "pk" [.fresh 6]], .app "pair" [.pub "$idUDM", .app "pair" [.pub "5G", .app "pair" [.pub "PLMNID", .pub "$idSN"]]]]])]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [79])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"UDM_tid", .fresh⟩, .fresh 82), (⟨"Rue", .msg⟩, .fresh 34), (⟨"idAUSF", .msg⟩, .pub "$idAUSF"), (⟨"idSN", .msg⟩, .pub "$idSN"), (⟨"idUDM", .msg⟩, .pub "$idUDM"), (⟨"idUE", .msg⟩, .pub "$idUE"), (⟨"pk_UE", .msg⟩, .app "pk" [.fresh 16]), (⟨"sk_UDM", .msg⟩, .fresh 6), (⟨"supi", .msg⟩, .fresh 15)]
def i29 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [8, 61, 32, 81])⟩
def s29 : ExecTrace := runStep transition s28 i29

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_servNet.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_servNet.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_UDM.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA_register.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».UE_register.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_UE.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ue_send_regReq.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.app "fst" [.sent 38], .pub "$idUDM"]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».AUSF_register.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».CA.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».init_AUSF.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».Associate_SAU.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».Associate_SAU.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».seaf_receive_regReq_send_air.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».ausf_receive_air_send_agr.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».send_secure.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».receive_secure.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig «5G_EAP_TLS».UDM_receive_air_send_agresp.deep bs29 (by native_decide) (by native_decide))

theorem reachable : s29.Reachable transition := r29

theorem linear : Linear TamarinDyLean.DFact s29 := linear_of_nodup s29 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s29).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s29 «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s29))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s29 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac := fun h => TamarinDyLean.ev_false (actionAt_iff s29) (by native_decide) (((semantics_iff «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s29 reachable linear restrictions_hold)
end «5G_EAP_TLS».Replay
