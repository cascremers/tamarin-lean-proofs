import TamarinDyLean.ProtocolProofs.GroundSingle
import External._5g_eap_tls.pk_ausf_source.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac
open Tamarin.Semantics GroundExecution
open «5G_EAP_TLS»

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := «5G_EAP_TLS».deep

private def m0 : Value sourceTheory.sig := .pub "?conc_supi"
private def m1 : Value sourceTheory.sig := .pub "$idUDM"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .fresh 15
private def m4 : Value sourceTheory.sig := .app "pk" [m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "$idCA"
private def m6 : Value sourceTheory.sig := .app "pair" [m5, m4] (by decide)
private def m7 : Value sourceTheory.sig := .app "sign" [m6, m3] (by decide)
private def m8 : Value sourceTheory.sig := .pub "$idUE"
private def m9 : Value sourceTheory.sig := .pub "CA"
private def m10 : Value sourceTheory.sig := .pub "Agent"
private def m11 : Value sourceTheory.sig := .pub "Cert_Channel"
private def m12 : Value sourceTheory.sig := .pub "certReq"
private def m13 : Value sourceTheory.sig := .fresh 21
private def m14 : Value sourceTheory.sig := .app "pk" [m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m8, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m12, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "certResp"
private def m18 : Value sourceTheory.sig := .app "pair" [m14, m5] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m8, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "sign" [m19, m3] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m5, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m14, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m8, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m17, m23] (by decide)
private def m25 : Value sourceTheory.sig := .fresh 11
private def m26 : Value sourceTheory.sig := .app "pk" [m25] (by decide)
private def m27 : Value sourceTheory.sig := .fresh 20
private def m28 : Value sourceTheory.sig := .fresh 39
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "aenc" [m29, m26] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m30, m1] (by decide)
private def m32 : Value sourceTheory.sig := .pub "$idAUSF"
private def m33 : Value sourceTheory.sig := .fresh 46
private def m34 : Value sourceTheory.sig := .app "pk" [m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m32, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m12, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m34, m5] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m32, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "sign" [m38, m3] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m5, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m34, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m32, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m17, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "5G"
private def m45 : Value sourceTheory.sig := .pub "PLMNID"
private def m46 : Value sourceTheory.sig := .pub "$idSN"
private def m47 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m44, m47] (by decide)
private def m49 : Value sourceTheory.sig := .pub "$idSN.2"
private def m50 : Value sourceTheory.sig := .app "pair" [m45, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m44, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "$idSN.1"
private def m53 : Value sourceTheory.sig := .app "pair" [m45, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m44, m53] (by decide)
private def m55 : Value sourceTheory.sig := .pub "AUSF"
private def m56 : Value sourceTheory.sig := .pub "SEAF"
private def m57 : Value sourceTheory.sig := .pub "SEAF_AUSF"
private def m58 : Value sourceTheory.sig := .pub "air"
private def m59 : Value sourceTheory.sig := .app "pair" [m2, m48] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m58, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m31, m54] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m58, m61] (by decide)
private def m63 : Value sourceTheory.sig := .pub "UDM"
private def m64 : Value sourceTheory.sig := .pub "AUSF_UDM"
private def m65 : Value sourceTheory.sig := .pub "agr"
private def m66 : Value sourceTheory.sig := .app "pair" [m1, m54] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m30, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m65, m67] (by decide)
private def m69 : Value sourceTheory.sig := .pub "agresp"
private def m70 : Value sourceTheory.sig := .pub "Use_EAP_TLS"
private def m71 : Value sourceTheory.sig := .app "pair" [m27, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m8, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m69, m72] (by decide)
private def m74 : Value sourceTheory.sig := .fresh 83
private def m75 : Value sourceTheory.sig := .pub "idSN"
private def m76 : Value sourceTheory.sig := .app "pair" [m75, m46] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m56, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m55, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m75, m52] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m56, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m55, m80] (by decide)
private def m82 : Value sourceTheory.sig := .pub "UE"
private def m83 : Value sourceTheory.sig := .pub "supi"
private def m84 : Value sourceTheory.sig := .app "pair" [m83, m27] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m82, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m63, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m82, m79] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m63, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m55, m79] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m63, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m55, m84] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m63, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m63, m80] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m56, m84] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m63, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m63, m84] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m55, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m63, m76] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m55, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "verify" [m7, m6, m4] (by decide)
private def m101 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m102 : Value sourceTheory.sig := .app "verify" [m20, m19, m4] (by decide)
private def m103 : Value sourceTheory.sig := .app "verify" [m39, m38, m4] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m63, m77] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m55, m76] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m63, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m63, m79] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m55, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m82, m96] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m82, m107] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m56, m96] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m82, m91] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m82, m105] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?conc_supi",
    publicName sourceTheory "$idUDM",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    -- init_servNet
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        publicNames := [("idSN", "$idSN.2")] },
    -- init_servNet
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        publicNames := [("idSN", "$idSN.1")] },
    -- init_servNet
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        publicNames := [("idSN", "$idSN")] },
    fresh sourceTheory 11,
    -- init_UDM
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("sk_UDM", 11)],
        publicNames := [("idUDM", "$idUDM")] },
    fresh sourceTheory 15,
    -- CA_register
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("sk_CA", 15)],
        publicNames := [("idCA", "$idCA")] },
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    -- UE_register
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("sk_UE", 21), ("supi", 20)],
        messages := [("pk_CA", m4), ("sign_CA", m7)],
        publicNames := [("idCA", "$idCA"), ("idUE", "$idUE")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m8), ("B", m5), ("ReceiveType", m9), ("SendType", m10), ("channelname", m11), ("m", m16)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m8), ("B", m5), ("ReceiveType", m9), ("SendType", m10), ("channelname", m11), ("m", m16)] },
    -- CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("sk_CA", 15)],
        messages := [("pk_A", m14)],
        publicNames := [("A", "$idUE"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m5), ("B", m8), ("ReceiveType", m10), ("SendType", m9), ("channelname", m11), ("m", m24)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m5), ("B", m8), ("ReceiveType", m10), ("SendType", m9), ("channelname", m11), ("m", m24)] },
    -- init_UE
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("sk_UDM", 11), ("sk_UE", 21), ("supi", 20)],
        messages := [("pk_CA", m4), ("sign_UE", m20)],
        publicNames := [("idCA", "$idCA"), ("idUDM", "$idUDM"), ("idUE", "$idUE")] },
    fresh sourceTheory 39,
    fresh sourceTheory 40,
    -- ue_send_regReq
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("Rue", 39), ("UE_tid", 40)],
        messages := [("cert_UE", m23), ("idUDM", m1), ("idUE", m8), ("pk_CA", m4), ("pk_UDM", m26), ("sk_UE", m13), ("supi", m27)] },
    observe sourceTheory m31,
    construct sourceTheory "fst" [m31] (by decide +kernel),
    send sourceTheory m31,
    fresh sourceTheory 46,
    -- AUSF_register
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("sk_AUSF", 46)],
        messages := [("pk_CA", m4), ("sign_CA", m7)],
        publicNames := [("idAUSF", "$idAUSF"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m32), ("B", m5), ("ReceiveType", m9), ("SendType", m10), ("channelname", m11), ("m", m36)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m32), ("B", m5), ("ReceiveType", m9), ("SendType", m10), ("channelname", m11), ("m", m36)] },
    -- CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("sk_CA", 15)],
        messages := [("pk_A", m34)],
        publicNames := [("A", "$idAUSF"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m5), ("B", m32), ("ReceiveType", m10), ("SendType", m9), ("channelname", m11), ("m", m43)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m5), ("B", m32), ("ReceiveType", m10), ("SendType", m9), ("channelname", m11), ("m", m43)] },
    -- init_AUSF
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("sk_AUSF", 46), ("sk_UDM", 11)],
        messages := [("pk_CA", m4), ("sign_AUSF", m39)],
        publicNames := [("idAUSF", "$idAUSF"), ("idCA", "$idCA"), ("idUDM", "$idUDM")] },
    -- Associate_SAU
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("sk_AUSF", 46), ("sk_UDM", 11)],
        messages := [("SNName", m48), ("cert_AUSF", m42), ("pk_CA", m4)],
        publicNames := [("idAUSF", "$idAUSF"), ("idSN", "$idSN"), ("idUDM", "$idUDM")] },
    -- Associate_SAU
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("sk_AUSF", 46), ("sk_UDM", 11)],
        messages := [("SNName", m51), ("cert_AUSF", m42), ("pk_CA", m4)],
        publicNames := [("idAUSF", "$idAUSF"), ("idSN", "$idSN.2"), ("idUDM", "$idUDM")] },
    -- Associate_SAU
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("sk_AUSF", 46), ("sk_UDM", 11)],
        messages := [("SNName", m54), ("cert_AUSF", m42), ("pk_CA", m4)],
        publicNames := [("idAUSF", "$idAUSF"), ("idSN", "$idSN.1"), ("idUDM", "$idUDM")] },
    fresh sourceTheory 75,
    -- seaf_receive_regReq_send_air
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("SEAF_tid", 75)],
        messages := [("SNName", m48), ("conc_supi", m0), ("idAUSF", m32), ("idSN", m46), ("idUDM", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m46), ("B", m32), ("ReceiveType", m55), ("SendType", m56), ("channelname", m57), ("m", m60)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m46), ("B", m32), ("ReceiveType", m55), ("SendType", m56), ("channelname", m57), ("m", m60)] },
    fresh sourceTheory 83,
    -- ausf_receive_air_send_agr
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("AUSF_tid", 83)],
        messages := [("cert_AUSF", m42), ("conc_supi", m0), ("idAUSF", m32), ("idSN", m46), ("idUDM", m1), ("pk_CA", m4), ("sk_AUSF", m33)] },
    fresh sourceTheory 87,
    -- seaf_receive_regReq_send_air
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("SEAF_tid", 87)],
        messages := [("SNName", m54), ("conc_supi", m30), ("idAUSF", m32), ("idSN", m52), ("idUDM", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m52), ("B", m32), ("ReceiveType", m55), ("SendType", m56), ("channelname", m57), ("m", m62)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m52), ("B", m32), ("ReceiveType", m55), ("SendType", m56), ("channelname", m57), ("m", m62)] },
    fresh sourceTheory 95,
    -- ausf_receive_air_send_agr
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("AUSF_tid", 95)],
        messages := [("cert_AUSF", m42), ("conc_supi", m30), ("idAUSF", m32), ("idSN", m52), ("idUDM", m1), ("pk_CA", m4), ("sk_AUSF", m33)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m32), ("B", m1), ("ReceiveType", m63), ("SendType", m55), ("channelname", m64), ("m", m68)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m32), ("B", m1), ("ReceiveType", m63), ("SendType", m55), ("channelname", m64), ("m", m68)] },
    fresh sourceTheory 103,
    -- UDM_receive_air_send_agresp
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("UDM_tid", 103)],
        messages := [("Rue", m28), ("idAUSF", m32), ("idSN", m52), ("idUDM", m1), ("idUE", m8), ("pk_UE", m14), ("sk_UDM", m25), ("supi", m27)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m32), ("ReceiveType", m55), ("SendType", m63), ("channelname", m64), ("m", m73)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m32), ("ReceiveType", m55), ("SendType", m63), ("channelname", m64), ("m", m73)] },
    -- ausf_receive_agresp_send_authReq
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        messages := [("AUSF_tid", m74), ("cert_AUSF", m42), ("conc_supi", m0), ("idAUSF", m32), ("idSN", m46), ("idUDM", m1), ("idUE", m8), ("pk_CA", m4), ("sk_AUSF", m33), ("supi", m27)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AUSF_ID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AUSF_ID" xs q) :
    (q = 34 ∧ xs = [cls m32.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m32.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Associate_SEAF_AUSF {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Associate_SEAF_AUSF" xs q) :
    (q = 35 ∧ xs = [cls m46.term, cls m32.term]) ∨
    (q = 36 ∧ xs = [cls m49.term, cls m32.term]) ∨
    (q = 37 ∧ xs = [cls m52.term, cls m32.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m46.term, m32.term]), (36, [m49.term, m32.term]), (37, [m52.term, m32.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 43 ∧ xs = [cls m32.term, cls m46.term, cls m78.term]) ∨
    (q = 49 ∧ xs = [cls m32.term, cls m52.term, cls m81.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m27.term, cls m86.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m27.term, cls m88.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m32.term, cls m90.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m32.term, cls m92.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m52.term, cls m93.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m52.term, cls m95.term]) ∨
    (q = 56 ∧ xs = [cls m32.term, cls m1.term, cls m97.term]) ∨
    (q = 56 ∧ xs = [cls m32.term, cls m1.term, cls m99.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m32.term, m46.term, m78.term]), (49, [m32.term, m52.term, m81.term]), (53, [m1.term, m27.term, m86.term]), (53, [m1.term, m27.term, m88.term]), (53, [m1.term, m32.term, m90.term]), (53, [m1.term, m32.term, m92.term]), (53, [m1.term, m52.term, m93.term]), (53, [m1.term, m52.term, m95.term]), (56, [m32.term, m1.term, m97.term]), (56, [m32.term, m1.term, m99.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 14 ∧ xs = [cls m100.term, cls m101.term]) ∨
    (q = 20 ∧ xs = [cls m102.term, cls m101.term]) ∨
    (q = 28 ∧ xs = [cls m100.term, cls m101.term]) ∨
    (q = 34 ∧ xs = [cls m103.term, cls m101.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m100.term, m101.term]), (20, [m102.term, m101.term]), (28, [m100.term, m101.term]), (34, [m103.term, m101.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 17 ∧ xs = [cls m5.term, cls m8.term]) ∨
    (q = 31 ∧ xs = [cls m5.term, cls m32.term]) ∨
    (q = 34 ∧ xs = [cls m32.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m5.term, m8.term]), (31, [m5.term, m32.term]), (34, [m32.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 11 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Running {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running" xs q) :
    (q = 23 ∧ xs = [cls m27.term, cls m1.term, cls m86.term]) ∨
    (q = 39 ∧ xs = [cls m46.term, cls m1.term, cls m104.term]) ∨
    (q = 39 ∧ xs = [cls m46.term, cls m32.term, cls m78.term]) ∨
    (q = 43 ∧ xs = [cls m32.term, cls m1.term, cls m106.term]) ∨
    (q = 45 ∧ xs = [cls m52.term, cls m1.term, cls m93.term]) ∨
    (q = 45 ∧ xs = [cls m52.term, cls m32.term, cls m81.term]) ∨
    (q = 49 ∧ xs = [cls m32.term, cls m1.term, cls m90.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m32.term, cls m108.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m32.term, cls m97.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m27.term, cls m109.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m27.term, cls m110.term]) ∨
    (q = 53 ∧ xs = [cls m1.term, cls m52.term, cls m111.term]) ∨
    (q = 56 ∧ xs = [cls m32.term, cls m27.term, cls m112.term]) ∨
    (q = 56 ∧ xs = [cls m32.term, cls m27.term, cls m113.term]) ∨
    (q = 56 ∧ xs = [cls m32.term, cls m1.term, cls m92.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(23, [m27.term, m1.term, m86.term]), (39, [m46.term, m1.term, m104.term]), (39, [m46.term, m32.term, m78.term]), (43, [m32.term, m1.term, m106.term]), (45, [m52.term, m1.term, m93.term]), (45, [m52.term, m32.term, m81.term]), (49, [m32.term, m1.term, m90.term]), (53, [m1.term, m32.term, m108.term]), (53, [m1.term, m32.term, m97.term]), (53, [m1.term, m27.term, m109.term]), (53, [m1.term, m27.term, m110.term]), (53, [m1.term, m52.term, m111.term]), (56, [m32.term, m27.term, m112.term]), (56, [m32.term, m27.term, m113.term]), (56, [m32.term, m1.term, m92.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))

private theorem possibilities_ServNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ServNet" xs q) :
    (q = 5 ∧ xs = [cls m49.term]) ∨
    (q = 6 ∧ xs = [cls m52.term]) ∨
    (q = 7 ∧ xs = [cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m49.term]), (6, [m52.term]), (7, [m46.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 20 ∧ xs = [cls m27.term, cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m27.term, m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UDM_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UDM_HomeNet" xs q) :
    (q = 34 ∧ xs = [cls m32.term, cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m32.term, m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UDM_ID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UDM_ID" xs q) :
    (q = 9 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(9, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UE_Init {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UE_Init" xs q) :
    (q = 14 ∧ xs = [cls m8.term, cls m27.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m8.term, m27.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Unique {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Unique" xs q) :
    (q = 20 ∧ xs = [cls m8.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m8.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_AUSF_ID {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "AUSF_ID" [a0] q) :
    (q = 34 ∧ a0 = cls m32.term) := by
  rcases possibilities_AUSF_ID h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Associate_SEAF_AUSF {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Associate_SEAF_AUSF" [a0, a1] q) :
    (q = 35 ∧ a0 = cls m46.term ∧ a1 = cls m32.term) ∨
    (q = 36 ∧ a0 = cls m49.term ∧ a1 = cls m32.term) ∨
    (q = 37 ∧ a0 = cls m52.term ∧ a1 = cls m32.term) := by
  rcases possibilities_Associate_SEAF_AUSF h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (⟨hq, e0, e1⟩))

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 14 ∧ a0 = cls m100.term ∧ a1 = cls m101.term) ∨
    (q = 20 ∧ a0 = cls m102.term ∧ a1 = cls m101.term) ∨
    (q = 28 ∧ a0 = cls m100.term ∧ a1 = cls m101.term) ∨
    (q = 34 ∧ a0 = cls m103.term ∧ a1 = cls m101.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))

private theorem rowsA_Neq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Neq" [a0, a1] q) :
    (q = 17 ∧ a0 = cls m5.term ∧ a1 = cls m8.term) ∨
    (q = 31 ∧ a0 = cls m5.term ∧ a1 = cls m32.term) ∨
    (q = 34 ∧ a0 = cls m32.term ∧ a1 = cls m5.term) := by
  rcases possibilities_Neq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (⟨hq, e0, e1⟩))

private theorem rowsA_OnlyOnce {q : Rat}
    (h : observed "OnlyOnce" [] q) :
    (q = 11) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_Running {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Running" [a0, a1, a2] q) :
    (q = 23 ∧ a0 = cls m27.term ∧ a1 = cls m1.term ∧ a2 = cls m86.term) ∨
    (q = 39 ∧ a0 = cls m46.term ∧ a1 = cls m1.term ∧ a2 = cls m104.term) ∨
    (q = 39 ∧ a0 = cls m46.term ∧ a1 = cls m32.term ∧ a2 = cls m78.term) ∨
    (q = 43 ∧ a0 = cls m32.term ∧ a1 = cls m1.term ∧ a2 = cls m106.term) ∨
    (q = 45 ∧ a0 = cls m52.term ∧ a1 = cls m1.term ∧ a2 = cls m93.term) ∨
    (q = 45 ∧ a0 = cls m52.term ∧ a1 = cls m32.term ∧ a2 = cls m81.term) ∨
    (q = 49 ∧ a0 = cls m32.term ∧ a1 = cls m1.term ∧ a2 = cls m90.term) ∨
    (q = 53 ∧ a0 = cls m1.term ∧ a1 = cls m32.term ∧ a2 = cls m108.term) ∨
    (q = 53 ∧ a0 = cls m1.term ∧ a1 = cls m32.term ∧ a2 = cls m97.term) ∨
    (q = 53 ∧ a0 = cls m1.term ∧ a1 = cls m27.term ∧ a2 = cls m109.term) ∨
    (q = 53 ∧ a0 = cls m1.term ∧ a1 = cls m27.term ∧ a2 = cls m110.term) ∨
    (q = 53 ∧ a0 = cls m1.term ∧ a1 = cls m52.term ∧ a2 = cls m111.term) ∨
    (q = 56 ∧ a0 = cls m32.term ∧ a1 = cls m27.term ∧ a2 = cls m112.term) ∨
    (q = 56 ∧ a0 = cls m32.term ∧ a1 = cls m27.term ∧ a2 = cls m113.term) ∨
    (q = 56 ∧ a0 = cls m32.term ∧ a1 = cls m1.term ∧ a2 = cls m92.term) := by
  rcases possibilities_Running h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1, e2⟩))))))))))))))

private theorem rowsA_ServNet {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "ServNet" [a0] q) :
    (q = 5 ∧ a0 = cls m49.term) ∨
    (q = 6 ∧ a0 = cls m52.term) ∨
    (q = 7 ∧ a0 = cls m46.term) := by
  rcases possibilities_ServNet h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (⟨hq, e0⟩))

private theorem rowsA_Subscribe {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Subscribe" [a0, a1] q) :
    (q = 20 ∧ a0 = cls m27.term ∧ a1 = cls m1.term) := by
  rcases possibilities_Subscribe h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_UDM_HomeNet {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UDM_HomeNet" [a0, a1] q) :
    (q = 34 ∧ a0 = cls m32.term ∧ a1 = cls m1.term) := by
  rcases possibilities_UDM_HomeNet h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_UDM_ID {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UDM_ID" [a0] q) :
    (q = 9 ∧ a0 = cls m1.term) := by
  rcases possibilities_UDM_ID h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_UE_Init {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UE_Init" [a0, a1] q) :
    (q = 14 ∧ a0 = cls m8.term ∧ a1 = cls m27.term) := by
  rcases possibilities_UE_Init h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_Unique {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Unique" [a0] q) :
    (q = 20 ∧ a0 = cls m8.term) := by
  rcases possibilities_Unique h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩ | ⟨rfl, e_6, e_7⟩ | ⟨rfl, e_8, e_9⟩ | ⟨rfl, e_10, e_11⟩
  · exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m100.term = rep.repr m101.term)).trans (rep.sound _)))).trans e_5.symm)
  · exact Msg.cls_eq_iff.mp ((e_6.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m102.term = rep.repr m101.term)).trans (rep.sound _)))).trans e_7.symm)
  · exact Msg.cls_eq_iff.mp ((e_8.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m100.term = rep.repr m101.term)).trans (rep.sound _)))).trans e_9.symm)
  · exact Msg.cls_eq_iff.mp ((e_10.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m103.term = rep.repr m101.term)).trans (rep.sound _)))).trans e_11.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro x_12 _ t_13
  rintro h_14
  rcases rowsA_Neq h_14 with ⟨rfl, e_15, e_16⟩ | ⟨rfl, e_17, e_18⟩ | ⟨rfl, e_19, e_20⟩
  · exact absurd (e_15.symm.trans e_16) (distinctFreeMessages m5.term m8.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact absurd (e_17.symm.trans e_18) (distinctFreeMessages m5.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact absurd (e_19.symm.trans e_20) (distinctFreeMessages m32.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_unique : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».unique.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Unique" [cls msg_x] time_i) ∧ (observed "Unique" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_21 _ t_22 t_23
  rintro ⟨h_24, h_25⟩
  rcases rowsA_Unique h_24 with ⟨rfl, e_26⟩
  rcases rowsA_Unique h_25 with ⟨rfl, e_27⟩
  decide

private theorem law_ServNet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».ServNet_once.deep := by
  intro θ _
  change (∀ (msg_SN : Message), InDomain sourceTheory.sig .msg msg_SN → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "ServNet" [cls msg_SN] time_i) ∧ (observed "ServNet" [cls msg_SN] time_j)) → (time_i = time_j)))))
  intro x_28 _ t_29 t_30
  rintro ⟨h_31, h_32⟩
  rcases rowsA_ServNet h_31 with ⟨rfl, e_33⟩ | ⟨rfl, e_37⟩ | ⟨rfl, e_41⟩
  · rcases rowsA_ServNet h_32 with ⟨rfl, e_34⟩ | ⟨rfl, e_35⟩ | ⟨rfl, e_36⟩
    · decide
    · exact absurd (e_33.symm.trans e_35) (distinctFreeMessages m49.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_33.symm.trans e_36) (distinctFreeMessages m49.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_ServNet h_32 with ⟨rfl, e_38⟩ | ⟨rfl, e_39⟩ | ⟨rfl, e_40⟩
    · exact absurd (e_37.symm.trans e_38) (distinctFreeMessages m52.term m49.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_37.symm.trans e_40) (distinctFreeMessages m52.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_ServNet h_32 with ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩
    · exact absurd (e_41.symm.trans e_42) (distinctFreeMessages m46.term m49.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_41.symm.trans e_43) (distinctFreeMessages m46.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_AUSF_Homenet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».AUSF_Homenet_once.deep := by
  intro θ _
  change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AUSF_ID" [cls msg_AUSF] time_i) ∧ (observed "AUSF_ID" [cls msg_AUSF] time_j)) → (time_i = time_j)))))
  intro x_45 _ t_46 t_47
  rintro ⟨h_48, h_49⟩
  rcases rowsA_AUSF_ID h_48 with ⟨rfl, e_50⟩
  rcases rowsA_AUSF_ID h_49 with ⟨rfl, e_51⟩
  decide

private theorem law_UDM_HomeNet_once_link : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UDM_HomeNet_once_link.deep := by
  intro θ _
  change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (msg_UDM : Message), InDomain sourceTheory.sig .msg msg_UDM → (∀ (msg_UDM1 : Message), InDomain sourceTheory.sig .msg msg_UDM1 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UDM_HomeNet" [cls msg_AUSF, cls msg_UDM] time_i) ∧ (observed "UDM_HomeNet" [cls msg_AUSF, cls msg_UDM1] time_j)) → (time_i = time_j)))))))
  intro x_52 _ x_53 _ x_54 _ t_55 t_56
  rintro ⟨h_57, h_58⟩
  rcases rowsA_UDM_HomeNet h_57 with ⟨rfl, e_59, e_60⟩
  rcases rowsA_UDM_HomeNet h_58 with ⟨rfl, e_61, e_62⟩
  decide

private theorem law_UDM_HomeNet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UDM_HomeNet_once.deep := by
  intro θ _
  change (∀ (msg_UDM : Message), InDomain sourceTheory.sig .msg msg_UDM → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UDM_ID" [cls msg_UDM] time_i) ∧ (observed "UDM_ID" [cls msg_UDM] time_j)) → (time_i = time_j)))))
  intro x_63 _ t_64 t_65
  rintro ⟨h_66, h_67⟩
  rcases rowsA_UDM_ID h_66 with ⟨rfl, e_68⟩
  rcases rowsA_UDM_ID h_67 with ⟨rfl, e_69⟩
  decide

private theorem law_UE_Init_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UE_Init_once.deep := by
  intro θ _
  change (∀ (msg_UE : Message), InDomain sourceTheory.sig .msg msg_UE → (∀ (msg_supi : Message), InDomain sourceTheory.sig .msg msg_supi → (∀ (msg_supi1 : Message), InDomain sourceTheory.sig .msg msg_supi1 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UE_Init" [cls msg_UE, cls msg_supi] time_i) ∧ (observed "UE_Init" [cls msg_UE, cls msg_supi1] time_j)) → (time_i = time_j)))))))
  intro x_70 _ x_71 _ x_72 _ t_73 t_74
  rintro ⟨h_75, h_76⟩
  rcases rowsA_UE_Init h_75 with ⟨rfl, e_77, e_78⟩
  rcases rowsA_UE_Init h_76 with ⟨rfl, e_79, e_80⟩
  decide

private theorem law_Associate_SEAF : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Associate_SEAF.deep := by
  intro θ _
  change (∀ (msg_idAUSF : Message), InDomain sourceTheory.sig .msg msg_idAUSF → (∀ (msg_idSN : Message), InDomain sourceTheory.sig .msg msg_idSN → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Associate_SEAF_AUSF" [cls msg_idSN, cls msg_idAUSF] time_i) ∧ (observed "Associate_SEAF_AUSF" [cls msg_idSN, cls msg_idAUSF] time_j)) → (time_i = time_j))))))
  intro x_81 _ x_82 _ t_83 t_84
  rintro ⟨h_85, h_86⟩
  rcases rowsA_Associate_SEAF_AUSF h_85 with ⟨rfl, e_87, e_88⟩ | ⟨rfl, e_95, e_96⟩ | ⟨rfl, e_103, e_104⟩
  · rcases rowsA_Associate_SEAF_AUSF h_86 with ⟨rfl, e_89, e_90⟩ | ⟨rfl, e_91, e_92⟩ | ⟨rfl, e_93, e_94⟩
    · decide
    · exact absurd (e_87.symm.trans e_91) (distinctFreeMessages m46.term m49.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_87.symm.trans e_93) (distinctFreeMessages m46.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Associate_SEAF_AUSF h_86 with ⟨rfl, e_97, e_98⟩ | ⟨rfl, e_99, e_100⟩ | ⟨rfl, e_101, e_102⟩
    · exact absurd (e_95.symm.trans e_97) (distinctFreeMessages m49.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_95.symm.trans e_101) (distinctFreeMessages m49.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Associate_SEAF_AUSF h_86 with ⟨rfl, e_105, e_106⟩ | ⟨rfl, e_107, e_108⟩ | ⟨rfl, e_109, e_110⟩
    · exact absurd (e_103.symm.trans e_105) (distinctFreeMessages m52.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_103.symm.trans e_107) (distinctFreeMessages m52.term m49.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».subscribe_once.deep := by
  intro θ _
  change (∀ (msg_UDM1 : Message), InDomain sourceTheory.sig .msg msg_UDM1 → (∀ (msg_UDM2 : Message), InDomain sourceTheory.sig .msg msg_UDM2 → (∀ (msg_supi : Message), InDomain sourceTheory.sig .msg msg_supi → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Subscribe" [cls msg_supi, cls msg_UDM1] time_i) ∧ (observed "Subscribe" [cls msg_supi, cls msg_UDM2] time_j)) → (time_i = time_j)))))))
  intro x_111 _ x_112 _ x_113 _ t_114 t_115
  rintro ⟨h_116, h_117⟩
  rcases rowsA_Subscribe h_116 with ⟨rfl, e_118, e_119⟩
  rcases rowsA_Subscribe h_117 with ⟨rfl, e_120, e_121⟩
  decide

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».OnlyOnce.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [] time_i) ∧ (observed "OnlyOnce" [] time_j)) → (time_i = time_j))))
  intro t_122 t_123
  rintro ⟨h_124, h_125⟩
  rcases rowsA_OnlyOnce h_124 with rfl
  rcases rowsA_OnlyOnce h_125 with rfl
  decide

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [«5G_EAP_TLS».Equality.deep, «5G_EAP_TLS».Inequality.deep, «5G_EAP_TLS».unique.deep, «5G_EAP_TLS».ServNet_once.deep, «5G_EAP_TLS».AUSF_Homenet_once.deep, «5G_EAP_TLS».UDM_HomeNet_once_link.deep, «5G_EAP_TLS».UDM_HomeNet_once.deep, «5G_EAP_TLS».UE_Init_once.deep, «5G_EAP_TLS».Associate_SEAF.deep, «5G_EAP_TLS».subscribe_once.deep, «5G_EAP_TLS».OnlyOnce.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_Inequality
  · exact law_unique
  · exact law_ServNet_once
  · exact law_AUSF_Homenet_once
  · exact law_UDM_HomeNet_once_link
  · exact law_UDM_HomeNet_once
  · exact law_UE_Init_once
  · exact law_Associate_SEAF
  · exact law_subscribe_once
  · exact law_OnlyOnce

theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (msg_UDM : Message), InDomain sourceTheory.sig .msg msg_UDM → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_AUSF, cls msg_UDM, cls (.app "pair" [(.pub "AUSF".toUTF8), (.app "pair" [(.pub "UDM".toUTF8), (.app "pair" [(.pub "idSN".toUTF8), msg_t])])])] time_i) → ((∃ (time_j : Rat), (observed "Running" [cls msg_UDM, cls msg_AUSF, cls (.app "pair" [(.pub "AUSF".toUTF8), (.app "pair" [(.pub "UDM".toUTF8), (.app "pair" [(.pub "idSN".toUTF8), msg_t])])])] time_j)) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (time_r : Rat), (observed "Reveal" [cls (.app "pair" [(.pub "UE".toUTF8), msg_C])] time_r))))))))) at claimed
  have h_126 := claimed m32.term m32.built m1.term m1.built m46.term m46.built 56
  have h_127 := h_126 (by
      exact (hasAction_sound (i := 55) (rep := rep) («as» := witness) (name := "Commit") (args := [m32.term, m1.term, (.app "pair" [(.pub "AUSF".toUTF8), (.app "pair" [(.pub "UDM".toUTF8), (.app "pair" [(.pub "idSN".toUTF8), m46.term])])])]) (by decide +kernel)))
  rcases h_127 with h_128 | h_129
  · obtain ⟨t_130, h_131⟩ := h_128
    rcases rowsA_Running h_131 with ⟨rfl, e_132, e_133, e_134⟩ | ⟨rfl, e_135, e_136, e_137⟩ | ⟨rfl, e_138, e_139, e_140⟩ | ⟨rfl, e_141, e_142, e_143⟩ | ⟨rfl, e_144, e_145, e_146⟩ | ⟨rfl, e_147, e_148, e_149⟩ | ⟨rfl, e_150, e_151, e_152⟩ | ⟨rfl, e_153, e_154, e_155⟩ | ⟨rfl, e_156, e_157, e_158⟩ | ⟨rfl, e_159, e_160, e_161⟩ | ⟨rfl, e_162, e_163, e_164⟩ | ⟨rfl, e_165, e_166, e_167⟩ | ⟨rfl, e_168, e_169, e_170⟩ | ⟨rfl, e_171, e_172, e_173⟩ | ⟨rfl, e_174, e_175, e_176⟩
    · exact absurd e_132 (distinctFreeMessages m1.term m27.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_135 (distinctFreeMessages m1.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_138 (distinctFreeMessages m1.term m46.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_141 (distinctFreeMessages m1.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_144 (distinctFreeMessages m1.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_147 (distinctFreeMessages m1.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_150 (distinctFreeMessages m1.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_155 (distinctFreeMessages m99.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_158 (distinctFreeMessages m99.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_160 (distinctFreeMessages m32.term m27.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_163 (distinctFreeMessages m32.term m27.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_166 (distinctFreeMessages m32.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_168 (distinctFreeMessages m1.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_171 (distinctFreeMessages m1.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_174 (distinctFreeMessages m1.term m32.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_177, _, t_178, h_179⟩ := h_129
    exact (absent (steps := witness) (f := _) (by rfl) h_179).elim

#tamarin_check_axioms refutation

end «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev_ATALL_without_ac
