import External._5g_eap_tls.pk_ausf_source.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace «5G_EAP_TLS».executability_honest
open Tamarin.Semantics GroundExecution
open «5G_EAP_TLS»

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := «5G_EAP_TLS».deep

private def m0 : Value sourceTheory.sig := .pub "PLMNID"
def m1 : Value sourceTheory.sig := .pub "$idSN"
private def m2 : Value sourceTheory.sig := .pub "5G"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "Success"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "EAP_TLS_START"
private def m8 : Value sourceTheory.sig := .pub "EAP_TLS"
private def m9 : Value sourceTheory.sig := .fresh 13
private def m10 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "$idCA"
private def m12 : Value sourceTheory.sig := .app "pair" [m11, m10] (by decide)
private def m13 : Value sourceTheory.sig := .app "sign" [m12, m9] (by decide)
def m14 : Value sourceTheory.sig := .pub "$idAUSF"
private def m15 : Value sourceTheory.sig := .pub "CA"
private def m16 : Value sourceTheory.sig := .pub "Agent"
private def m17 : Value sourceTheory.sig := .pub "Cert_Channel"
private def m18 : Value sourceTheory.sig := .pub "certReq"
private def m19 : Value sourceTheory.sig := .fresh 18
private def m20 : Value sourceTheory.sig := .app "pk" [m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m14, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m18, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "certResp"
private def m24 : Value sourceTheory.sig := .app "pair" [m20, m11] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m14, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "sign" [m25, m9] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m11, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m20, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m14, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m23, m29] (by decide)
private def m31 : Value sourceTheory.sig := .pub "$idUE"
private def m32 : Value sourceTheory.sig := .fresh 40
private def m33 : Value sourceTheory.sig := .app "pk" [m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m18, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m33, m11] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m31, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "sign" [m37, m9] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m11, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m33, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m31, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m23, m41] (by decide)
def m43 : Value sourceTheory.sig := .pub "$idUDM"
private def m44 : Value sourceTheory.sig := .fresh 9
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
def m46 : Value sourceTheory.sig := .fresh 39
private def m47 : Value sourceTheory.sig := .fresh 58
private def m48 : Value sourceTheory.sig := .fresh 59
private def m49 : Value sourceTheory.sig := .app "pair" [m46, m47] (by decide)
private def m50 : Value sourceTheory.sig := .app "aenc" [m49, m45] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m50, m43] (by decide)
def m52 : Value sourceTheory.sig := .pub "AUSF"
def m53 : Value sourceTheory.sig := .pub "SEAF"
private def m54 : Value sourceTheory.sig := .pub "SEAF_AUSF"
private def m55 : Value sourceTheory.sig := .pub "air"
private def m56 : Value sourceTheory.sig := .app "pair" [m51, m5] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m55, m56] (by decide)
def m58 : Value sourceTheory.sig := .pub "UDM"
private def m59 : Value sourceTheory.sig := .pub "AUSF_UDM"
private def m60 : Value sourceTheory.sig := .pub "agr"
private def m61 : Value sourceTheory.sig := .app "pair" [m43, m5] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m50, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m60, m62] (by decide)
private def m64 : Value sourceTheory.sig := .pub "agresp"
private def m65 : Value sourceTheory.sig := .pub "Use_EAP_TLS"
private def m66 : Value sourceTheory.sig := .app "pair" [m46, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m31, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m64, m67] (by decide)
private def m69 : Value sourceTheory.sig := .fresh 77
private def m70 : Value sourceTheory.sig := .pub "authReq"
private def m71 : Value sourceTheory.sig := .app "pair" [m70, m7] (by decide)
private def m72 : Value sourceTheory.sig := .fresh 69
private def m73 : Value sourceTheory.sig := .fresh 63
private def m74 : Value sourceTheory.sig := .pub "Methods_UE"
private def m75 : Value sourceTheory.sig := .app "pair" [m73, m74] (by decide)
private def m76 : Value sourceTheory.sig := .pub "authResp"
private def m77 : Value sourceTheory.sig := .app "pair" [m76, m75] (by decide)
private def m78 : Value sourceTheory.sig := .pub "authReq_cert"
private def m79 : Value sourceTheory.sig := .fresh 112
private def m80 : Value sourceTheory.sig := .pub "Method_AUSF"
private def m81 : Value sourceTheory.sig := .app "pair" [m29, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m79, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m78, m82] (by decide)
private def m84 : Value sourceTheory.sig := .pub "Rekey"
private def m85 : Value sourceTheory.sig := .fresh 125
private def m86 : Value sourceTheory.sig := .app "aenc" [m85, m20] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m29, m85] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m41, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m79, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m73, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "hash" [m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "sign" [m91, m32] (by decide)
private def m93 : Value sourceTheory.sig := .app "PRF" [m73, m85, m79] (by decide)
private def m94 : Value sourceTheory.sig := .pub "client_finished"
private def m95 : Value sourceTheory.sig := .app "pair" [m90, m92] (by decide)
private def m96 : Value sourceTheory.sig := .app "hash" [m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "PRF" [m93, m94, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m92, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m41, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m86, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m84, m100] (by decide)
private def m102 : Value sourceTheory.sig := .pub "Prekey"
private def m103 : Value sourceTheory.sig := .app "pair" [m102, m100] (by decide)
private def m104 : Value sourceTheory.sig := .pub "authResp_prekey"
private def m105 : Value sourceTheory.sig := .app "pair" [m104, m103] (by decide)
private def m106 : Value sourceTheory.sig := .pub "authReq_confirm"
private def m107 : Value sourceTheory.sig := .pub "server_finished"
private def m108 : Value sourceTheory.sig := .app "pair" [m90, m98] (by decide)
private def m109 : Value sourceTheory.sig := .app "hash" [m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "PRF" [m93, m107, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m106, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m93, m1] (by decide)
def m113 : Value sourceTheory.sig := .app "KDF" [m112] (by decide)
def m114 : Value sourceTheory.sig := .pub "UE"
private def m115 : Value sourceTheory.sig := .app "pair" [m113, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "hash" [m115] (by decide)
private def m117 : Value sourceTheory.sig := .pub "authResp_confirm"
private def m118 : Value sourceTheory.sig := .app "pair" [m117, m8] (by decide)
private def m119 : Value sourceTheory.sig := .pub "authReq_succ"
private def m120 : Value sourceTheory.sig := .app "pair" [m46, m113] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m31, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m4, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m119, m122] (by decide)
private def m124 : Value sourceTheory.sig := .pub "seaf_key_confirm"
private def m125 : Value sourceTheory.sig := .app "pair" [m113, m53] (by decide)
private def m126 : Value sourceTheory.sig := .app "hash" [m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "hash" [m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m124, m127] (by decide)
private def m129 : Value sourceTheory.sig := .pub "ausf_key_confirm"
private def m130 : Value sourceTheory.sig := .app "pair" [m113, m52] (by decide)
private def m131 : Value sourceTheory.sig := .app "hash" [m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m129, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "verify" [m13, m12, m10] (by decide)
private def m134 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m135 : Value sourceTheory.sig := .app "verify" [m26, m25, m10] (by decide)
private def m136 : Value sourceTheory.sig := .app "verify" [m38, m37, m10] (by decide)
private def m137 : Value sourceTheory.sig := .app "verify" [m92, m91, m33] (by decide)

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.pairing (by decide +kernel) (by decide +kernel)).representatives

def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "Success",
    publicName sourceTheory "5G",
    publicName sourceTheory "PLMNID",
    publicName sourceTheory "$idSN",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    send sourceTheory m6,
    publicName sourceTheory "EAP_TLS_START",
    send sourceTheory m7,
    publicName sourceTheory "EAP_TLS",
    send sourceTheory m8,
    -- init_servNet
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        publicNames := [("idSN", "$idSN")] },
    fresh sourceTheory 9,
    -- init_UDM
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("sk_UDM", 9)],
        publicNames := [("idUDM", "$idUDM")] },
    fresh sourceTheory 13,
    -- CA_register
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("sk_CA", 13)],
        publicNames := [("idCA", "$idCA")] },
    fresh sourceTheory 18,
    -- AUSF_register
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("sk_AUSF", 18)],
        messages := [("pk_CA", m10), ("sign_CA", m13)],
        publicNames := [("idAUSF", "$idAUSF"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m11), ("ReceiveType", m15), ("SendType", m16), ("channelname", m17), ("m", m22)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m11), ("ReceiveType", m15), ("SendType", m16), ("channelname", m17), ("m", m22)] },
    -- CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("sk_CA", 13)],
        messages := [("pk_A", m20)],
        publicNames := [("A", "$idAUSF"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m11), ("B", m14), ("ReceiveType", m16), ("SendType", m15), ("channelname", m17), ("m", m30)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m11), ("B", m14), ("ReceiveType", m16), ("SendType", m15), ("channelname", m17), ("m", m30)] },
    -- init_AUSF
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("sk_AUSF", 18), ("sk_UDM", 9)],
        messages := [("pk_CA", m10), ("sign_AUSF", m26)],
        publicNames := [("idAUSF", "$idAUSF"), ("idCA", "$idCA"), ("idUDM", "$idUDM")] },
    -- Associate_SAU
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("sk_AUSF", 18), ("sk_UDM", 9)],
        messages := [("SNName", m5), ("cert_AUSF", m29), ("pk_CA", m10)],
        publicNames := [("idAUSF", "$idAUSF"), ("idSN", "$idSN"), ("idUDM", "$idUDM")] },
    fresh sourceTheory 39,
    fresh sourceTheory 40,
    -- UE_register
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("sk_UE", 40), ("supi", 39)],
        messages := [("pk_CA", m10), ("sign_CA", m13)],
        publicNames := [("idCA", "$idCA"), ("idUE", "$idUE")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m31), ("B", m11), ("ReceiveType", m15), ("SendType", m16), ("channelname", m17), ("m", m35)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m31), ("B", m11), ("ReceiveType", m15), ("SendType", m16), ("channelname", m17), ("m", m35)] },
    -- CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("sk_CA", 13)],
        messages := [("pk_A", m33)],
        publicNames := [("A", "$idUE"), ("idCA", "$idCA")] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m11), ("B", m31), ("ReceiveType", m16), ("SendType", m15), ("channelname", m17), ("m", m42)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m11), ("B", m31), ("ReceiveType", m16), ("SendType", m15), ("channelname", m17), ("m", m42)] },
    -- init_UE
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("sk_UDM", 9), ("sk_UE", 40), ("supi", 39)],
        messages := [("pk_CA", m10), ("sign_UE", m38)],
        publicNames := [("idCA", "$idCA"), ("idUDM", "$idUDM"), ("idUE", "$idUE")] },
    fresh sourceTheory 58,
    fresh sourceTheory 59,
    -- ue_send_regReq
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("Rue", 58), ("UE_tid", 59)],
        messages := [("cert_UE", m41), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("pk_UDM", m45), ("sk_UE", m32), ("supi", m46)] },
    fresh sourceTheory 63,
    -- ue_receive_authReq_send_authResp
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("Rue1", 63)],
        messages := [("Rue", m47), ("UE_tid", m48), ("cert_UE", m41), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("pk_UDM", m45), ("sk_UE", m32), ("supi", m46)] },
    observe sourceTheory m51,
    send sourceTheory m51,
    fresh sourceTheory 69,
    -- seaf_receive_regReq_send_air
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("SEAF_tid", 69)],
        messages := [("SNName", m5), ("conc_supi", m50), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m57)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m57)] },
    fresh sourceTheory 77,
    -- ausf_receive_air_send_agr
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("AUSF_tid", 77)],
        messages := [("cert_AUSF", m29), ("conc_supi", m50), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("pk_CA", m10), ("sk_AUSF", m19)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m43), ("ReceiveType", m58), ("SendType", m52), ("channelname", m59), ("m", m63)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m43), ("ReceiveType", m58), ("SendType", m52), ("channelname", m59), ("m", m63)] },
    fresh sourceTheory 85,
    -- UDM_receive_air_send_agresp
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("UDM_tid", 85)],
        messages := [("Rue", m47), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_UE", m33), ("sk_UDM", m44), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m43), ("B", m14), ("ReceiveType", m52), ("SendType", m58), ("channelname", m59), ("m", m68)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m43), ("B", m14), ("ReceiveType", m52), ("SendType", m58), ("channelname", m59), ("m", m68)] },
    -- ausf_receive_agresp_send_authReq
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        messages := [("AUSF_tid", m69), ("cert_AUSF", m29), ("conc_supi", m50), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("sk_AUSF", m19), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m71)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m71)] },
    -- seaf_forward_authReq
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        messages := [("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43)] },
    observe sourceTheory m75,
    send sourceTheory m75,
    -- seaf_forward_authResp
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        messages := [("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m77)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m77)] },
    fresh sourceTheory 112,
    -- ausf_receive_authResp_send_authReq_cert
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("Rausf", 112)],
        messages := [("AUSF_tid", m69), ("Rue1", m73), ("idAUSF", m14), ("idCA", m11), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("sign_AUSF", m26), ("sk_AUSF", m19), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m83)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m83)] },
    -- seaf_forward_authReq_cert
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        messages := [("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("idAUSF", m14), ("idCA", m11), ("idSN", m1), ("idUDM", m43), ("pk_AUSF", m20), ("sign_AUSF", m26)] },
    observe sourceTheory m82,
    send sourceTheory m82,
    fresh sourceTheory 125,
    -- ue_receive_authReq_cert_send_authResp_prekey
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("Rprekey", 125)],
        messages := [("Rausf", m79), ("Rue", m47), ("Rue1", m73), ("UE_tid", m48), ("idAUSF", m14), ("idCA", m11), ("idUDM", m43), ("idUE", m31), ("pk_AUSF", m20), ("pk_CA", m10), ("pk_UDM", m45), ("sign_AUSF", m26), ("sign_UE", m38), ("sk_UE", m32), ("supi", m46)] },
    publicName sourceTheory "Prekey",
    observe sourceTheory m101,
    construct sourceTheory "snd" [m101] (by decide +kernel),
    construct sourceTheory "pair" [m102, m100] (by decide +kernel),
    send sourceTheory m103,
    -- seaf_forward_authResp_prekey
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        messages := [("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("encry_Handshake_UE", m97), ("encry_Rprekey", m86), ("idAUSF", m14), ("idCA", m11), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_UE", m33), ("sign_Handshake_UE", m92), ("sign_UE", m38)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m105)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m105)] },
    -- ausf_receive_authResp_prekey_send_authReq_confirm
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        messages := [("AUSF_tid", m69), ("Rausf", m79), ("Rprekey", m85), ("Rue1", m73), ("idAUSF", m14), ("idCA", m11), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("pk_UE", m33), ("sign_AUSF", m26), ("sign_Handshake_UE", m92), ("sign_UE", m38), ("sk_AUSF", m19), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m111)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m111)] },
    -- seaf_forward_authReq_confirm
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        messages := [("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("encry_Handshake_AUSF", m110), ("encry_Rprekey", m86), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43)] },
    observe sourceTheory m110,
    send sourceTheory m110,
    -- ue_receive_authReq_confirm_send_authResp_confirm
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
        messages := [("Handshake_UE", m90), ("Ksession", m93), ("Rausf", m79), ("Rprekey", m85), ("Rue", m47), ("Rue1", m73), ("UE_tid", m48), ("cert_UE", m41), ("idAUSF", m14), ("idUDM", m43), ("idUE", m31), ("pk_AUSF", m20), ("pk_CA", m10), ("pk_UDM", m45), ("sk_UE", m32), ("supi", m46)] },
    -- ue_receive_succ_send_key_confirmation
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
        messages := [("Handshake_AUSF", m108), ("Ksession", m93), ("Rausf", m79), ("Rprekey", m85), ("Rue", m47), ("Rue1", m73), ("UE_tid", m48), ("cert_UE", m41), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_AUSF", m20), ("pk_CA", m10), ("pk_UDM", m45), ("sk_UE", m32), ("supi", m46)] },
    observe sourceTheory m116,
    send sourceTheory m116,
    -- seaf_forward_authResp_confirm
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
        messages := [("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("encry_Handshake_AUSF", m110), ("encry_Rprekey", m86), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m118)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m118)] },
    -- ausf_receive_authResp_confirm_send_authReq_succ
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
        messages := [("AUSF_tid", m69), ("Ksession", m93), ("Rausf", m79), ("Rprekey", m85), ("Rue1", m73), ("cert_AUSF", m29), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("pk_UE", m33), ("sk_AUSF", m19), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m123)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m123)] },
    -- seaf_receive_authReq_send_succ
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        messages := [("Kseaf", m113), ("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("conc_supi", m50), ("encry_Handshake_AUSF", m110), ("encry_Rprekey", m86), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("supi", m46)] },
    -- seaf_send_key_confirmation
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        messages := [("Kseaf", m113), ("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("encry_Handshake_AUSF", m110), ("encry_Rprekey", m86), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m128)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m1), ("B", m14), ("ReceiveType", m52), ("SendType", m53), ("channelname", m54), ("m", m128)] },
    -- ausf_send_key_success_confirmation
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        messages := [("AUSF_tid", m69), ("Kseaf", m113), ("Ksession", m93), ("Rausf", m79), ("Rprekey", m85), ("Rue1", m73), ("cert_AUSF", m29), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_CA", m10), ("pk_UE", m33), ("sk_AUSF", m19), ("supi", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m132)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m14), ("B", m1), ("ReceiveType", m53), ("SendType", m52), ("channelname", m54), ("m", m132)] },
    -- seaf_key_confirmation_check
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("Kseaf", m113), ("Rausf", m79), ("Rue1", m73), ("SEAF_tid", m72), ("SNName", m5), ("conc_supi", m50), ("encry_Handshake_AUSF", m110), ("encry_Rprekey", m86), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("supi", m46)] },
    observe sourceTheory m126,
    send sourceTheory m126,
    -- ue_receive_key_confirmation
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
        messages := [("Handshake_AUSF", m108), ("Kseaf", m113), ("Ksession", m93), ("Rausf", m79), ("Rprekey", m85), ("Rue", m47), ("Rue1", m73), ("UE_tid", m48), ("cert_UE", m41), ("idAUSF", m14), ("idSN", m1), ("idUDM", m43), ("idUE", m31), ("pk_AUSF", m20), ("pk_CA", m10), ("pk_UDM", m45), ("sk_UE", m32), ("supi", m46)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AUSF_ID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AUSF_ID" xs q) :
    (q = 25 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Assoc {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Assoc" xs q) :
    (q = 26 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(26, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Associate_SEAF_AUSF {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Associate_SEAF_AUSF" xs q) :
    (q = 26 ∧ xs = [cls m1.term, cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(26, [m1.term, m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 19 ∧ xs = [cls m133.term, cls m134.term]) ∨
    (q = 25 ∧ xs = [cls m135.term, cls m134.term]) ∨
    (q = 29 ∧ xs = [cls m133.term, cls m134.term]) ∨
    (q = 35 ∧ xs = [cls m136.term, cls m134.term]) ∨
    (q = 72 ∧ xs = [cls m135.term, cls m134.term]) ∨
    (q = 81 ∧ xs = [cls m137.term, cls m134.term]) ∨
    (q = 81 ∧ xs = [cls m136.term, cls m134.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(19, [m133.term, m134.term]), (25, [m135.term, m134.term]), (29, [m133.term, m134.term]), (35, [m136.term, m134.term]), (72, [m135.term, m134.term]), (81, [m137.term, m134.term]), (81, [m136.term, m134.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))

private theorem possibilities_Finished {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Finished" xs q) :
    (q = 107 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(107, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 22 ∧ xs = [cls m11.term, cls m14.term]) ∨
    (q = 25 ∧ xs = [cls m14.term, cls m11.term]) ∨
    (q = 32 ∧ xs = [cls m11.term, cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m11.term, m14.term]), (25, [m14.term, m11.term]), (32, [m11.term, m31.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 17 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ServNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ServNet" xs q) :
    (q = 13 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_AUSF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_AUSF_Session" xs q) :
    (q = 48 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(48, [m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_SEAF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_SEAF_Session" xs q) :
    (q = 44 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(44, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_UDM_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UDM_Session" xs q) :
    (q = 52 ∧ xs = [cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(52, [m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 38 ∧ xs = [cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m46.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 35 ∧ xs = [cls m46.term, cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m46.term, m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UDM_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UDM_HomeNet" xs q) :
    (q = 25 ∧ xs = [cls m14.term, cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m14.term, m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UDM_ID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UDM_ID" xs q) :
    (q = 15 ∧ xs = [cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UE_Init {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UE_Init" xs q) :
    (q = 29 ∧ xs = [cls m31.term, cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m31.term, m46.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Unique {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Unique" xs q) :
    (q = 35 ∧ xs = [cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m31.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified1 : cls m137.term = cls m134.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m91.term else m32.term))
  have verified2 : cls m135.term = cls m134.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m25.term else m9.term))
  have verified3 : cls m133.term = cls m134.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m12.term else m9.term))
  have verified4 : cls m136.term = cls m134.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m37.term else m9.term))
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro msg_x _ time_i
  rintro h0
  have rows_h0 := possibilities_Neq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m14.term ≠ cls m11.term :=
    distinctFreeMessages m14.term m11.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m14.term ≠ cls m31.term :=
    distinctFreeMessages m14.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m11.term ≠ cls m31.term :=
    distinctFreeMessages m11.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_unique : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».unique.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Unique" [cls msg_x] time_i) ∧ (observed "Unique" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Unique h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Unique h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ServNet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».ServNet_once.deep := by
  intro θ _
  change (∀ (msg_SN : Message), InDomain sourceTheory.sig .msg msg_SN → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "ServNet" [cls msg_SN] time_i) ∧ (observed "ServNet" [cls msg_SN] time_j)) → (time_i = time_j)))))
  intro msg_SN _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_ServNet h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_ServNet h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_AUSF_Homenet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».AUSF_Homenet_once.deep := by
  intro θ _
  change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AUSF_ID" [cls msg_AUSF] time_i) ∧ (observed "AUSF_ID" [cls msg_AUSF] time_j)) → (time_i = time_j)))))
  intro msg_AUSF _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_AUSF_ID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_AUSF_ID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UDM_HomeNet_once_link : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UDM_HomeNet_once_link.deep := by
  intro θ _
  change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (msg_UDM : Message), InDomain sourceTheory.sig .msg msg_UDM → (∀ (msg_UDM1 : Message), InDomain sourceTheory.sig .msg msg_UDM1 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UDM_HomeNet" [cls msg_AUSF, cls msg_UDM] time_i) ∧ (observed "UDM_HomeNet" [cls msg_AUSF, cls msg_UDM1] time_j)) → (time_i = time_j)))))))
  intro msg_AUSF _ msg_UDM _ msg_UDM1 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UDM_HomeNet h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UDM_HomeNet h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UDM_HomeNet_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UDM_HomeNet_once.deep := by
  intro θ _
  change (∀ (msg_UDM : Message), InDomain sourceTheory.sig .msg msg_UDM → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UDM_ID" [cls msg_UDM] time_i) ∧ (observed "UDM_ID" [cls msg_UDM] time_j)) → (time_i = time_j)))))
  intro msg_UDM _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UDM_ID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UDM_ID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UE_Init_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».UE_Init_once.deep := by
  intro θ _
  change (∀ (msg_UE : Message), InDomain sourceTheory.sig .msg msg_UE → (∀ (msg_supi : Message), InDomain sourceTheory.sig .msg msg_supi → (∀ (msg_supi1 : Message), InDomain sourceTheory.sig .msg msg_supi1 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UE_Init" [cls msg_UE, cls msg_supi] time_i) ∧ (observed "UE_Init" [cls msg_UE, cls msg_supi1] time_j)) → (time_i = time_j)))))))
  intro msg_UE _ msg_supi _ msg_supi1 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UE_Init h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UE_Init h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Associate_SEAF : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».Associate_SEAF.deep := by
  intro θ _
  change (∀ (msg_idAUSF : Message), InDomain sourceTheory.sig .msg msg_idAUSF → (∀ (msg_idSN : Message), InDomain sourceTheory.sig .msg msg_idSN → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Associate_SEAF_AUSF" [cls msg_idSN, cls msg_idAUSF] time_i) ∧ (observed "Associate_SEAF_AUSF" [cls msg_idSN, cls msg_idAUSF] time_j)) → (time_i = time_j))))))
  intro msg_idAUSF _ msg_idSN _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Associate_SEAF_AUSF h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Associate_SEAF_AUSF h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».subscribe_once.deep := by
  intro θ _
  change (∀ (msg_UDM1 : Message), InDomain sourceTheory.sig .msg msg_UDM1 → (∀ (msg_UDM2 : Message), InDomain sourceTheory.sig .msg msg_UDM2 → (∀ (msg_supi : Message), InDomain sourceTheory.sig .msg msg_supi → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Subscribe" [cls msg_supi, cls msg_UDM1] time_i) ∧ (observed "Subscribe" [cls msg_supi, cls msg_UDM2] time_j)) → (time_i = time_j)))))))
  intro msg_UDM1 _ msg_UDM2 _ msg_supi _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Subscribe h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Subscribe h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) «5G_EAP_TLS».OnlyOnce.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [] time_i) ∧ (observed "OnlyOnce" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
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

theorem proof : «5G_EAP_TLS».executability_honest := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨107,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨107, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))⟩, (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩, (by
      change (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Assoc" [] time_j) ∧ (observed "Assoc" [] time_k)) → (time_j = time_k))))
      intro time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Assoc h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Assoc h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_SNName1 : Message), InDomain sourceTheory.sig .msg msg_SNName1 → (∀ (msg_SNName2 : Message), InDomain sourceTheory.sig .msg msg_SNName2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "ServNet" [cls msg_SNName1] time_j) ∧ (observed "ServNet" [cls msg_SNName2] time_k)) → (time_j = time_k))))))
      intro msg_SNName1 _ msg_SNName2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ServNet h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ServNet h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_AUSF : Message), InDomain sourceTheory.sig .msg msg_AUSF → (∀ (msg_AUSF2 : Message), InDomain sourceTheory.sig .msg msg_AUSF2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "AUSF_ID" [cls msg_AUSF] time_j) ∧ (observed "AUSF_ID" [cls msg_AUSF2] time_k)) → (time_j = time_k))))))
      intro msg_AUSF _ msg_AUSF2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_AUSF_ID h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_AUSF_ID h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_S1 : Message), InDomain sourceTheory.sig .msg msg_S1 → (∀ (msg_S2 : Message), InDomain sourceTheory.sig .msg msg_S2 → (∀ (msg_ARPF1 : Message), InDomain sourceTheory.sig .msg msg_ARPF1 → (∀ (msg_ARPF2 : Message), InDomain sourceTheory.sig .msg msg_ARPF2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Subscribe" [cls msg_S1, cls msg_ARPF1] time_j) ∧ (observed "Subscribe" [cls msg_S2, cls msg_ARPF2] time_k)) → (time_j = time_k))))))))
      intro msg_S1 _ msg_S2 _ msg_ARPF1 _ msg_ARPF2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Subscribe h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Subscribe h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_SNName1 : Message), InDomain sourceTheory.sig .msg msg_SNName1 → (∀ (msg_SNName2 : Message), InDomain sourceTheory.sig .msg msg_SNName2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_SEAF_Session" [cls msg_SNName1] time_j) ∧ (observed "Start_SEAF_Session" [cls msg_SNName2] time_k)) → (time_j = time_k))))))
      intro msg_SNName1 _ msg_SNName2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_SEAF_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_SEAF_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_UE1 : Message), InDomain sourceTheory.sig .msg msg_UE1 → (∀ (msg_UE2 : Message), InDomain sourceTheory.sig .msg msg_UE2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_UE_Session" [cls msg_UE1] time_j) ∧ (observed "Start_UE_Session" [cls msg_UE2] time_k)) → (time_j = time_k))))))
      intro msg_UE1 _ msg_UE2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_UE_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_UE_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_AUSF_Session" [cls msg_HN1] time_j) ∧ (observed "Start_AUSF_Session" [cls msg_HN2] time_k)) → (time_j = time_k))))))
      intro msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_AUSF_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_AUSF_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩, (by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_UDM_Session" [cls msg_HN1] time_j) ∧ (observed "Start_UDM_Session" [cls msg_HN2] time_k)) → (time_j = time_k))))))
      intro msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_UDM_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_UDM_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩

#tamarin_check_axioms proof

end «5G_EAP_TLS».executability_honest
