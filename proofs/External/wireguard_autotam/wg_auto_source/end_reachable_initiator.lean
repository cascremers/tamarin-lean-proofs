import TamarinDyLean.ProtocolProofs.GroundSingle
import External.wireguard_autotam.wg_auto_source.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Wireguard.end_reachable_initiator
open Tamarin.Semantics GroundExecution
open Wireguard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Wireguard.deep

private def m0 : Value sourceTheory.sig := .pub "?src_addr"
private def m1 : Value sourceTheory.sig := .pub "?sock"
private def m2 : Value sourceTheory.sig := .pub "?empty_psk"
private def m3 : Value sourceTheory.sig := .pub "?sock.1"
private def m4 : Value sourceTheory.sig := .pub "?num_pk"
private def m5 : Value sourceTheory.sig := .pub "?src_addr.1"
private def m6 : Value sourceTheory.sig := .pub "g"
private def m7 : Value sourceTheory.sig := .fresh 19
private def m8 : Value sourceTheory.sig := .app "exp" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "1"
private def m10 : Value sourceTheory.sig := .pub "0"
private def m11 : Value sourceTheory.sig := .fresh 24
private def m12 : Value sourceTheory.sig := .fresh 25
private def m13 : Value sourceTheory.sig := .app "exp" [m6, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "NULL" [] (by decide)
private def m15 : Value sourceTheory.sig := .pub "Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s"
private def m16 : Value sourceTheory.sig := .app "keyhash" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "hmac" [m16, m13] (by decide)
private def m18 : Value sourceTheory.sig := .app "hmac" [m17, m9] (by decide)
private def m19 : Value sourceTheory.sig := .app "exp" [m8, m12] (by decide)
private def m20 : Value sourceTheory.sig := .app "hmac" [m18, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "hmac" [m20, m9] (by decide)
private def m22 : Value sourceTheory.sig := .pub "2"
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "hmac" [m20, m23] (by decide)
private def m25 : Value sourceTheory.sig := .fresh 14
private def m26 : Value sourceTheory.sig := .app "exp" [m6, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "WireGuard v1 zx2c4 Jason@zx2c4.com"
private def m28 : Value sourceTheory.sig := .app "pair" [m16, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "keyhash" [m14, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m29, m8] (by decide)
private def m31 : Value sourceTheory.sig := .app "keyhash" [m14, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m31, m13] (by decide)
private def m33 : Value sourceTheory.sig := .app "keyhash" [m14, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "aead_enc" [m24, m10, m26, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "aead_mac" [m24, m10, m26, m33] (by decide)
private def m36 : Value sourceTheory.sig := .app "exp" [m8, m25] (by decide)
private def m37 : Value sourceTheory.sig := .app "hmac" [m21, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "hmac" [m37, m9] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m38, m22] (by decide)
private def m40 : Value sourceTheory.sig := .app "hmac" [m37, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "$timestamp"
private def m42 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m33, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "keyhash" [m14, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "aead_enc" [m40, m10, m41, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "aead_mac" [m40, m10, m41, m44] (by decide)
private def m47 : Value sourceTheory.sig := .pub "mac1----"
private def m48 : Value sourceTheory.sig := .app "pair" [m47, m8] (by decide)
private def m49 : Value sourceTheory.sig := .app "keyhash" [m14, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m35, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m34, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m13, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m11, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m10, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m10, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m10, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m9, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "keyhash" [m49, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m59, m10] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m46, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m45, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m35, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m34, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m13, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m11, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m10, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m10, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m10, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m9, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "mult" [m7, m12] (by decide)
private def m72 : Value sourceTheory.sig := .app "exp" [m6, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "hmac" [m18, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "hmac" [m73, m9] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m74, m22] (by decide)
private def m76 : Value sourceTheory.sig := .app "hmac" [m73, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "aead_enc" [m76, m10, m26, m33] (by decide)
private def m78 : Value sourceTheory.sig := .app "aead_mac" [m76, m10, m26, m33] (by decide)
private def m79 : Value sourceTheory.sig := .app "mult" [m7, m25] (by decide)
private def m80 : Value sourceTheory.sig := .app "exp" [m6, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "hmac" [m74, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "hmac" [m81, m9] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m82, m22] (by decide)
private def m84 : Value sourceTheory.sig := .app "hmac" [m81, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m77, m78] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m33, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "keyhash" [m14, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "aead_enc" [m84, m10, m41, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "aead_mac" [m84, m10, m41, m87] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m88, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m78, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m77, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m13, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m11, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m10, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m10, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m10, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m9, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "keyhash" [m49, m98] (by decide)
private def m100 : Value sourceTheory.sig := .pub "?parsemacmac2_i"
private def m101 : Value sourceTheory.sig := .app "pair" [m99, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m89, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m88, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m78, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m77, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m13, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m11, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m10, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m10, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m10, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m9, m110] (by decide)
private def m112 : Value sourceTheory.sig := .pub "3"
private def m113 : Value sourceTheory.sig := .app "pair" [m87, m90] (by decide)
private def m114 : Value sourceTheory.sig := .app "keyhash" [m14, m113] (by decide)
private def m115 : Value sourceTheory.sig := .fresh 31
private def m116 : Value sourceTheory.sig := .fresh 34
private def m117 : Value sourceTheory.sig := .app "exp" [m6, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "hmac" [m82, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "hmac" [m118, m9] (by decide)
private def m120 : Value sourceTheory.sig := .app "exp" [m13, m116] (by decide)
private def m121 : Value sourceTheory.sig := .app "hmac" [m119, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "hmac" [m121, m9] (by decide)
private def m123 : Value sourceTheory.sig := .app "exp" [m26, m116] (by decide)
private def m124 : Value sourceTheory.sig := .app "hmac" [m122, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "hmac" [m124, m9] (by decide)
private def m126 : Value sourceTheory.sig := .app "hmac" [m125, m2] (by decide)
private def m127 : Value sourceTheory.sig := .app "hmac" [m126, m9] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m127, m22] (by decide)
private def m129 : Value sourceTheory.sig := .app "hmac" [m126, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m129, m112] (by decide)
private def m131 : Value sourceTheory.sig := .app "hmac" [m126, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m114, m117] (by decide)
private def m133 : Value sourceTheory.sig := .app "keyhash" [m14, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m133, m129] (by decide)
private def m135 : Value sourceTheory.sig := .app "keyhash" [m14, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "aead_mac" [m131, m10, m14, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m47, m26] (by decide)
private def m138 : Value sourceTheory.sig := .app "keyhash" [m14, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m117, m136] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m11, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m115, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m10, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m10, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m10, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m22, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "keyhash" [m138, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m146, m10] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m136, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m117, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m11, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m115, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m10, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m10, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m10, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m22, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "mult" [m12, m116] (by decide)
private def m157 : Value sourceTheory.sig := .app "exp" [m6, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "hmac" [m119, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "hmac" [m158, m9] (by decide)
private def m160 : Value sourceTheory.sig := .app "mult" [m116, m25] (by decide)
private def m161 : Value sourceTheory.sig := .app "exp" [m6, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "hmac" [m159, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "hmac" [m162, m9] (by decide)
private def m164 : Value sourceTheory.sig := .app "hmac" [m163, m2] (by decide)
private def m165 : Value sourceTheory.sig := .app "hmac" [m164, m9] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m165, m22] (by decide)
private def m167 : Value sourceTheory.sig := .app "hmac" [m164, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m167, m112] (by decide)
private def m169 : Value sourceTheory.sig := .app "hmac" [m164, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m133, m167] (by decide)
private def m171 : Value sourceTheory.sig := .app "keyhash" [m14, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "aead_mac" [m169, m10, m14, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m117, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m11, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m115, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m10, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m10, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m10, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m22, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "keyhash" [m138, m179] (by decide)
private def m181 : Value sourceTheory.sig := .pub "?mac2_r"
private def m182 : Value sourceTheory.sig := .app "pair" [m180, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m172, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m117, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m11, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m115, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m10, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m10, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m10, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m22, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "exp" [m117, m12] (by decide)
private def m192 : Value sourceTheory.sig := .app "hmac" [m119, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "hmac" [m192, m9] (by decide)
private def m194 : Value sourceTheory.sig := .app "exp" [m117, m25] (by decide)
private def m195 : Value sourceTheory.sig := .app "hmac" [m193, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "hmac" [m195, m9] (by decide)
private def m197 : Value sourceTheory.sig := .app "hmac" [m196, m2] (by decide)
private def m198 : Value sourceTheory.sig := .app "hmac" [m197, m9] (by decide)
private def m199 : Value sourceTheory.sig := .app "hmac" [m198, m14] (by decide)
private def m200 : Value sourceTheory.sig := .app "hmac" [m199, m9] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m200, m22] (by decide)
private def m202 : Value sourceTheory.sig := .app "hmac" [m199, m201] (by decide)
private def m203 : Value sourceTheory.sig := .pub "$sending_key_counter"
private def m204 : Value sourceTheory.sig := .app "hmac" [m165, m14] (by decide)
private def m205 : Value sourceTheory.sig := .app "hmac" [m204, m9] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m205, m22] (by decide)
private def m207 : Value sourceTheory.sig := .app "hmac" [m204, m206] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?src_addr",
    send sourceTheory m0,
    publicName sourceTheory "?sock",
    send sourceTheory m1,
    publicName sourceTheory "?empty_psk",
    send sourceTheory m2,
    send sourceTheory m2,
    publicName sourceTheory "?sock.1",
    send sourceTheory m3,
    publicName sourceTheory "?num_pk",
    send sourceTheory m4,
    publicName sourceTheory "?src_addr.1",
    send sourceTheory m5,
    fresh sourceTheory 14,
    -- Create_arg_priv
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("dh_ltk", 14)] },
    fresh sourceTheory 19,
    -- Create_arg_priv
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("dh_ltk", 19)] },
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    -- Initiator_START_to_NoCookie
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("i_ephemeral_private", 25), ("sidI", 24), ("sk_i", 14)],
        messages := [("empty_psk", m2), ("pk_r", m8), ("sock", m1)],
        publicNames := [("timestamp", "$timestamp")] },
    publicName sourceTheory "1",
    publicName sourceTheory "0",
    observe sourceTheory m70,
    construct sourceTheory "snd" [m70] (by decide +kernel),
    construct sourceTheory "snd" [m69] (by decide +kernel),
    construct sourceTheory "snd" [m68] (by decide +kernel),
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "fst" [m66] (by decide +kernel),
    construct sourceTheory "snd" [m66] (by decide +kernel),
    construct sourceTheory "fst" [m65] (by decide +kernel),
    construct sourceTheory "snd" [m65] (by decide +kernel),
    construct sourceTheory "fst" [m64] (by decide +kernel),
    construct sourceTheory "snd" [m64] (by decide +kernel),
    construct sourceTheory "fst" [m63] (by decide +kernel),
    construct sourceTheory "snd" [m63] (by decide +kernel),
    construct sourceTheory "fst" [m62] (by decide +kernel),
    construct sourceTheory "snd" [m62] (by decide +kernel),
    construct sourceTheory "fst" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "fst" [m60] (by decide +kernel),
    publicName sourceTheory "?parsemacmac2_i",
    construct sourceTheory "pair" [m99, m100] (by decide +kernel),
    construct sourceTheory "pair" [m89, m101] (by decide +kernel),
    construct sourceTheory "pair" [m88, m102] (by decide +kernel),
    construct sourceTheory "pair" [m78, m103] (by decide +kernel),
    construct sourceTheory "pair" [m77, m104] (by decide +kernel),
    construct sourceTheory "pair" [m13, m105] (by decide +kernel),
    construct sourceTheory "pair" [m11, m106] (by decide +kernel),
    construct sourceTheory "pair" [m10, m107] (by decide +kernel),
    construct sourceTheory "pair" [m10, m108] (by decide +kernel),
    construct sourceTheory "pair" [m10, m109] (by decide +kernel),
    construct sourceTheory "pair" [m9, m110] (by decide +kernel),
    send sourceTheory m111,
    fresh sourceTheory 31,
    -- Responder_START_to_State1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("sidR", 31), ("sk_r", 19)],
        messages := [("I", m11), ("empty_psk", m2), ("encrypted_static", m77), ("encrypted_static_mac", m78), ("encrypted_timestamp", m88), ("encrypted_timestamp_mac", m89), ("i_unencrypted_ephemeral", m13), ("num_pk", m4), ("parsemacmac1_i", m99), ("parsemacmac2_i", m100), ("parsemsg1contentsparseheadermsg_type", m9), ("parsemsg1contentsparseheaderzero1", m10), ("parsemsg1contentsparseheaderzero2", m10), ("parsemsg1contentsparseheaderzero3", m10), ("pk_i", m26), ("sock", m3), ("src_addr", m5)] },
    fresh sourceTheory 34,
    -- Responder_State1_to_StateSendResponse
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("r_ephemeral_private", 34), ("sidR", 31), ("sk_r", 19)],
        messages := [("I", m11), ("const1", m9), ("const2", m22), ("const3", m112), ("empty", m14), ("empty_nonce", m10), ("empty_psk", m2), ("i_unencrypted_ephemeral", m13), ("label_mac1", m47), ("pk_i", m26), ("pk_r", m8), ("r_chaining_key", m82), ("r_running_hash", m114), ("sock", m3), ("src_addr", m5)] },
    publicName sourceTheory "2",
    observe sourceTheory m155,
    construct sourceTheory "snd" [m155] (by decide +kernel),
    construct sourceTheory "snd" [m154] (by decide +kernel),
    construct sourceTheory "snd" [m153] (by decide +kernel),
    construct sourceTheory "snd" [m152] (by decide +kernel),
    construct sourceTheory "fst" [m151] (by decide +kernel),
    construct sourceTheory "snd" [m151] (by decide +kernel),
    construct sourceTheory "snd" [m150] (by decide +kernel),
    construct sourceTheory "fst" [m149] (by decide +kernel),
    construct sourceTheory "snd" [m149] (by decide +kernel),
    construct sourceTheory "fst" [m148] (by decide +kernel),
    construct sourceTheory "snd" [m148] (by decide +kernel),
    construct sourceTheory "fst" [m147] (by decide +kernel),
    publicName sourceTheory "?mac2_r",
    construct sourceTheory "pair" [m180, m181] (by decide +kernel),
    construct sourceTheory "pair" [m172, m182] (by decide +kernel),
    construct sourceTheory "pair" [m117, m183] (by decide +kernel),
    construct sourceTheory "pair" [m11, m184] (by decide +kernel),
    construct sourceTheory "pair" [m115, m185] (by decide +kernel),
    construct sourceTheory "pair" [m10, m186] (by decide +kernel),
    construct sourceTheory "pair" [m10, m187] (by decide +kernel),
    construct sourceTheory "pair" [m10, m188] (by decide +kernel),
    construct sourceTheory "pair" [m22, m189] (by decide +kernel),
    send sourceTheory m190,
    -- Initiator_NoCookie_to_ComputeKeys
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("i_ephemeral_private", 25), ("sidI", 24), ("sk_i", 14)],
        messages := [("const0", m10), ("const1", m9), ("const2", m22), ("const3", m112), ("empty", m14), ("empty_nonce", m10), ("empty_psk", m2), ("i_chaining_key", m82), ("i_running_hash", m114), ("label_mac1", m47), ("mac1_r", m180), ("mac2_r", m181), ("msg_type", m22), ("pk_i", m26), ("pk_r", m8), ("r_encrypted_nothing", m172), ("r_receiver_index", m11), ("r_sender_index", m115), ("r_unencrypted_ephemeral", m117), ("sock", m1), ("src_addr", m0), ("zero1", m10), ("zero2", m10), ("zero3", m10)],
        publicNames := [("sending_key_counter", "$sending_key_counter")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Action_Initiator_NoCookie_to_ComputeKeys {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Action_Initiator_NoCookie_to_ComputeKeys" xs q) :
    (q = 83 ∧ xs = [cls m1.term, cls m25.term, cls m26.term, cls m8.term, cls m11.term, cls m0.term, cls m200.term, cls m202.term, cls m203.term, cls m115.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(83, [m1.term, m25.term, m26.term, m8.term, m11.term, m0.term, m200.term, m202.term, m203.term, m115.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) Wireguard.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) Wireguard.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro msg_x _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Wireguard.Equality.deep, Wireguard.Inequality.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_Equality
  · exact law_Inequality

theorem proof : Wireguard.end_reachable_initiator := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m1.term, m1.built, m25.term, m25.built, m26.term, m26.built, m8.term, m8.built, m11.term, m11.built, m0.term, m0.built, m205.term, m205.built, m207.term, m207.built, m203.term, m203.built, m115.term, m115.built, 83,
    ⟨(hasAction_sound (i := 82) (rep := rep) («as» := witness) (name := "Action_Initiator_NoCookie_to_ComputeKeys") (args := [m1.term, m25.term, m26.term, m8.term, m11.term, m0.term, m205.term, m207.term, m203.term, m115.term]) (by decide +kernel)), ⟨(fun eq => freshPowersDistinct _ _ _ (by decide) (Msg.cls_eq_iff.mpr eq)), (fun alternatives => alternatives.elim (by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred) (by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred))⟩⟩⟩

#tamarin_check_axioms proof

end Wireguard.end_reachable_initiator
