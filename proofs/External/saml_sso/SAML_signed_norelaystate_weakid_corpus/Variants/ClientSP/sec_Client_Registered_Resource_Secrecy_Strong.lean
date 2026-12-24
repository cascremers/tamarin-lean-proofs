import TamarinDyLean.ProtocolProofs.GroundSingle
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.TraceClientSP
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy_Strong
open Tamarin.Semantics GroundExecution
open SAML_signed_norelaystate_weakid_ClientSP

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := SAML_signed_norelaystate_weakid_ClientSP.deep

private def m0 : Value sourceTheory.sig := .pub "ResourceRequest"
private def m1 : Value sourceTheory.sig := .pub "$url.7"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "$url.8"
private def m4 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "$url.1"
private def m6 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "$url.2"
private def m8 : Value sourceTheory.sig := .app "pair" [m0, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "$url.3"
private def m10 : Value sourceTheory.sig := .app "pair" [m0, m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "$url.4"
private def m12 : Value sourceTheory.sig := .app "pair" [m0, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "$url.5"
private def m14 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
private def m15 : Value sourceTheory.sig := .pub "$Server.5"
private def m16 : Value sourceTheory.sig := .fresh 194
private def m17 : Value sourceTheory.sig := .app "https_request" [m15, m16, m2] (by decide)
private def m18 : Value sourceTheory.sig := .pub "$IdP.5"
private def m19 : Value sourceTheory.sig := .pub "AuthnRequest"
private def m20 : Value sourceTheory.sig := .fresh 205
private def m21 : Value sourceTheory.sig := .app "pair" [m15, m18] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m19, m22] (by decide)
private def m24 : Value sourceTheory.sig := .fresh 184
private def m25 : Value sourceTheory.sig := .app "sign" [m23, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m23, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m1, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m18, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "https_response" [m16, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "$Server.6"
private def m31 : Value sourceTheory.sig := .fresh 272
private def m32 : Value sourceTheory.sig := .app "https_request" [m30, m31, m4] (by decide)
private def m33 : Value sourceTheory.sig := .pub "$IdP.6"
private def m34 : Value sourceTheory.sig := .fresh 283
private def m35 : Value sourceTheory.sig := .app "pair" [m30, m33] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m19, m36] (by decide)
private def m38 : Value sourceTheory.sig := .fresh 262
private def m39 : Value sourceTheory.sig := .app "sign" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m37, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m3, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m33, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "https_response" [m31, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "$SP.1"
private def m45 : Value sourceTheory.sig := .pub "$Server.4"
private def m46 : Value sourceTheory.sig := .app "pair" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m34, m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 92
private def m49 : Value sourceTheory.sig := .app "pair" [m19, m47] (by decide)
private def m50 : Value sourceTheory.sig := .app "sign" [m49, m48] (by decide)
private def m51 : Value sourceTheory.sig := .pub "$url.6"
private def m52 : Value sourceTheory.sig := .app "pair" [m49, m50] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m51, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m45, m53] (by decide)
private def m55 : Value sourceTheory.sig := .fresh 135
private def m56 : Value sourceTheory.sig := .app "https_response" [m55, m54] (by decide)
private def m57 : Value sourceTheory.sig := .fresh 127
private def m58 : Value sourceTheory.sig := .app "https_request" [m45, m57, m54] (by decide)
private def m59 : Value sourceTheory.sig := .pub "PlsAuthAndConsent"
private def m60 : Value sourceTheory.sig := .fresh 338
private def m61 : Value sourceTheory.sig := .app "pair" [m45, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m44, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m59, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "https_response" [m57, m63] (by decide)
private def m65 : Value sourceTheory.sig := .fresh 113
private def m66 : Value sourceTheory.sig := .pub "IAuthAndConsent"
private def m67 : Value sourceTheory.sig := .fresh 15
private def m68 : Value sourceTheory.sig := .fresh 122
private def m69 : Value sourceTheory.sig := .app "pair" [m68, m60] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m45, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m44, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m67, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m66, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "https_request" [m45, m65, m73] (by decide)
private def m75 : Value sourceTheory.sig := .pub "Artifact"
private def m76 : Value sourceTheory.sig := .fresh 349
private def m77 : Value sourceTheory.sig := .app "pair" [m45, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m75, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m78, m51] (by decide)
private def m80 : Value sourceTheory.sig := .app "https_response" [m65, m79] (by decide)
private def m81 : Value sourceTheory.sig := .fresh 245
private def m82 : Value sourceTheory.sig := .app "https_request" [m44, m81, m79] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m44, m78] (by decide)
private def m84 : Value sourceTheory.sig := .pub "ArtifactResolve"
private def m85 : Value sourceTheory.sig := .app "pair" [m20, m83] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m84, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "sign" [m86, m48] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m86, m87] (by decide)
private def m89 : Value sourceTheory.sig := .fresh 88
private def m90 : Value sourceTheory.sig := .app "https_request" [m45, m89, m88] (by decide)
private def m91 : Value sourceTheory.sig := .pub "ArtifactResponse"
private def m92 : Value sourceTheory.sig := .pub "Response"
private def m93 : Value sourceTheory.sig := .fresh 109
private def m94 : Value sourceTheory.sig := .pub "Assertion"
private def m95 : Value sourceTheory.sig := .fresh 105
private def m96 : Value sourceTheory.sig := .pub "Subject"
private def m97 : Value sourceTheory.sig := .app "pair" [m67, m34] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m96, m97] (by decide)
private def m99 : Value sourceTheory.sig := .pub "Audience"
private def m100 : Value sourceTheory.sig := .app "pair" [m99, m44] (by decide)
private def m101 : Value sourceTheory.sig := .fresh 369
private def m102 : Value sourceTheory.sig := .app "pair" [m100, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m98, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m45, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m95, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m94, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m34, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m45, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m93, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m92, m109] (by decide)
private def m111 : Value sourceTheory.sig := .fresh 78
private def m112 : Value sourceTheory.sig := .app "sign" [m110, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m110, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m20, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m45, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m91, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "sign" [m116, m111] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m116, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "https_response" [m89, m118] (by decide)
private def m120 : Value sourceTheory.sig := .pub "$SP"
private def m121 : Value sourceTheory.sig := .fresh 429
private def m122 : Value sourceTheory.sig := .app "https_request" [m120, m121, m6] (by decide)
private def m123 : Value sourceTheory.sig := .pub "$IdP"
private def m124 : Value sourceTheory.sig := .fresh 287
private def m125 : Value sourceTheory.sig := .app "pair" [m120, m123] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m124, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m19, m126] (by decide)
private def m128 : Value sourceTheory.sig := .fresh 413
private def m129 : Value sourceTheory.sig := .app "sign" [m127, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m127, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m5, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m123, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "https_response" [m121, m132] (by decide)
private def m134 : Value sourceTheory.sig := .pub "$Server"
private def m135 : Value sourceTheory.sig := .fresh 483
private def m136 : Value sourceTheory.sig := .app "https_request" [m134, m135, m8] (by decide)
private def m137 : Value sourceTheory.sig := .pub "$IdP.1"
private def m138 : Value sourceTheory.sig := .fresh 494
private def m139 : Value sourceTheory.sig := .app "pair" [m134, m137] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m138, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m19, m140] (by decide)
private def m142 : Value sourceTheory.sig := .fresh 473
private def m143 : Value sourceTheory.sig := .app "sign" [m141, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m141, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m7, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m137, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "https_response" [m135, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m123, m138] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m75, m148] (by decide)
private def m150 : Value sourceTheory.sig := .pub "$url"
private def m151 : Value sourceTheory.sig := .app "pair" [m149, m150] (by decide)
private def m152 : Value sourceTheory.sig := .pub "$Server.1"
private def m153 : Value sourceTheory.sig := .fresh 559
private def m154 : Value sourceTheory.sig := .app "https_request" [m152, m153, m10] (by decide)
private def m155 : Value sourceTheory.sig := .pub "$IdP.2"
private def m156 : Value sourceTheory.sig := .fresh 570
private def m157 : Value sourceTheory.sig := .app "pair" [m152, m155] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m156, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m19, m158] (by decide)
private def m160 : Value sourceTheory.sig := .fresh 549
private def m161 : Value sourceTheory.sig := .app "sign" [m159, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m159, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m9, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m155, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "https_response" [m153, m164] (by decide)
private def m166 : Value sourceTheory.sig := .pub "$Server.2"
private def m167 : Value sourceTheory.sig := .fresh 633
private def m168 : Value sourceTheory.sig := .app "https_request" [m166, m167, m12] (by decide)
private def m169 : Value sourceTheory.sig := .fresh 654
private def m170 : Value sourceTheory.sig := .app "https_request" [m120, m169, m151] (by decide)
private def m171 : Value sourceTheory.sig := .fresh 423
private def m172 : Value sourceTheory.sig := .fresh 131
private def m173 : Value sourceTheory.sig := .app "pair" [m120, m149] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m172, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m84, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "sign" [m175, m128] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m175, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "https_request" [m123, m171, m177] (by decide)
private def m179 : Value sourceTheory.sig := .pub "$IdP.3"
private def m180 : Value sourceTheory.sig := .fresh 673
private def m181 : Value sourceTheory.sig := .app "pair" [m166, m179] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m180, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m19, m182] (by decide)
private def m184 : Value sourceTheory.sig := .fresh 623
private def m185 : Value sourceTheory.sig := .app "sign" [m183, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m183, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m11, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m179, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "https_response" [m167, m188] (by decide)
private def m190 : Value sourceTheory.sig := .pub "$Server.3"
private def m191 : Value sourceTheory.sig := .fresh 738
private def m192 : Value sourceTheory.sig := .app "https_request" [m190, m191, m14] (by decide)
private def m193 : Value sourceTheory.sig := .pub "$IdP.4"
private def m194 : Value sourceTheory.sig := .fresh 26
private def m195 : Value sourceTheory.sig := .app "pair" [m190, m193] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m194, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m19, m196] (by decide)
private def m198 : Value sourceTheory.sig := .fresh 726
private def m199 : Value sourceTheory.sig := .app "sign" [m197, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m197, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m13, m200] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m193, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "https_response" [m191, m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m67, m124] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m99, m120] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m96, m204] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m205, m194] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m206, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m123, m208] (by decide)
private def m210 : Value sourceTheory.sig := .app "pair" [m180, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m94, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m124, m211] (by decide)
private def m213 : Value sourceTheory.sig := .app "pair" [m123, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m156, m213] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m92, m214] (by decide)
private def m216 : Value sourceTheory.sig := .pub "?ResponseSignature"
private def m217 : Value sourceTheory.sig := .app "pair" [m215, m216] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m172, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "pair" [m123, m218] (by decide)
private def m220 : Value sourceTheory.sig := .fresh 65
private def m221 : Value sourceTheory.sig := .app "pair" [m91, m219] (by decide)
private def m222 : Value sourceTheory.sig := .app "sign" [m221, m220] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m221, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "https_response" [m171, m223] (by decide)
private def m225 : Value sourceTheory.sig := .fresh 435
private def m226 : Value sourceTheory.sig := .fresh 767
private def m227 : Value sourceTheory.sig := .app "pair" [m150, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m225, m227] (by decide)
private def m229 : Value sourceTheory.sig := .app "https_response" [m169, m228] (by decide)
private def m230 : Value sourceTheory.sig := .pub "$Agent.5"
private def m231 : Value sourceTheory.sig := .pub "$C"
private def m232 : Value sourceTheory.sig := .pub "$Agent.6"
private def m233 : Value sourceTheory.sig := .pub "$Agent.7"
private def m234 : Value sourceTheory.sig := .pub "$Client"
private def m235 : Value sourceTheory.sig := .pub "$Agent.1"
private def m236 : Value sourceTheory.sig := .pub "$Agent.2"
private def m237 : Value sourceTheory.sig := .pub "$Agent.3"
private def m238 : Value sourceTheory.sig := .pub "$Agent"
private def m239 : Value sourceTheory.sig := .pub "$Agent.4"
private def m240 : Value sourceTheory.sig := .pub "$C.7"
private def m241 : Value sourceTheory.sig := .pub "$C.9"
private def m242 : Value sourceTheory.sig := .pub "$SP1"
private def m243 : Value sourceTheory.sig := .pub "$C.10"
private def m244 : Value sourceTheory.sig := .pub "$C.11"
private def m245 : Value sourceTheory.sig := .pub "$C.2"
private def m246 : Value sourceTheory.sig := .pub "$C.3"
private def m247 : Value sourceTheory.sig := .pub "$C.4"
private def m248 : Value sourceTheory.sig := .pub "$C.5"
private def m249 : Value sourceTheory.sig := .pub "$C.6"
private def m250 : Value sourceTheory.sig := .fresh 140
private def m251 : Value sourceTheory.sig := .fresh 163
private def m252 : Value sourceTheory.sig := .pub "$url.9"
private def m253 : Value sourceTheory.sig := .fresh 210
private def m254 : Value sourceTheory.sig := .fresh 221
private def m255 : Value sourceTheory.sig := .fresh 292
private def m256 : Value sourceTheory.sig := .fresh 303
private def m257 : Value sourceTheory.sig := .fresh 377
private def m258 : Value sourceTheory.sig := .fresh 439
private def m259 : Value sourceTheory.sig := .fresh 389
private def m260 : Value sourceTheory.sig := .fresh 443
private def m261 : Value sourceTheory.sig := .fresh 499
private def m262 : Value sourceTheory.sig := .fresh 510
private def m263 : Value sourceTheory.sig := .fresh 575
private def m264 : Value sourceTheory.sig := .fresh 586
private def m265 : Value sourceTheory.sig := .fresh 678
private def m266 : Value sourceTheory.sig := .fresh 689
private def m267 : Value sourceTheory.sig := .fresh 31
private def m268 : Value sourceTheory.sig := .fresh 749

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "ResourceRequest",
    publicName sourceTheory "$url.7",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    publicName sourceTheory "$url.8",
    construct sourceTheory "pair" [m0, m3] (by decide +kernel),
    send sourceTheory m4,
    publicName sourceTheory "$url.1",
    construct sourceTheory "pair" [m0, m5] (by decide +kernel),
    send sourceTheory m6,
    publicName sourceTheory "$url.2",
    construct sourceTheory "pair" [m0, m7] (by decide +kernel),
    send sourceTheory m8,
    publicName sourceTheory "$url.3",
    construct sourceTheory "pair" [m0, m9] (by decide +kernel),
    send sourceTheory m10,
    publicName sourceTheory "$url.4",
    construct sourceTheory "pair" [m0, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "$url.5",
    construct sourceTheory "pair" [m0, m13] (by decide +kernel),
    send sourceTheory m14,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 15), ("ltk", 14)],
        publicNames := [("Agent", "$C")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C")] },
    fresh sourceTheory 26,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 26)] },
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 31), ("ltk", 30)],
        publicNames := [("Agent", "$C.7")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.7")] },
    fresh sourceTheory 42,
    fresh sourceTheory 43,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 43), ("ltk", 42)],
        publicNames := [("Agent", "$IdP.4")] },
    fresh sourceTheory 52,
    fresh sourceTheory 53,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 53), ("ltk", 52)],
        publicNames := [("Agent", "$Agent.5")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 52)],
        publicNames := [("Agent", "$Agent.5")] },
    fresh sourceTheory 65,
    fresh sourceTheory 66,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 66), ("ltk", 65)],
        publicNames := [("Agent", "$IdP")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 65)],
        publicNames := [("Agent", "$IdP")] },
    fresh sourceTheory 78,
    fresh sourceTheory 79,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 79), ("ltk", 78)],
        publicNames := [("Agent", "$Server.4")] },
    fresh sourceTheory 88,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 88)],
        publicNames := [("Client", "$Agent.5"), ("Server", "$Server.4")] },
    fresh sourceTheory 92,
    fresh sourceTheory 93,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 93), ("ltk", 92)],
        publicNames := [("Agent", "$SP.1")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 92)],
        publicNames := [("Agent", "$SP.1")] },
    fresh sourceTheory 105,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 105)] },
    fresh sourceTheory 109,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 109)] },
    fresh sourceTheory 113,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 113)],
        publicNames := [("Client", "$C"), ("Server", "$Server.4")] },
    -- Initialize_IdP
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        publicNames := [("IdP", "$Server.4")] },
    fresh sourceTheory 119,
    -- Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("clientID", 15), ("clientSecret", 119)],
        publicNames := [("C", "$C"), ("IdP", "$Server.4")] },
    fresh sourceTheory 122,
    -- Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("clientID", 15), ("clientSecret", 122)],
        publicNames := [("C", "$C"), ("IdP", "$Server.4")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$Server.4"), ("SP", "$SP.1")] },
    fresh sourceTheory 127,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 127)],
        publicNames := [("Client", "$C"), ("Server", "$Server.4")] },
    fresh sourceTheory 131,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 131)] },
    fresh sourceTheory 135,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 135)],
        publicNames := [("Client", "$C"), ("Server", "$SP.1")] },
    fresh sourceTheory 139,
    fresh sourceTheory 140,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 140), ("ltk", 139)],
        publicNames := [("Agent", "$C.9")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.9")] },
    fresh sourceTheory 151,
    fresh sourceTheory 152,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 152), ("ltk", 151)],
        publicNames := [("Agent", "$SP1")] },
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$SP1")] },
    fresh sourceTheory 163,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 140), ("res", 163)],
        publicNames := [("C", "$C.9"), ("SP", "$SP1"), ("url", "$url.9")] },
    fresh sourceTheory 167,
    -- Client_Resource_Request
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("client_session_id", 167), ("tls_session_id_C_SP", 135)],
        publicNames := [("C", "$C"), ("SP", "$SP.1"), ("SP1", "$SP1"), ("url", "$url.9")] },
    fresh sourceTheory 171,
    fresh sourceTheory 172,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 172), ("ltk", 171)],
        publicNames := [("Agent", "$Agent.6")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 171)],
        publicNames := [("Agent", "$Agent.6")] },
    fresh sourceTheory 184,
    fresh sourceTheory 185,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 185), ("ltk", 184)],
        publicNames := [("Agent", "$Server.5")] },
    fresh sourceTheory 194,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 194)],
        publicNames := [("Client", "$Agent.6"), ("Server", "$Server.5")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 194)],
        messages := [("message", m2)],
        publicNames := [("Agent", "$Agent.6"), ("Server", "$Server.5")] },
    observe sourceTheory m17,
    send sourceTheory m17,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server.5")] },
    fresh sourceTheory 205,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 205)] },
    fresh sourceTheory 209,
    fresh sourceTheory 210,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 210), ("ltk", 209)],
        publicNames := [("Agent", "$C.10")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.10")] },
    fresh sourceTheory 221,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 210), ("res", 221)],
        publicNames := [("C", "$C.10"), ("SP", "$Server.5"), ("url", "$url.7")] },
    fresh sourceTheory 225,
    fresh sourceTheory 226,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 226), ("ltk", 225)],
        publicNames := [("Agent", "$IdP.5")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.5"), ("SP", "$Server.5")] },
    fresh sourceTheory 237,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 205), ("ltkSP", 184), ("rs", 237), ("tls_session_id_C_SP", 194)],
        publicNames := [("IdP", "$IdP.5"), ("SP", "$Server.5"), ("url", "$url.7")] },
    observe sourceTheory m29,
    send sourceTheory m29,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 194)],
        messages := [("message", m28)] },
    fresh sourceTheory 245,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 245)],
        publicNames := [("Client", "$C"), ("Server", "$SP.1")] },
    fresh sourceTheory 249,
    fresh sourceTheory 250,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 250), ("ltk", 249)],
        publicNames := [("Agent", "$Agent.7")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 249)],
        publicNames := [("Agent", "$Agent.7")] },
    fresh sourceTheory 262,
    fresh sourceTheory 263,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 263), ("ltk", 262)],
        publicNames := [("Agent", "$Server.6")] },
    fresh sourceTheory 272,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 272)],
        publicNames := [("Client", "$Agent.7"), ("Server", "$Server.6")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 272)],
        messages := [("message", m4)],
        publicNames := [("Agent", "$Agent.7"), ("Server", "$Server.6")] },
    observe sourceTheory m32,
    send sourceTheory m32,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server.6")] },
    fresh sourceTheory 283,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 283)] },
    fresh sourceTheory 287,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 287)] },
    fresh sourceTheory 291,
    fresh sourceTheory 292,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 292), ("ltk", 291)],
        publicNames := [("Agent", "$C.11")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.11")] },
    fresh sourceTheory 303,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 292), ("res", 303)],
        publicNames := [("C", "$C.11"), ("SP", "$Server.6"), ("url", "$url.8")] },
    fresh sourceTheory 307,
    fresh sourceTheory 308,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 308), ("ltk", 307)],
        publicNames := [("Agent", "$IdP.6")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.6"), ("SP", "$Server.6")] },
    fresh sourceTheory 319,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 283), ("ltkSP", 262), ("rs", 319), ("tls_session_id_C_SP", 272)],
        publicNames := [("IdP", "$IdP.6"), ("SP", "$Server.6"), ("url", "$url.8")] },
    observe sourceTheory m43,
    send sourceTheory m43,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 272)],
        messages := [("message", m42)] },
    publicName sourceTheory "$Server.4",
    publicName sourceTheory "$url.6",
    publicName sourceTheory "AuthnRequest",
    observe sourceTheory m42,
    construct sourceTheory "snd" [m42] (by decide +kernel),
    construct sourceTheory "snd" [m41] (by decide +kernel),
    construct sourceTheory "fst" [m40] (by decide +kernel),
    construct sourceTheory "snd" [m37] (by decide +kernel),
    construct sourceTheory "fst" [m36] (by decide +kernel),
    publicName sourceTheory "$SP.1",
    construct sourceTheory "pair" [m44, m45] (by decide +kernel),
    construct sourceTheory "pair" [m34, m46] (by decide +kernel),
    construct sourceTheory "pair" [m19, m47] (by decide +kernel),
    observe sourceTheory m48,
    construct sourceTheory "sign" [m49, m48] (by decide +kernel),
    construct sourceTheory "pair" [m49, m50] (by decide +kernel),
    construct sourceTheory "pair" [m51, m52] (by decide +kernel),
    construct sourceTheory "pair" [m45, m53] (by decide +kernel),
    send sourceTheory m54,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("tls_session_id", 135)],
        messages := [("message", m54)],
        publicNames := [("Agent", "$SP.1")] },
    observe sourceTheory m56,
    send sourceTheory m56,
    -- Client_AuthnRequest_Redirect
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("client_session_id", 167), ("id_authnrequest", 283), ("ltkSP1", 92), ("tls_session_id_C_IdP", 127), ("tls_session_id_C_SP", 135)],
        publicNames := [("C", "$C"), ("IdP", "$Server.4"), ("IdP1", "$Server.4"), ("SP", "$SP.1"), ("SP1", "$SP.1"), ("url", "$url.6")] },
    observe sourceTheory m58,
    send sourceTheory m58,
    fresh sourceTheory 338,
    -- IdP_Receive_Authentication_Request
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("auth_session", 338), ("id_authnrequest", 283), ("ltkSP", 92), ("tls_session_id_C_IdP", 127)],
        publicNames := [("IdP", "$Server.4"), ("SP", "$SP.1"), ("url", "$url.6")] },
    observe sourceTheory m64,
    send sourceTheory m64,
    -- Client_Authentication_at_IdP
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
        fresh := [("auth_session", 338), ("clientID", 15), ("clientSecret", 122), ("client_session_id", 167), ("tls_session_id_C_IdP", 127), ("tls_session_id_C_IdP_1", 113)],
        publicNames := [("C", "$C"), ("IdP", "$Server.4"), ("SP", "$SP.1")] },
    observe sourceTheory m74,
    send sourceTheory m74,
    fresh sourceTheory 349,
    -- IdP_Client_Authentication
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("auth_session", 338), ("clientID", 15), ("clientSecret", 122), ("client_ID_TLS_C_IdP", 113), ("id_authnrequest", 283), ("messageHandle", 349)],
        publicNames := [("IdP", "$Server.4"), ("SP", "$SP.1"), ("url", "$url.6")] },
    observe sourceTheory m80,
    send sourceTheory m80,
    -- Client_Artifact_Redirect
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
        fresh := [("client_session_id", 167), ("messageHandle", 349), ("tls_session_id_C_IdP", 113), ("tls_session_id_C_SP", 245)],
        publicNames := [("Agent", "$Server.4"), ("C", "$C"), ("IdP", "$Server.4"), ("SP", "$SP.1"), ("url", "$url.6")] },
    observe sourceTheory m82,
    send sourceTheory m82,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("tls_session_id", 245)],
        messages := [("message", m79)],
        publicNames := [("Agent", "$SP.1")] },
    publicName sourceTheory "ArtifactResolve",
    observe sourceTheory m28,
    construct sourceTheory "snd" [m28] (by decide +kernel),
    construct sourceTheory "snd" [m27] (by decide +kernel),
    construct sourceTheory "fst" [m26] (by decide +kernel),
    construct sourceTheory "snd" [m23] (by decide +kernel),
    construct sourceTheory "fst" [m22] (by decide +kernel),
    publicName sourceTheory "Artifact",
    observe sourceTheory m79,
    construct sourceTheory "fst" [m79] (by decide +kernel),
    construct sourceTheory "snd" [m78] (by decide +kernel),
    construct sourceTheory "snd" [m77] (by decide +kernel),
    construct sourceTheory "pair" [m44, m78] (by decide +kernel),
    construct sourceTheory "pair" [m20, m83] (by decide +kernel),
    construct sourceTheory "pair" [m84, m85] (by decide +kernel),
    construct sourceTheory "sign" [m86, m48] (by decide +kernel),
    construct sourceTheory "pair" [m86, m87] (by decide +kernel),
    send sourceTheory m88,
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 88)],
        messages := [("message", m88)],
        publicNames := [("Agent", "$Agent.5"), ("Server", "$Server.4")] },
    observe sourceTheory m90,
    send sourceTheory m90,
    fresh sourceTheory 369,
    -- IdP_Artifact_Resolution
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("assertion_secret", 369), ("clientID", 15), ("clientSecret", 119), ("client_ID_TLS_SP_IdP", 88), ("id_artifactresolve", 205), ("id_assertion", 105), ("id_authnrequest", 283), ("id_response", 109), ("ltkIdP", 78), ("ltkSP", 92), ("messageHandle", 349)],
        publicNames := [("C", "$C.8"), ("IdP", "$Server.4"), ("SP", "$SP.1")] },
    observe sourceTheory m119,
    send sourceTheory m119,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 88)],
        messages := [("message", m118)] },
    fresh sourceTheory 376,
    fresh sourceTheory 377,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 377), ("ltk", 376)],
        publicNames := [("Agent", "$C.2")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.2")] },
    fresh sourceTheory 388,
    fresh sourceTheory 389,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 389), ("ltk", 388)],
        publicNames := [("Agent", "$C.3")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.3")] },
    fresh sourceTheory 400,
    fresh sourceTheory 401,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 401), ("ltk", 400)],
        publicNames := [("Agent", "$Client")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 400)],
        publicNames := [("Agent", "$Client")] },
    fresh sourceTheory 413,
    fresh sourceTheory 414,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 414), ("ltk", 413)],
        publicNames := [("Agent", "$SP")] },
    fresh sourceTheory 423,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 423)],
        publicNames := [("Client", "$SP"), ("Server", "$IdP")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    fresh sourceTheory 429,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 429)],
        publicNames := [("Client", "$Client"), ("Server", "$SP")] },
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$SP")] },
    fresh sourceTheory 435,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 15), ("res", 435)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("url", "$url")] },
    fresh sourceTheory 439,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 377), ("res", 439)],
        publicNames := [("C", "$C.2"), ("SP", "$SP"), ("url", "$url")] },
    fresh sourceTheory 443,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 389), ("res", 443)],
        publicNames := [("C", "$C.3"), ("SP", "$SP"), ("url", "$url.1")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 429)],
        messages := [("message", m6)],
        publicNames := [("Agent", "$Client"), ("Server", "$SP")] },
    observe sourceTheory m122,
    send sourceTheory m122,
    fresh sourceTheory 452,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 287), ("ltkSP", 413), ("rs", 452), ("tls_session_id_C_SP", 429)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url.1")] },
    observe sourceTheory m133,
    send sourceTheory m133,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 429)],
        messages := [("message", m132)] },
    fresh sourceTheory 460,
    fresh sourceTheory 461,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 461), ("ltk", 460)],
        publicNames := [("Agent", "$Agent.1")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 460)],
        publicNames := [("Agent", "$Agent.1")] },
    fresh sourceTheory 473,
    fresh sourceTheory 474,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 474), ("ltk", 473)],
        publicNames := [("Agent", "$Server")] },
    fresh sourceTheory 483,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 483)],
        publicNames := [("Client", "$Agent.1"), ("Server", "$Server")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 483)],
        messages := [("message", m8)],
        publicNames := [("Agent", "$Agent.1"), ("Server", "$Server")] },
    observe sourceTheory m136,
    send sourceTheory m136,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server")] },
    fresh sourceTheory 494,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 494)] },
    fresh sourceTheory 498,
    fresh sourceTheory 499,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 499), ("ltk", 498)],
        publicNames := [("Agent", "$C.4")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.4")] },
    fresh sourceTheory 510,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 499), ("res", 510)],
        publicNames := [("C", "$C.4"), ("SP", "$Server"), ("url", "$url.2")] },
    fresh sourceTheory 514,
    fresh sourceTheory 515,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 515), ("ltk", 514)],
        publicNames := [("Agent", "$IdP.1")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.1"), ("SP", "$Server")] },
    fresh sourceTheory 526,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 494), ("ltkSP", 473), ("rs", 526), ("tls_session_id_C_SP", 483)],
        publicNames := [("IdP", "$IdP.1"), ("SP", "$Server"), ("url", "$url.2")] },
    observe sourceTheory m147,
    send sourceTheory m147,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 483)],
        messages := [("message", m146)] },
    publicName sourceTheory "$IdP",
    observe sourceTheory m146,
    construct sourceTheory "snd" [m146] (by decide +kernel),
    construct sourceTheory "snd" [m145] (by decide +kernel),
    construct sourceTheory "fst" [m144] (by decide +kernel),
    construct sourceTheory "snd" [m141] (by decide +kernel),
    construct sourceTheory "fst" [m140] (by decide +kernel),
    construct sourceTheory "pair" [m123, m138] (by decide +kernel),
    construct sourceTheory "pair" [m75, m148] (by decide +kernel),
    publicName sourceTheory "$url",
    construct sourceTheory "pair" [m149, m150] (by decide +kernel),
    send sourceTheory m151,
    fresh sourceTheory 536,
    fresh sourceTheory 537,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 537), ("ltk", 536)],
        publicNames := [("Agent", "$Agent.2")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 536)],
        publicNames := [("Agent", "$Agent.2")] },
    fresh sourceTheory 549,
    fresh sourceTheory 550,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 550), ("ltk", 549)],
        publicNames := [("Agent", "$Server.1")] },
    fresh sourceTheory 559,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 559)],
        publicNames := [("Client", "$Agent.2"), ("Server", "$Server.1")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 559)],
        messages := [("message", m10)],
        publicNames := [("Agent", "$Agent.2"), ("Server", "$Server.1")] },
    observe sourceTheory m154,
    send sourceTheory m154,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server.1")] },
    fresh sourceTheory 570,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 570)] },
    fresh sourceTheory 574,
    fresh sourceTheory 575,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 575), ("ltk", 574)],
        publicNames := [("Agent", "$C.5")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.5")] },
    fresh sourceTheory 586,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 575), ("res", 586)],
        publicNames := [("C", "$C.5"), ("SP", "$Server.1"), ("url", "$url.3")] },
    fresh sourceTheory 590,
    fresh sourceTheory 591,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 591), ("ltk", 590)],
        publicNames := [("Agent", "$IdP.2")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.2"), ("SP", "$Server.1")] },
    fresh sourceTheory 602,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 570), ("ltkSP", 549), ("rs", 602), ("tls_session_id_C_SP", 559)],
        publicNames := [("IdP", "$IdP.2"), ("SP", "$Server.1"), ("url", "$url.3")] },
    observe sourceTheory m165,
    send sourceTheory m165,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 559)],
        messages := [("message", m164)] },
    fresh sourceTheory 610,
    fresh sourceTheory 611,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 611), ("ltk", 610)],
        publicNames := [("Agent", "$Agent.3")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 610)],
        publicNames := [("Agent", "$Agent.3")] },
    fresh sourceTheory 623,
    fresh sourceTheory 624,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 624), ("ltk", 623)],
        publicNames := [("Agent", "$Server.2")] },
    fresh sourceTheory 633,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 633)],
        publicNames := [("Client", "$Agent.3"), ("Server", "$Server.2")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 633)],
        messages := [("message", m12)],
        publicNames := [("Agent", "$Agent.3"), ("Server", "$Server.2")] },
    observe sourceTheory m168,
    send sourceTheory m168,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server.2")] },
    fresh sourceTheory 644,
    fresh sourceTheory 645,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 645), ("ltk", 644)],
        publicNames := [("Agent", "$Agent")] },
    fresh sourceTheory 654,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 654)],
        publicNames := [("Client", "$Agent"), ("Server", "$SP")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 644)],
        publicNames := [("Agent", "$Agent")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 654)],
        messages := [("message", m151)],
        publicNames := [("Agent", "$Agent"), ("Server", "$SP")] },
    observe sourceTheory m170,
    send sourceTheory m170,
    -- SP_Resource_Request_With_Artifact
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("client_ID_TLS_C_SP", 654), ("client_ID_TLS_SP_IdP", 423), ("id_artifactresolve", 131), ("id_authnrequest", 287), ("ltkSP", 413), ("messageHandle", 494)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m178,
    send sourceTheory m178,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("tls_session_id", 423)],
        messages := [("message", m177)],
        publicNames := [("Agent", "$IdP")] },
    fresh sourceTheory 673,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 673)] },
    fresh sourceTheory 677,
    fresh sourceTheory 678,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 678), ("ltk", 677)],
        publicNames := [("Agent", "$C.6")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.6")] },
    fresh sourceTheory 689,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 678), ("res", 689)],
        publicNames := [("C", "$C.6"), ("SP", "$Server.2"), ("url", "$url.4")] },
    fresh sourceTheory 693,
    fresh sourceTheory 694,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 694), ("ltk", 693)],
        publicNames := [("Agent", "$IdP.3")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.3"), ("SP", "$Server.2")] },
    fresh sourceTheory 705,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 673), ("ltkSP", 623), ("rs", 705), ("tls_session_id_C_SP", 633)],
        publicNames := [("IdP", "$IdP.3"), ("SP", "$Server.2"), ("url", "$url.4")] },
    observe sourceTheory m189,
    send sourceTheory m189,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 633)],
        messages := [("message", m188)] },
    fresh sourceTheory 713,
    fresh sourceTheory 714,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 714), ("ltk", 713)],
        publicNames := [("Agent", "$Agent.4")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 713)],
        publicNames := [("Agent", "$Agent.4")] },
    fresh sourceTheory 726,
    fresh sourceTheory 727,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 727), ("ltk", 726)],
        publicNames := [("Agent", "$Server.3")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP.4"), ("SP", "$Server.3")] },
    fresh sourceTheory 738,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 738)],
        publicNames := [("Client", "$Agent.4"), ("Server", "$Server.3")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 738)],
        messages := [("message", m14)],
        publicNames := [("Agent", "$Agent.4"), ("Server", "$Server.3")] },
    observe sourceTheory m192,
    send sourceTheory m192,
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$Server.3")] },
    fresh sourceTheory 749,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 31), ("res", 749)],
        publicNames := [("C", "$C.7"), ("SP", "$Server.3"), ("url", "$url.5")] },
    fresh sourceTheory 753,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 26), ("ltkSP", 726), ("rs", 753), ("tls_session_id_C_SP", 738)],
        publicNames := [("IdP", "$IdP.4"), ("SP", "$Server.3"), ("url", "$url.5")] },
    observe sourceTheory m203,
    send sourceTheory m203,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 738)],
        messages := [("message", m202)] },
    publicName sourceTheory "ArtifactResponse",
    observe sourceTheory m177,
    construct sourceTheory "fst" [m177] (by decide +kernel),
    construct sourceTheory "snd" [m175] (by decide +kernel),
    construct sourceTheory "fst" [m174] (by decide +kernel),
    publicName sourceTheory "Response",
    observe sourceTheory m164,
    construct sourceTheory "snd" [m164] (by decide +kernel),
    construct sourceTheory "snd" [m163] (by decide +kernel),
    construct sourceTheory "fst" [m162] (by decide +kernel),
    construct sourceTheory "snd" [m159] (by decide +kernel),
    construct sourceTheory "fst" [m158] (by decide +kernel),
    observe sourceTheory m132,
    construct sourceTheory "snd" [m132] (by decide +kernel),
    construct sourceTheory "snd" [m131] (by decide +kernel),
    construct sourceTheory "fst" [m130] (by decide +kernel),
    construct sourceTheory "snd" [m127] (by decide +kernel),
    construct sourceTheory "fst" [m126] (by decide +kernel),
    publicName sourceTheory "Assertion",
    observe sourceTheory m188,
    construct sourceTheory "snd" [m188] (by decide +kernel),
    construct sourceTheory "snd" [m187] (by decide +kernel),
    construct sourceTheory "fst" [m186] (by decide +kernel),
    construct sourceTheory "snd" [m183] (by decide +kernel),
    construct sourceTheory "fst" [m182] (by decide +kernel),
    publicName sourceTheory "Subject",
    observe sourceTheory m118,
    construct sourceTheory "fst" [m118] (by decide +kernel),
    construct sourceTheory "snd" [m116] (by decide +kernel),
    construct sourceTheory "snd" [m115] (by decide +kernel),
    construct sourceTheory "snd" [m114] (by decide +kernel),
    construct sourceTheory "fst" [m113] (by decide +kernel),
    construct sourceTheory "snd" [m110] (by decide +kernel),
    construct sourceTheory "snd" [m109] (by decide +kernel),
    construct sourceTheory "snd" [m108] (by decide +kernel),
    construct sourceTheory "snd" [m107] (by decide +kernel),
    construct sourceTheory "snd" [m106] (by decide +kernel),
    construct sourceTheory "snd" [m105] (by decide +kernel),
    construct sourceTheory "snd" [m104] (by decide +kernel),
    construct sourceTheory "fst" [m103] (by decide +kernel),
    construct sourceTheory "snd" [m98] (by decide +kernel),
    construct sourceTheory "fst" [m97] (by decide +kernel),
    construct sourceTheory "pair" [m67, m124] (by decide +kernel),
    construct sourceTheory "pair" [m96, m204] (by decide +kernel),
    publicName sourceTheory "Audience",
    publicName sourceTheory "$SP",
    construct sourceTheory "pair" [m99, m120] (by decide +kernel),
    observe sourceTheory m202,
    construct sourceTheory "snd" [m202] (by decide +kernel),
    construct sourceTheory "snd" [m201] (by decide +kernel),
    construct sourceTheory "fst" [m200] (by decide +kernel),
    construct sourceTheory "snd" [m197] (by decide +kernel),
    construct sourceTheory "fst" [m196] (by decide +kernel),
    construct sourceTheory "pair" [m205, m194] (by decide +kernel),
    construct sourceTheory "pair" [m206, m207] (by decide +kernel),
    construct sourceTheory "pair" [m123, m208] (by decide +kernel),
    construct sourceTheory "pair" [m180, m209] (by decide +kernel),
    construct sourceTheory "pair" [m94, m210] (by decide +kernel),
    construct sourceTheory "pair" [m124, m211] (by decide +kernel),
    construct sourceTheory "pair" [m123, m212] (by decide +kernel),
    construct sourceTheory "pair" [m156, m213] (by decide +kernel),
    construct sourceTheory "pair" [m92, m214] (by decide +kernel),
    publicName sourceTheory "?ResponseSignature",
    construct sourceTheory "pair" [m215, m216] (by decide +kernel),
    construct sourceTheory "pair" [m172, m217] (by decide +kernel),
    construct sourceTheory "pair" [m123, m218] (by decide +kernel),
    construct sourceTheory "pair" [m91, m219] (by decide +kernel),
    observe sourceTheory m220,
    construct sourceTheory "sign" [m221, m220] (by decide +kernel),
    construct sourceTheory "pair" [m221, m222] (by decide +kernel),
    send sourceTheory m223,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("tls_session_id", 423)],
        messages := [("message", m223)],
        publicNames := [("Agent", "$IdP")] },
    observe sourceTheory m224,
    send sourceTheory m224,
    fresh sourceTheory 767,
    -- SP_Artifact_Resolution
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("assertion_secret", 26), ("clientID", 15), ("client_ID_TLS_C_SP", 654), ("client_ID_TLS_SP_IdP", 423), ("id_artifactresolve", 131), ("id_assertion", 673), ("id_authnrequest", 287), ("id_response", 570), ("ltkIdP", 65), ("messageHandle", 494), ("res", 435), ("ts_res", 767)],
        messages := [("ResponseSignature", m216)],
        publicNames := [("C", "$C.1"), ("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m229,
    send sourceTheory m229,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 654)],
        messages := [("message", m228)] },
    observe sourceTheory m228,
    construct sourceTheory "fst" [m228] (by decide +kernel),
    send sourceTheory m225 ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Client_Starts_TLS {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Client_Starts_TLS" xs q) :
    (q = 48 ∧ xs = [cls m230.term, cls m45.term, cls m89.term]) ∨
    (q = 58 ∧ xs = [cls m231.term, cls m45.term, cls m65.term]) ∨
    (q = 66 ∧ xs = [cls m231.term, cls m45.term, cls m57.term]) ∨
    (q = 70 ∧ xs = [cls m231.term, cls m44.term, cls m55.term]) ∨
    (q = 91 ∧ xs = [cls m232.term, cls m15.term, cls m16.term]) ∨
    (q = 114 ∧ xs = [cls m231.term, cls m44.term, cls m81.term]) ∨
    (q = 123 ∧ xs = [cls m233.term, cls m30.term, cls m31.term]) ∨
    (q = 229 ∧ xs = [cls m120.term, cls m123.term, cls m171.term]) ∨
    (q = 232 ∧ xs = [cls m234.term, cls m120.term, cls m121.term]) ∨
    (q = 256 ∧ xs = [cls m235.term, cls m134.term, cls m135.term]) ∨
    (q = 298 ∧ xs = [cls m236.term, cls m152.term, cls m153.term]) ∨
    (q = 328 ∧ xs = [cls m237.term, cls m166.term, cls m167.term]) ∨
    (q = 337 ∧ xs = [cls m238.term, cls m120.term, cls m169.term]) ∨
    (q = 372 ∧ xs = [cls m239.term, cls m190.term, cls m191.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(48, [m230.term, m45.term, m89.term]), (58, [m231.term, m45.term, m65.term]), (66, [m231.term, m45.term, m57.term]), (70, [m231.term, m44.term, m55.term]), (91, [m232.term, m15.term, m16.term]), (114, [m231.term, m44.term, m81.term]), (123, [m233.term, m30.term, m31.term]), (229, [m120.term, m123.term, m171.term]), (232, [m234.term, m120.term, m121.term]), (256, [m235.term, m134.term, m135.term]), (298, [m236.term, m152.term, m153.term]), (328, [m237.term, m166.term, m167.term]), (337, [m238.term, m120.term, m169.term]), (372, [m239.term, m190.term, m191.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))

private theorem possibilities_Compromise_Agent {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compromise_Agent" xs q) :
    (q = 39 ∧ xs = [cls m230.term]) ∨
    (q = 43 ∧ xs = [cls m123.term]) ∨
    (q = 52 ∧ xs = [cls m44.term]) ∨
    (q = 86 ∧ xs = [cls m232.term]) ∨
    (q = 118 ∧ xs = [cls m233.term]) ∨
    (q = 224 ∧ xs = [cls m234.term]) ∨
    (q = 251 ∧ xs = [cls m235.term]) ∨
    (q = 293 ∧ xs = [cls m236.term]) ∨
    (q = 323 ∧ xs = [cls m237.term]) ∨
    (q = 338 ∧ xs = [cls m238.term]) ∨
    (q = 366 ∧ xs = [cls m239.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(39, [m230.term]), (43, [m123.term]), (52, [m44.term]), (86, [m232.term]), (118, [m233.term]), (224, [m234.term]), (251, [m235.term]), (293, [m236.term]), (323, [m237.term]), (338, [m238.term]), (366, [m239.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))

private theorem possibilities_Initialize_Agent {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_Agent" xs q) :
    (q = 25 ∧ xs = [cls m231.term]) ∨
    (q = 31 ∧ xs = [cls m240.term]) ∨
    (q = 35 ∧ xs = [cls m193.term]) ∨
    (q = 38 ∧ xs = [cls m230.term]) ∨
    (q = 42 ∧ xs = [cls m123.term]) ∨
    (q = 46 ∧ xs = [cls m45.term]) ∨
    (q = 51 ∧ xs = [cls m44.term]) ∨
    (q = 73 ∧ xs = [cls m241.term]) ∨
    (q = 77 ∧ xs = [cls m242.term]) ∨
    (q = 85 ∧ xs = [cls m232.term]) ∨
    (q = 89 ∧ xs = [cls m15.term]) ∨
    (q = 100 ∧ xs = [cls m243.term]) ∨
    (q = 106 ∧ xs = [cls m18.term]) ∨
    (q = 117 ∧ xs = [cls m233.term]) ∨
    (q = 121 ∧ xs = [cls m30.term]) ∨
    (q = 134 ∧ xs = [cls m244.term]) ∨
    (q = 140 ∧ xs = [cls m33.term]) ∨
    (q = 215 ∧ xs = [cls m245.term]) ∨
    (q = 219 ∧ xs = [cls m246.term]) ∨
    (q = 223 ∧ xs = [cls m234.term]) ∨
    (q = 227 ∧ xs = [cls m120.term]) ∨
    (q = 250 ∧ xs = [cls m235.term]) ∨
    (q = 254 ∧ xs = [cls m134.term]) ∨
    (q = 265 ∧ xs = [cls m247.term]) ∨
    (q = 271 ∧ xs = [cls m137.term]) ∨
    (q = 292 ∧ xs = [cls m236.term]) ∨
    (q = 296 ∧ xs = [cls m152.term]) ∨
    (q = 307 ∧ xs = [cls m248.term]) ∨
    (q = 313 ∧ xs = [cls m155.term]) ∨
    (q = 322 ∧ xs = [cls m237.term]) ∨
    (q = 326 ∧ xs = [cls m166.term]) ∨
    (q = 335 ∧ xs = [cls m238.term]) ∨
    (q = 350 ∧ xs = [cls m249.term]) ∨
    (q = 356 ∧ xs = [cls m179.term]) ∨
    (q = 365 ∧ xs = [cls m239.term]) ∨
    (q = 369 ∧ xs = [cls m190.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m231.term]), (31, [m240.term]), (35, [m193.term]), (38, [m230.term]), (42, [m123.term]), (46, [m45.term]), (51, [m44.term]), (73, [m241.term]), (77, [m242.term]), (85, [m232.term]), (89, [m15.term]), (100, [m243.term]), (106, [m18.term]), (117, [m233.term]), (121, [m30.term]), (134, [m244.term]), (140, [m33.term]), (215, [m245.term]), (219, [m246.term]), (223, [m234.term]), (227, [m120.term]), (250, [m235.term]), (254, [m134.term]), (265, [m247.term]), (271, [m137.term]), (292, [m236.term]), (296, [m152.term]), (307, [m248.term]), (313, [m155.term]), (322, [m237.term]), (326, [m166.term]), (335, [m238.term]), (350, [m249.term]), (356, [m179.term]), (365, [m239.term]), (369, [m190.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))

private theorem possibilities_K {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "K" xs q) :
    (q = 4 ∧ xs = [cls m2.term]) ∨
    (q = 7 ∧ xs = [cls m4.term]) ∨
    (q = 10 ∧ xs = [cls m6.term]) ∨
    (q = 13 ∧ xs = [cls m8.term]) ∨
    (q = 16 ∧ xs = [cls m10.term]) ∨
    (q = 19 ∧ xs = [cls m12.term]) ∨
    (q = 22 ∧ xs = [cls m14.term]) ∨
    (q = 94 ∧ xs = [cls m17.term]) ∨
    (q = 111 ∧ xs = [cls m29.term]) ∨
    (q = 126 ∧ xs = [cls m32.term]) ∨
    (q = 145 ∧ xs = [cls m43.term]) ∨
    (q = 165 ∧ xs = [cls m54.term]) ∨
    (q = 168 ∧ xs = [cls m56.term]) ∨
    (q = 171 ∧ xs = [cls m58.term]) ∨
    (q = 175 ∧ xs = [cls m64.term]) ∨
    (q = 178 ∧ xs = [cls m74.term]) ∨
    (q = 182 ∧ xs = [cls m80.term]) ∨
    (q = 185 ∧ xs = [cls m82.term]) ∨
    (q = 204 ∧ xs = [cls m88.term]) ∨
    (q = 207 ∧ xs = [cls m90.term]) ∨
    (q = 211 ∧ xs = [cls m119.term]) ∨
    (q = 242 ∧ xs = [cls m122.term]) ∨
    (q = 246 ∧ xs = [cls m133.term]) ∨
    (q = 259 ∧ xs = [cls m136.term]) ∨
    (q = 276 ∧ xs = [cls m147.term]) ∨
    (q = 289 ∧ xs = [cls m151.term]) ∨
    (q = 301 ∧ xs = [cls m154.term]) ∨
    (q = 318 ∧ xs = [cls m165.term]) ∨
    (q = 331 ∧ xs = [cls m168.term]) ∨
    (q = 341 ∧ xs = [cls m170.term]) ∨
    (q = 344 ∧ xs = [cls m178.term]) ∨
    (q = 361 ∧ xs = [cls m189.term]) ∨
    (q = 375 ∧ xs = [cls m192.term]) ∨
    (q = 382 ∧ xs = [cls m203.term]) ∨
    (q = 454 ∧ xs = [cls m223.term]) ∨
    (q = 457 ∧ xs = [cls m224.term]) ∨
    (q = 461 ∧ xs = [cls m229.term]) ∨
    (q = 465 ∧ xs = [cls m225.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m2.term]), (7, [m4.term]), (10, [m6.term]), (13, [m8.term]), (16, [m10.term]), (19, [m12.term]), (22, [m14.term]), (94, [m17.term]), (111, [m29.term]), (126, [m32.term]), (145, [m43.term]), (165, [m54.term]), (168, [m56.term]), (171, [m58.term]), (175, [m64.term]), (178, [m74.term]), (182, [m80.term]), (185, [m82.term]), (204, [m88.term]), (207, [m90.term]), (211, [m119.term]), (242, [m122.term]), (246, [m133.term]), (259, [m136.term]), (276, [m147.term]), (289, [m151.term]), (301, [m154.term]), (318, [m165.term]), (331, [m168.term]), (341, [m170.term]), (344, [m178.term]), (361, [m189.term]), (375, [m192.term]), (382, [m203.term]), (454, [m223.term]), (457, [m224.term]), (461, [m229.term]), (465, [m225.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))

private theorem possibilities_Register_Resource_at_SP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Register_Resource_at_SP" xs q) :
    (q = 80 ∧ xs = [cls m241.term, cls m242.term, cls m250.term, cls m251.term, cls m252.term]) ∨
    (q = 103 ∧ xs = [cls m243.term, cls m15.term, cls m253.term, cls m254.term, cls m1.term]) ∨
    (q = 137 ∧ xs = [cls m244.term, cls m30.term, cls m255.term, cls m256.term, cls m3.term]) ∨
    (q = 235 ∧ xs = [cls m231.term, cls m120.term, cls m67.term, cls m225.term, cls m150.term]) ∨
    (q = 237 ∧ xs = [cls m245.term, cls m120.term, cls m257.term, cls m258.term, cls m150.term]) ∨
    (q = 239 ∧ xs = [cls m246.term, cls m120.term, cls m259.term, cls m260.term, cls m5.term]) ∨
    (q = 268 ∧ xs = [cls m247.term, cls m134.term, cls m261.term, cls m262.term, cls m7.term]) ∨
    (q = 310 ∧ xs = [cls m248.term, cls m152.term, cls m263.term, cls m264.term, cls m9.term]) ∨
    (q = 353 ∧ xs = [cls m249.term, cls m166.term, cls m265.term, cls m266.term, cls m11.term]) ∨
    (q = 378 ∧ xs = [cls m240.term, cls m190.term, cls m267.term, cls m268.term, cls m13.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(80, [m241.term, m242.term, m250.term, m251.term, m252.term]), (103, [m243.term, m15.term, m253.term, m254.term, m1.term]), (137, [m244.term, m30.term, m255.term, m256.term, m3.term]), (235, [m231.term, m120.term, m67.term, m225.term, m150.term]), (237, [m245.term, m120.term, m257.term, m258.term, m150.term]), (239, [m246.term, m120.term, m259.term, m260.term, m5.term]), (268, [m247.term, m134.term, m261.term, m262.term, m7.term]), (310, [m248.term, m152.term, m263.term, m264.term, m9.term]), (353, [m249.term, m166.term, m265.term, m266.term, m11.term]), (378, [m240.term, m190.term, m267.term, m268.term, m13.term])] at hr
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

private theorem rowsA_Client_Starts_TLS {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Client_Starts_TLS" [a0, a1, a2] q) :
    (q = 48 ∧ a0 = cls m230.term ∧ a1 = cls m45.term ∧ a2 = cls m89.term) ∨
    (q = 58 ∧ a0 = cls m231.term ∧ a1 = cls m45.term ∧ a2 = cls m65.term) ∨
    (q = 66 ∧ a0 = cls m231.term ∧ a1 = cls m45.term ∧ a2 = cls m57.term) ∨
    (q = 70 ∧ a0 = cls m231.term ∧ a1 = cls m44.term ∧ a2 = cls m55.term) ∨
    (q = 91 ∧ a0 = cls m232.term ∧ a1 = cls m15.term ∧ a2 = cls m16.term) ∨
    (q = 114 ∧ a0 = cls m231.term ∧ a1 = cls m44.term ∧ a2 = cls m81.term) ∨
    (q = 123 ∧ a0 = cls m233.term ∧ a1 = cls m30.term ∧ a2 = cls m31.term) ∨
    (q = 229 ∧ a0 = cls m120.term ∧ a1 = cls m123.term ∧ a2 = cls m171.term) ∨
    (q = 232 ∧ a0 = cls m234.term ∧ a1 = cls m120.term ∧ a2 = cls m121.term) ∨
    (q = 256 ∧ a0 = cls m235.term ∧ a1 = cls m134.term ∧ a2 = cls m135.term) ∨
    (q = 298 ∧ a0 = cls m236.term ∧ a1 = cls m152.term ∧ a2 = cls m153.term) ∨
    (q = 328 ∧ a0 = cls m237.term ∧ a1 = cls m166.term ∧ a2 = cls m167.term) ∨
    (q = 337 ∧ a0 = cls m238.term ∧ a1 = cls m120.term ∧ a2 = cls m169.term) ∨
    (q = 372 ∧ a0 = cls m239.term ∧ a1 = cls m190.term ∧ a2 = cls m191.term) := by
  rcases possibilities_Client_Starts_TLS h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1, e2⟩)))))))))))))

private theorem rowsA_Compromise_Agent {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Compromise_Agent" [a0] q) :
    (q = 39 ∧ a0 = cls m230.term) ∨
    (q = 43 ∧ a0 = cls m123.term) ∨
    (q = 52 ∧ a0 = cls m44.term) ∨
    (q = 86 ∧ a0 = cls m232.term) ∨
    (q = 118 ∧ a0 = cls m233.term) ∨
    (q = 224 ∧ a0 = cls m234.term) ∨
    (q = 251 ∧ a0 = cls m235.term) ∨
    (q = 293 ∧ a0 = cls m236.term) ∨
    (q = 323 ∧ a0 = cls m237.term) ∨
    (q = 338 ∧ a0 = cls m238.term) ∨
    (q = 366 ∧ a0 = cls m239.term) := by
  rcases possibilities_Compromise_Agent h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))))))))

private theorem rowsA_Initialize_Agent {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Initialize_Agent" [a0] q) :
    (q = 25 ∧ a0 = cls m231.term) ∨
    (q = 31 ∧ a0 = cls m240.term) ∨
    (q = 35 ∧ a0 = cls m193.term) ∨
    (q = 38 ∧ a0 = cls m230.term) ∨
    (q = 42 ∧ a0 = cls m123.term) ∨
    (q = 46 ∧ a0 = cls m45.term) ∨
    (q = 51 ∧ a0 = cls m44.term) ∨
    (q = 73 ∧ a0 = cls m241.term) ∨
    (q = 77 ∧ a0 = cls m242.term) ∨
    (q = 85 ∧ a0 = cls m232.term) ∨
    (q = 89 ∧ a0 = cls m15.term) ∨
    (q = 100 ∧ a0 = cls m243.term) ∨
    (q = 106 ∧ a0 = cls m18.term) ∨
    (q = 117 ∧ a0 = cls m233.term) ∨
    (q = 121 ∧ a0 = cls m30.term) ∨
    (q = 134 ∧ a0 = cls m244.term) ∨
    (q = 140 ∧ a0 = cls m33.term) ∨
    (q = 215 ∧ a0 = cls m245.term) ∨
    (q = 219 ∧ a0 = cls m246.term) ∨
    (q = 223 ∧ a0 = cls m234.term) ∨
    (q = 227 ∧ a0 = cls m120.term) ∨
    (q = 250 ∧ a0 = cls m235.term) ∨
    (q = 254 ∧ a0 = cls m134.term) ∨
    (q = 265 ∧ a0 = cls m247.term) ∨
    (q = 271 ∧ a0 = cls m137.term) ∨
    (q = 292 ∧ a0 = cls m236.term) ∨
    (q = 296 ∧ a0 = cls m152.term) ∨
    (q = 307 ∧ a0 = cls m248.term) ∨
    (q = 313 ∧ a0 = cls m155.term) ∨
    (q = 322 ∧ a0 = cls m237.term) ∨
    (q = 326 ∧ a0 = cls m166.term) ∨
    (q = 335 ∧ a0 = cls m238.term) ∨
    (q = 350 ∧ a0 = cls m249.term) ∨
    (q = 356 ∧ a0 = cls m179.term) ∨
    (q = 365 ∧ a0 = cls m239.term) ∨
    (q = 369 ∧ a0 = cls m190.term) := by
  rcases possibilities_Initialize_Agent h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))))))))))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))))))))))))))))))))))))))))))))

private theorem law_Agent_Initializes_Once : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_ClientSP.Agent_Initializes_Once.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Agent" [cls msg_A] time_i) ∧ (observed "Initialize_Agent" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro x_0 _ t_1 t_2
  rintro ⟨h_3, h_4⟩
  rcases rowsA_Initialize_Agent h_3 with ⟨rfl, e_5⟩ | ⟨rfl, e_42⟩ | ⟨rfl, e_79⟩ | ⟨rfl, e_116⟩ | ⟨rfl, e_153⟩ | ⟨rfl, e_190⟩ | ⟨rfl, e_227⟩ | ⟨rfl, e_264⟩ | ⟨rfl, e_301⟩ | ⟨rfl, e_338⟩ | ⟨rfl, e_375⟩ | ⟨rfl, e_412⟩ | ⟨rfl, e_449⟩ | ⟨rfl, e_486⟩ | ⟨rfl, e_523⟩ | ⟨rfl, e_560⟩ | ⟨rfl, e_597⟩ | ⟨rfl, e_634⟩ | ⟨rfl, e_671⟩ | ⟨rfl, e_708⟩ | ⟨rfl, e_745⟩ | ⟨rfl, e_782⟩ | ⟨rfl, e_819⟩ | ⟨rfl, e_856⟩ | ⟨rfl, e_893⟩ | ⟨rfl, e_930⟩ | ⟨rfl, e_967⟩ | ⟨rfl, e_1004⟩ | ⟨rfl, e_1041⟩ | ⟨rfl, e_1078⟩ | ⟨rfl, e_1115⟩ | ⟨rfl, e_1152⟩ | ⟨rfl, e_1189⟩ | ⟨rfl, e_1226⟩ | ⟨rfl, e_1263⟩ | ⟨rfl, e_1300⟩
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_6⟩ | ⟨rfl, e_7⟩ | ⟨rfl, e_8⟩ | ⟨rfl, e_9⟩ | ⟨rfl, e_10⟩ | ⟨rfl, e_11⟩ | ⟨rfl, e_12⟩ | ⟨rfl, e_13⟩ | ⟨rfl, e_14⟩ | ⟨rfl, e_15⟩ | ⟨rfl, e_16⟩ | ⟨rfl, e_17⟩ | ⟨rfl, e_18⟩ | ⟨rfl, e_19⟩ | ⟨rfl, e_20⟩ | ⟨rfl, e_21⟩ | ⟨rfl, e_22⟩ | ⟨rfl, e_23⟩ | ⟨rfl, e_24⟩ | ⟨rfl, e_25⟩ | ⟨rfl, e_26⟩ | ⟨rfl, e_27⟩ | ⟨rfl, e_28⟩ | ⟨rfl, e_29⟩ | ⟨rfl, e_30⟩ | ⟨rfl, e_31⟩ | ⟨rfl, e_32⟩ | ⟨rfl, e_33⟩ | ⟨rfl, e_34⟩ | ⟨rfl, e_35⟩ | ⟨rfl, e_36⟩ | ⟨rfl, e_37⟩ | ⟨rfl, e_38⟩ | ⟨rfl, e_39⟩ | ⟨rfl, e_40⟩ | ⟨rfl, e_41⟩
    · decide
    · exact absurd (e_5.symm.trans e_7) (distinctMessages m231.term m240.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_8) (distinctMessages m231.term m193.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_9) (distinctMessages m231.term m230.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_10) (distinctMessages m231.term m123.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_11) (distinctMessages m231.term m45.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_12) (distinctMessages m231.term m44.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_13) (distinctMessages m231.term m241.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_14) (distinctMessages m231.term m242.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_15) (distinctMessages m231.term m232.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_16) (distinctMessages m231.term m15.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_17) (distinctMessages m231.term m243.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_18) (distinctMessages m231.term m18.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_19) (distinctMessages m231.term m233.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_20) (distinctMessages m231.term m30.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_21) (distinctMessages m231.term m244.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_22) (distinctMessages m231.term m33.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_23) (distinctMessages m231.term m245.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_24) (distinctMessages m231.term m246.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_25) (distinctMessages m231.term m234.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_26) (distinctMessages m231.term m120.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_27) (distinctMessages m231.term m235.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_28) (distinctMessages m231.term m134.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_29) (distinctMessages m231.term m247.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_30) (distinctMessages m231.term m137.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_31) (distinctMessages m231.term m236.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_32) (distinctMessages m231.term m152.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_33) (distinctMessages m231.term m248.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_34) (distinctMessages m231.term m155.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_35) (distinctMessages m231.term m237.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_36) (distinctMessages m231.term m166.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_37) (distinctMessages m231.term m238.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_38) (distinctMessages m231.term m249.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_39) (distinctMessages m231.term m179.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_40) (distinctMessages m231.term m239.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_41) (distinctMessages m231.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩ | ⟨rfl, e_46⟩ | ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩ | ⟨rfl, e_52⟩ | ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩ | ⟨rfl, e_58⟩ | ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩ | ⟨rfl, e_64⟩ | ⟨rfl, e_65⟩ | ⟨rfl, e_66⟩ | ⟨rfl, e_67⟩ | ⟨rfl, e_68⟩ | ⟨rfl, e_69⟩ | ⟨rfl, e_70⟩ | ⟨rfl, e_71⟩ | ⟨rfl, e_72⟩ | ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩ | ⟨rfl, e_76⟩ | ⟨rfl, e_77⟩ | ⟨rfl, e_78⟩
    · exact absurd (e_42.symm.trans e_43) (distinctMessages m240.term m231.term (by decide +kernel))
    · decide
    · exact absurd (e_42.symm.trans e_45) (distinctMessages m240.term m193.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_46) (distinctMessages m240.term m230.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_47) (distinctMessages m240.term m123.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_48) (distinctMessages m240.term m45.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_49) (distinctMessages m240.term m44.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_50) (distinctMessages m240.term m241.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_51) (distinctMessages m240.term m242.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_52) (distinctMessages m240.term m232.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_53) (distinctMessages m240.term m15.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_54) (distinctMessages m240.term m243.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_55) (distinctMessages m240.term m18.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_56) (distinctMessages m240.term m233.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_57) (distinctMessages m240.term m30.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_58) (distinctMessages m240.term m244.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_59) (distinctMessages m240.term m33.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_60) (distinctMessages m240.term m245.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_61) (distinctMessages m240.term m246.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_62) (distinctMessages m240.term m234.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_63) (distinctMessages m240.term m120.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_64) (distinctMessages m240.term m235.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_65) (distinctMessages m240.term m134.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_66) (distinctMessages m240.term m247.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_67) (distinctMessages m240.term m137.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_68) (distinctMessages m240.term m236.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_69) (distinctMessages m240.term m152.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_70) (distinctMessages m240.term m248.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_71) (distinctMessages m240.term m155.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_72) (distinctMessages m240.term m237.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_73) (distinctMessages m240.term m166.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_74) (distinctMessages m240.term m238.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_75) (distinctMessages m240.term m249.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_76) (distinctMessages m240.term m179.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_77) (distinctMessages m240.term m239.term (by decide +kernel))
    · exact absurd (e_42.symm.trans e_78) (distinctMessages m240.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_80⟩ | ⟨rfl, e_81⟩ | ⟨rfl, e_82⟩ | ⟨rfl, e_83⟩ | ⟨rfl, e_84⟩ | ⟨rfl, e_85⟩ | ⟨rfl, e_86⟩ | ⟨rfl, e_87⟩ | ⟨rfl, e_88⟩ | ⟨rfl, e_89⟩ | ⟨rfl, e_90⟩ | ⟨rfl, e_91⟩ | ⟨rfl, e_92⟩ | ⟨rfl, e_93⟩ | ⟨rfl, e_94⟩ | ⟨rfl, e_95⟩ | ⟨rfl, e_96⟩ | ⟨rfl, e_97⟩ | ⟨rfl, e_98⟩ | ⟨rfl, e_99⟩ | ⟨rfl, e_100⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_102⟩ | ⟨rfl, e_103⟩ | ⟨rfl, e_104⟩ | ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩ | ⟨rfl, e_112⟩ | ⟨rfl, e_113⟩ | ⟨rfl, e_114⟩ | ⟨rfl, e_115⟩
    · exact absurd (e_79.symm.trans e_80) (distinctMessages m193.term m231.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_81) (distinctMessages m193.term m240.term (by decide +kernel))
    · decide
    · exact absurd (e_79.symm.trans e_83) (distinctMessages m193.term m230.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_84) (distinctMessages m193.term m123.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_85) (distinctMessages m193.term m45.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_86) (distinctMessages m193.term m44.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_87) (distinctMessages m193.term m241.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_88) (distinctMessages m193.term m242.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_89) (distinctMessages m193.term m232.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_90) (distinctMessages m193.term m15.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_91) (distinctMessages m193.term m243.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_92) (distinctMessages m193.term m18.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_93) (distinctMessages m193.term m233.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_94) (distinctMessages m193.term m30.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_95) (distinctMessages m193.term m244.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_96) (distinctMessages m193.term m33.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_97) (distinctMessages m193.term m245.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_98) (distinctMessages m193.term m246.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_99) (distinctMessages m193.term m234.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_100) (distinctMessages m193.term m120.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_101) (distinctMessages m193.term m235.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_102) (distinctMessages m193.term m134.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_103) (distinctMessages m193.term m247.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_104) (distinctMessages m193.term m137.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_105) (distinctMessages m193.term m236.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_106) (distinctMessages m193.term m152.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_107) (distinctMessages m193.term m248.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_108) (distinctMessages m193.term m155.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_109) (distinctMessages m193.term m237.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_110) (distinctMessages m193.term m166.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_111) (distinctMessages m193.term m238.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_112) (distinctMessages m193.term m249.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_113) (distinctMessages m193.term m179.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_114) (distinctMessages m193.term m239.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_115) (distinctMessages m193.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩ | ⟨rfl, e_125⟩ | ⟨rfl, e_126⟩ | ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_136⟩ | ⟨rfl, e_137⟩ | ⟨rfl, e_138⟩ | ⟨rfl, e_139⟩ | ⟨rfl, e_140⟩ | ⟨rfl, e_141⟩ | ⟨rfl, e_142⟩ | ⟨rfl, e_143⟩ | ⟨rfl, e_144⟩ | ⟨rfl, e_145⟩ | ⟨rfl, e_146⟩ | ⟨rfl, e_147⟩ | ⟨rfl, e_148⟩ | ⟨rfl, e_149⟩ | ⟨rfl, e_150⟩ | ⟨rfl, e_151⟩ | ⟨rfl, e_152⟩
    · exact absurd (e_116.symm.trans e_117) (distinctMessages m230.term m231.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_118) (distinctMessages m230.term m240.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_119) (distinctMessages m230.term m193.term (by decide +kernel))
    · decide
    · exact absurd (e_116.symm.trans e_121) (distinctMessages m230.term m123.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_122) (distinctMessages m230.term m45.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_123) (distinctMessages m230.term m44.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_124) (distinctMessages m230.term m241.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_125) (distinctMessages m230.term m242.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_126) (distinctMessages m230.term m232.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_127) (distinctMessages m230.term m15.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_128) (distinctMessages m230.term m243.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_129) (distinctMessages m230.term m18.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_130) (distinctMessages m230.term m233.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_131) (distinctMessages m230.term m30.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_132) (distinctMessages m230.term m244.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_133) (distinctMessages m230.term m33.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_134) (distinctMessages m230.term m245.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_135) (distinctMessages m230.term m246.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_136) (distinctMessages m230.term m234.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_137) (distinctMessages m230.term m120.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_138) (distinctMessages m230.term m235.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_139) (distinctMessages m230.term m134.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_140) (distinctMessages m230.term m247.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_141) (distinctMessages m230.term m137.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_142) (distinctMessages m230.term m236.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_143) (distinctMessages m230.term m152.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_144) (distinctMessages m230.term m248.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_145) (distinctMessages m230.term m155.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_146) (distinctMessages m230.term m237.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_147) (distinctMessages m230.term m166.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_148) (distinctMessages m230.term m238.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_149) (distinctMessages m230.term m249.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_150) (distinctMessages m230.term m179.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_151) (distinctMessages m230.term m239.term (by decide +kernel))
    · exact absurd (e_116.symm.trans e_152) (distinctMessages m230.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_154⟩ | ⟨rfl, e_155⟩ | ⟨rfl, e_156⟩ | ⟨rfl, e_157⟩ | ⟨rfl, e_158⟩ | ⟨rfl, e_159⟩ | ⟨rfl, e_160⟩ | ⟨rfl, e_161⟩ | ⟨rfl, e_162⟩ | ⟨rfl, e_163⟩ | ⟨rfl, e_164⟩ | ⟨rfl, e_165⟩ | ⟨rfl, e_166⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩ | ⟨rfl, e_171⟩ | ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_175⟩ | ⟨rfl, e_176⟩ | ⟨rfl, e_177⟩ | ⟨rfl, e_178⟩ | ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩ | ⟨rfl, e_185⟩ | ⟨rfl, e_186⟩ | ⟨rfl, e_187⟩ | ⟨rfl, e_188⟩ | ⟨rfl, e_189⟩
    · exact absurd (e_153.symm.trans e_154) (distinctMessages m123.term m231.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_155) (distinctMessages m123.term m240.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_156) (distinctMessages m123.term m193.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_157) (distinctMessages m123.term m230.term (by decide +kernel))
    · decide
    · exact absurd (e_153.symm.trans e_159) (distinctMessages m123.term m45.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_160) (distinctMessages m123.term m44.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_161) (distinctMessages m123.term m241.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_162) (distinctMessages m123.term m242.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_163) (distinctMessages m123.term m232.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_164) (distinctMessages m123.term m15.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_165) (distinctMessages m123.term m243.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_166) (distinctMessages m123.term m18.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_167) (distinctMessages m123.term m233.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_168) (distinctMessages m123.term m30.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_169) (distinctMessages m123.term m244.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_170) (distinctMessages m123.term m33.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_171) (distinctMessages m123.term m245.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_172) (distinctMessages m123.term m246.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_173) (distinctMessages m123.term m234.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_174) (distinctMessages m123.term m120.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_175) (distinctMessages m123.term m235.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_176) (distinctMessages m123.term m134.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_177) (distinctMessages m123.term m247.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_178) (distinctMessages m123.term m137.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_179) (distinctMessages m123.term m236.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_180) (distinctMessages m123.term m152.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_181) (distinctMessages m123.term m248.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_182) (distinctMessages m123.term m155.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_183) (distinctMessages m123.term m237.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_184) (distinctMessages m123.term m166.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_185) (distinctMessages m123.term m238.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_186) (distinctMessages m123.term m249.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_187) (distinctMessages m123.term m179.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_188) (distinctMessages m123.term m239.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_189) (distinctMessages m123.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩ | ⟨rfl, e_195⟩ | ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩ | ⟨rfl, e_199⟩ | ⟨rfl, e_200⟩ | ⟨rfl, e_201⟩ | ⟨rfl, e_202⟩ | ⟨rfl, e_203⟩ | ⟨rfl, e_204⟩ | ⟨rfl, e_205⟩ | ⟨rfl, e_206⟩ | ⟨rfl, e_207⟩ | ⟨rfl, e_208⟩ | ⟨rfl, e_209⟩ | ⟨rfl, e_210⟩ | ⟨rfl, e_211⟩ | ⟨rfl, e_212⟩ | ⟨rfl, e_213⟩ | ⟨rfl, e_214⟩ | ⟨rfl, e_215⟩ | ⟨rfl, e_216⟩ | ⟨rfl, e_217⟩ | ⟨rfl, e_218⟩ | ⟨rfl, e_219⟩ | ⟨rfl, e_220⟩ | ⟨rfl, e_221⟩ | ⟨rfl, e_222⟩ | ⟨rfl, e_223⟩ | ⟨rfl, e_224⟩ | ⟨rfl, e_225⟩ | ⟨rfl, e_226⟩
    · exact absurd (e_190.symm.trans e_191) (distinctMessages m45.term m231.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_192) (distinctMessages m45.term m240.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_193) (distinctMessages m45.term m193.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_194) (distinctMessages m45.term m230.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_195) (distinctMessages m45.term m123.term (by decide +kernel))
    · decide
    · exact absurd (e_190.symm.trans e_197) (distinctMessages m45.term m44.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_198) (distinctMessages m45.term m241.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_199) (distinctMessages m45.term m242.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_200) (distinctMessages m45.term m232.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_201) (distinctMessages m45.term m15.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_202) (distinctMessages m45.term m243.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_203) (distinctMessages m45.term m18.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_204) (distinctMessages m45.term m233.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_205) (distinctMessages m45.term m30.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_206) (distinctMessages m45.term m244.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_207) (distinctMessages m45.term m33.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_208) (distinctMessages m45.term m245.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_209) (distinctMessages m45.term m246.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_210) (distinctMessages m45.term m234.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_211) (distinctMessages m45.term m120.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_212) (distinctMessages m45.term m235.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_213) (distinctMessages m45.term m134.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_214) (distinctMessages m45.term m247.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_215) (distinctMessages m45.term m137.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_216) (distinctMessages m45.term m236.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_217) (distinctMessages m45.term m152.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_218) (distinctMessages m45.term m248.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_219) (distinctMessages m45.term m155.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_220) (distinctMessages m45.term m237.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_221) (distinctMessages m45.term m166.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_222) (distinctMessages m45.term m238.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_223) (distinctMessages m45.term m249.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_224) (distinctMessages m45.term m179.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_225) (distinctMessages m45.term m239.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_226) (distinctMessages m45.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_228⟩ | ⟨rfl, e_229⟩ | ⟨rfl, e_230⟩ | ⟨rfl, e_231⟩ | ⟨rfl, e_232⟩ | ⟨rfl, e_233⟩ | ⟨rfl, e_234⟩ | ⟨rfl, e_235⟩ | ⟨rfl, e_236⟩ | ⟨rfl, e_237⟩ | ⟨rfl, e_238⟩ | ⟨rfl, e_239⟩ | ⟨rfl, e_240⟩ | ⟨rfl, e_241⟩ | ⟨rfl, e_242⟩ | ⟨rfl, e_243⟩ | ⟨rfl, e_244⟩ | ⟨rfl, e_245⟩ | ⟨rfl, e_246⟩ | ⟨rfl, e_247⟩ | ⟨rfl, e_248⟩ | ⟨rfl, e_249⟩ | ⟨rfl, e_250⟩ | ⟨rfl, e_251⟩ | ⟨rfl, e_252⟩ | ⟨rfl, e_253⟩ | ⟨rfl, e_254⟩ | ⟨rfl, e_255⟩ | ⟨rfl, e_256⟩ | ⟨rfl, e_257⟩ | ⟨rfl, e_258⟩ | ⟨rfl, e_259⟩ | ⟨rfl, e_260⟩ | ⟨rfl, e_261⟩ | ⟨rfl, e_262⟩ | ⟨rfl, e_263⟩
    · exact absurd (e_227.symm.trans e_228) (distinctMessages m44.term m231.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_229) (distinctMessages m44.term m240.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_230) (distinctMessages m44.term m193.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_231) (distinctMessages m44.term m230.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_232) (distinctMessages m44.term m123.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_233) (distinctMessages m44.term m45.term (by decide +kernel))
    · decide
    · exact absurd (e_227.symm.trans e_235) (distinctMessages m44.term m241.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_236) (distinctMessages m44.term m242.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_237) (distinctMessages m44.term m232.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_238) (distinctMessages m44.term m15.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_239) (distinctMessages m44.term m243.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_240) (distinctMessages m44.term m18.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_241) (distinctMessages m44.term m233.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_242) (distinctMessages m44.term m30.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_243) (distinctMessages m44.term m244.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_244) (distinctMessages m44.term m33.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_245) (distinctMessages m44.term m245.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_246) (distinctMessages m44.term m246.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_247) (distinctMessages m44.term m234.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_248) (distinctMessages m44.term m120.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_249) (distinctMessages m44.term m235.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_250) (distinctMessages m44.term m134.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_251) (distinctMessages m44.term m247.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_252) (distinctMessages m44.term m137.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_253) (distinctMessages m44.term m236.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_254) (distinctMessages m44.term m152.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_255) (distinctMessages m44.term m248.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_256) (distinctMessages m44.term m155.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_257) (distinctMessages m44.term m237.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_258) (distinctMessages m44.term m166.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_259) (distinctMessages m44.term m238.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_260) (distinctMessages m44.term m249.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_261) (distinctMessages m44.term m179.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_262) (distinctMessages m44.term m239.term (by decide +kernel))
    · exact absurd (e_227.symm.trans e_263) (distinctMessages m44.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_265⟩ | ⟨rfl, e_266⟩ | ⟨rfl, e_267⟩ | ⟨rfl, e_268⟩ | ⟨rfl, e_269⟩ | ⟨rfl, e_270⟩ | ⟨rfl, e_271⟩ | ⟨rfl, e_272⟩ | ⟨rfl, e_273⟩ | ⟨rfl, e_274⟩ | ⟨rfl, e_275⟩ | ⟨rfl, e_276⟩ | ⟨rfl, e_277⟩ | ⟨rfl, e_278⟩ | ⟨rfl, e_279⟩ | ⟨rfl, e_280⟩ | ⟨rfl, e_281⟩ | ⟨rfl, e_282⟩ | ⟨rfl, e_283⟩ | ⟨rfl, e_284⟩ | ⟨rfl, e_285⟩ | ⟨rfl, e_286⟩ | ⟨rfl, e_287⟩ | ⟨rfl, e_288⟩ | ⟨rfl, e_289⟩ | ⟨rfl, e_290⟩ | ⟨rfl, e_291⟩ | ⟨rfl, e_292⟩ | ⟨rfl, e_293⟩ | ⟨rfl, e_294⟩ | ⟨rfl, e_295⟩ | ⟨rfl, e_296⟩ | ⟨rfl, e_297⟩ | ⟨rfl, e_298⟩ | ⟨rfl, e_299⟩ | ⟨rfl, e_300⟩
    · exact absurd (e_264.symm.trans e_265) (distinctMessages m241.term m231.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_266) (distinctMessages m241.term m240.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_267) (distinctMessages m241.term m193.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_268) (distinctMessages m241.term m230.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_269) (distinctMessages m241.term m123.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_270) (distinctMessages m241.term m45.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_271) (distinctMessages m241.term m44.term (by decide +kernel))
    · decide
    · exact absurd (e_264.symm.trans e_273) (distinctMessages m241.term m242.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_274) (distinctMessages m241.term m232.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_275) (distinctMessages m241.term m15.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_276) (distinctMessages m241.term m243.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_277) (distinctMessages m241.term m18.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_278) (distinctMessages m241.term m233.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_279) (distinctMessages m241.term m30.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_280) (distinctMessages m241.term m244.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_281) (distinctMessages m241.term m33.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_282) (distinctMessages m241.term m245.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_283) (distinctMessages m241.term m246.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_284) (distinctMessages m241.term m234.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_285) (distinctMessages m241.term m120.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_286) (distinctMessages m241.term m235.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_287) (distinctMessages m241.term m134.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_288) (distinctMessages m241.term m247.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_289) (distinctMessages m241.term m137.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_290) (distinctMessages m241.term m236.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_291) (distinctMessages m241.term m152.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_292) (distinctMessages m241.term m248.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_293) (distinctMessages m241.term m155.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_294) (distinctMessages m241.term m237.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_295) (distinctMessages m241.term m166.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_296) (distinctMessages m241.term m238.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_297) (distinctMessages m241.term m249.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_298) (distinctMessages m241.term m179.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_299) (distinctMessages m241.term m239.term (by decide +kernel))
    · exact absurd (e_264.symm.trans e_300) (distinctMessages m241.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_302⟩ | ⟨rfl, e_303⟩ | ⟨rfl, e_304⟩ | ⟨rfl, e_305⟩ | ⟨rfl, e_306⟩ | ⟨rfl, e_307⟩ | ⟨rfl, e_308⟩ | ⟨rfl, e_309⟩ | ⟨rfl, e_310⟩ | ⟨rfl, e_311⟩ | ⟨rfl, e_312⟩ | ⟨rfl, e_313⟩ | ⟨rfl, e_314⟩ | ⟨rfl, e_315⟩ | ⟨rfl, e_316⟩ | ⟨rfl, e_317⟩ | ⟨rfl, e_318⟩ | ⟨rfl, e_319⟩ | ⟨rfl, e_320⟩ | ⟨rfl, e_321⟩ | ⟨rfl, e_322⟩ | ⟨rfl, e_323⟩ | ⟨rfl, e_324⟩ | ⟨rfl, e_325⟩ | ⟨rfl, e_326⟩ | ⟨rfl, e_327⟩ | ⟨rfl, e_328⟩ | ⟨rfl, e_329⟩ | ⟨rfl, e_330⟩ | ⟨rfl, e_331⟩ | ⟨rfl, e_332⟩ | ⟨rfl, e_333⟩ | ⟨rfl, e_334⟩ | ⟨rfl, e_335⟩ | ⟨rfl, e_336⟩ | ⟨rfl, e_337⟩
    · exact absurd (e_301.symm.trans e_302) (distinctMessages m242.term m231.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_303) (distinctMessages m242.term m240.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_304) (distinctMessages m242.term m193.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_305) (distinctMessages m242.term m230.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_306) (distinctMessages m242.term m123.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_307) (distinctMessages m242.term m45.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_308) (distinctMessages m242.term m44.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_309) (distinctMessages m242.term m241.term (by decide +kernel))
    · decide
    · exact absurd (e_301.symm.trans e_311) (distinctMessages m242.term m232.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_312) (distinctMessages m242.term m15.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_313) (distinctMessages m242.term m243.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_314) (distinctMessages m242.term m18.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_315) (distinctMessages m242.term m233.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_316) (distinctMessages m242.term m30.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_317) (distinctMessages m242.term m244.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_318) (distinctMessages m242.term m33.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_319) (distinctMessages m242.term m245.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_320) (distinctMessages m242.term m246.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_321) (distinctMessages m242.term m234.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_322) (distinctMessages m242.term m120.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_323) (distinctMessages m242.term m235.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_324) (distinctMessages m242.term m134.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_325) (distinctMessages m242.term m247.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_326) (distinctMessages m242.term m137.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_327) (distinctMessages m242.term m236.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_328) (distinctMessages m242.term m152.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_329) (distinctMessages m242.term m248.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_330) (distinctMessages m242.term m155.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_331) (distinctMessages m242.term m237.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_332) (distinctMessages m242.term m166.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_333) (distinctMessages m242.term m238.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_334) (distinctMessages m242.term m249.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_335) (distinctMessages m242.term m179.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_336) (distinctMessages m242.term m239.term (by decide +kernel))
    · exact absurd (e_301.symm.trans e_337) (distinctMessages m242.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_339⟩ | ⟨rfl, e_340⟩ | ⟨rfl, e_341⟩ | ⟨rfl, e_342⟩ | ⟨rfl, e_343⟩ | ⟨rfl, e_344⟩ | ⟨rfl, e_345⟩ | ⟨rfl, e_346⟩ | ⟨rfl, e_347⟩ | ⟨rfl, e_348⟩ | ⟨rfl, e_349⟩ | ⟨rfl, e_350⟩ | ⟨rfl, e_351⟩ | ⟨rfl, e_352⟩ | ⟨rfl, e_353⟩ | ⟨rfl, e_354⟩ | ⟨rfl, e_355⟩ | ⟨rfl, e_356⟩ | ⟨rfl, e_357⟩ | ⟨rfl, e_358⟩ | ⟨rfl, e_359⟩ | ⟨rfl, e_360⟩ | ⟨rfl, e_361⟩ | ⟨rfl, e_362⟩ | ⟨rfl, e_363⟩ | ⟨rfl, e_364⟩ | ⟨rfl, e_365⟩ | ⟨rfl, e_366⟩ | ⟨rfl, e_367⟩ | ⟨rfl, e_368⟩ | ⟨rfl, e_369⟩ | ⟨rfl, e_370⟩ | ⟨rfl, e_371⟩ | ⟨rfl, e_372⟩ | ⟨rfl, e_373⟩ | ⟨rfl, e_374⟩
    · exact absurd (e_338.symm.trans e_339) (distinctMessages m232.term m231.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_340) (distinctMessages m232.term m240.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_341) (distinctMessages m232.term m193.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_342) (distinctMessages m232.term m230.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_343) (distinctMessages m232.term m123.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_344) (distinctMessages m232.term m45.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_345) (distinctMessages m232.term m44.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_346) (distinctMessages m232.term m241.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_347) (distinctMessages m232.term m242.term (by decide +kernel))
    · decide
    · exact absurd (e_338.symm.trans e_349) (distinctMessages m232.term m15.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_350) (distinctMessages m232.term m243.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_351) (distinctMessages m232.term m18.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_352) (distinctMessages m232.term m233.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_353) (distinctMessages m232.term m30.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_354) (distinctMessages m232.term m244.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_355) (distinctMessages m232.term m33.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_356) (distinctMessages m232.term m245.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_357) (distinctMessages m232.term m246.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_358) (distinctMessages m232.term m234.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_359) (distinctMessages m232.term m120.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_360) (distinctMessages m232.term m235.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_361) (distinctMessages m232.term m134.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_362) (distinctMessages m232.term m247.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_363) (distinctMessages m232.term m137.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_364) (distinctMessages m232.term m236.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_365) (distinctMessages m232.term m152.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_366) (distinctMessages m232.term m248.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_367) (distinctMessages m232.term m155.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_368) (distinctMessages m232.term m237.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_369) (distinctMessages m232.term m166.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_370) (distinctMessages m232.term m238.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_371) (distinctMessages m232.term m249.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_372) (distinctMessages m232.term m179.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_373) (distinctMessages m232.term m239.term (by decide +kernel))
    · exact absurd (e_338.symm.trans e_374) (distinctMessages m232.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_376⟩ | ⟨rfl, e_377⟩ | ⟨rfl, e_378⟩ | ⟨rfl, e_379⟩ | ⟨rfl, e_380⟩ | ⟨rfl, e_381⟩ | ⟨rfl, e_382⟩ | ⟨rfl, e_383⟩ | ⟨rfl, e_384⟩ | ⟨rfl, e_385⟩ | ⟨rfl, e_386⟩ | ⟨rfl, e_387⟩ | ⟨rfl, e_388⟩ | ⟨rfl, e_389⟩ | ⟨rfl, e_390⟩ | ⟨rfl, e_391⟩ | ⟨rfl, e_392⟩ | ⟨rfl, e_393⟩ | ⟨rfl, e_394⟩ | ⟨rfl, e_395⟩ | ⟨rfl, e_396⟩ | ⟨rfl, e_397⟩ | ⟨rfl, e_398⟩ | ⟨rfl, e_399⟩ | ⟨rfl, e_400⟩ | ⟨rfl, e_401⟩ | ⟨rfl, e_402⟩ | ⟨rfl, e_403⟩ | ⟨rfl, e_404⟩ | ⟨rfl, e_405⟩ | ⟨rfl, e_406⟩ | ⟨rfl, e_407⟩ | ⟨rfl, e_408⟩ | ⟨rfl, e_409⟩ | ⟨rfl, e_410⟩ | ⟨rfl, e_411⟩
    · exact absurd (e_375.symm.trans e_376) (distinctMessages m15.term m231.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_377) (distinctMessages m15.term m240.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_378) (distinctMessages m15.term m193.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_379) (distinctMessages m15.term m230.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_380) (distinctMessages m15.term m123.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_381) (distinctMessages m15.term m45.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_382) (distinctMessages m15.term m44.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_383) (distinctMessages m15.term m241.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_384) (distinctMessages m15.term m242.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_385) (distinctMessages m15.term m232.term (by decide +kernel))
    · decide
    · exact absurd (e_375.symm.trans e_387) (distinctMessages m15.term m243.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_388) (distinctMessages m15.term m18.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_389) (distinctMessages m15.term m233.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_390) (distinctMessages m15.term m30.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_391) (distinctMessages m15.term m244.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_392) (distinctMessages m15.term m33.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_393) (distinctMessages m15.term m245.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_394) (distinctMessages m15.term m246.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_395) (distinctMessages m15.term m234.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_396) (distinctMessages m15.term m120.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_397) (distinctMessages m15.term m235.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_398) (distinctMessages m15.term m134.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_399) (distinctMessages m15.term m247.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_400) (distinctMessages m15.term m137.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_401) (distinctMessages m15.term m236.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_402) (distinctMessages m15.term m152.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_403) (distinctMessages m15.term m248.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_404) (distinctMessages m15.term m155.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_405) (distinctMessages m15.term m237.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_406) (distinctMessages m15.term m166.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_407) (distinctMessages m15.term m238.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_408) (distinctMessages m15.term m249.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_409) (distinctMessages m15.term m179.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_410) (distinctMessages m15.term m239.term (by decide +kernel))
    · exact absurd (e_375.symm.trans e_411) (distinctMessages m15.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_413⟩ | ⟨rfl, e_414⟩ | ⟨rfl, e_415⟩ | ⟨rfl, e_416⟩ | ⟨rfl, e_417⟩ | ⟨rfl, e_418⟩ | ⟨rfl, e_419⟩ | ⟨rfl, e_420⟩ | ⟨rfl, e_421⟩ | ⟨rfl, e_422⟩ | ⟨rfl, e_423⟩ | ⟨rfl, e_424⟩ | ⟨rfl, e_425⟩ | ⟨rfl, e_426⟩ | ⟨rfl, e_427⟩ | ⟨rfl, e_428⟩ | ⟨rfl, e_429⟩ | ⟨rfl, e_430⟩ | ⟨rfl, e_431⟩ | ⟨rfl, e_432⟩ | ⟨rfl, e_433⟩ | ⟨rfl, e_434⟩ | ⟨rfl, e_435⟩ | ⟨rfl, e_436⟩ | ⟨rfl, e_437⟩ | ⟨rfl, e_438⟩ | ⟨rfl, e_439⟩ | ⟨rfl, e_440⟩ | ⟨rfl, e_441⟩ | ⟨rfl, e_442⟩ | ⟨rfl, e_443⟩ | ⟨rfl, e_444⟩ | ⟨rfl, e_445⟩ | ⟨rfl, e_446⟩ | ⟨rfl, e_447⟩ | ⟨rfl, e_448⟩
    · exact absurd (e_412.symm.trans e_413) (distinctMessages m243.term m231.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_414) (distinctMessages m243.term m240.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_415) (distinctMessages m243.term m193.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_416) (distinctMessages m243.term m230.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_417) (distinctMessages m243.term m123.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_418) (distinctMessages m243.term m45.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_419) (distinctMessages m243.term m44.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_420) (distinctMessages m243.term m241.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_421) (distinctMessages m243.term m242.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_422) (distinctMessages m243.term m232.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_423) (distinctMessages m243.term m15.term (by decide +kernel))
    · decide
    · exact absurd (e_412.symm.trans e_425) (distinctMessages m243.term m18.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_426) (distinctMessages m243.term m233.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_427) (distinctMessages m243.term m30.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_428) (distinctMessages m243.term m244.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_429) (distinctMessages m243.term m33.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_430) (distinctMessages m243.term m245.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_431) (distinctMessages m243.term m246.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_432) (distinctMessages m243.term m234.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_433) (distinctMessages m243.term m120.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_434) (distinctMessages m243.term m235.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_435) (distinctMessages m243.term m134.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_436) (distinctMessages m243.term m247.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_437) (distinctMessages m243.term m137.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_438) (distinctMessages m243.term m236.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_439) (distinctMessages m243.term m152.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_440) (distinctMessages m243.term m248.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_441) (distinctMessages m243.term m155.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_442) (distinctMessages m243.term m237.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_443) (distinctMessages m243.term m166.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_444) (distinctMessages m243.term m238.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_445) (distinctMessages m243.term m249.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_446) (distinctMessages m243.term m179.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_447) (distinctMessages m243.term m239.term (by decide +kernel))
    · exact absurd (e_412.symm.trans e_448) (distinctMessages m243.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_450⟩ | ⟨rfl, e_451⟩ | ⟨rfl, e_452⟩ | ⟨rfl, e_453⟩ | ⟨rfl, e_454⟩ | ⟨rfl, e_455⟩ | ⟨rfl, e_456⟩ | ⟨rfl, e_457⟩ | ⟨rfl, e_458⟩ | ⟨rfl, e_459⟩ | ⟨rfl, e_460⟩ | ⟨rfl, e_461⟩ | ⟨rfl, e_462⟩ | ⟨rfl, e_463⟩ | ⟨rfl, e_464⟩ | ⟨rfl, e_465⟩ | ⟨rfl, e_466⟩ | ⟨rfl, e_467⟩ | ⟨rfl, e_468⟩ | ⟨rfl, e_469⟩ | ⟨rfl, e_470⟩ | ⟨rfl, e_471⟩ | ⟨rfl, e_472⟩ | ⟨rfl, e_473⟩ | ⟨rfl, e_474⟩ | ⟨rfl, e_475⟩ | ⟨rfl, e_476⟩ | ⟨rfl, e_477⟩ | ⟨rfl, e_478⟩ | ⟨rfl, e_479⟩ | ⟨rfl, e_480⟩ | ⟨rfl, e_481⟩ | ⟨rfl, e_482⟩ | ⟨rfl, e_483⟩ | ⟨rfl, e_484⟩ | ⟨rfl, e_485⟩
    · exact absurd (e_449.symm.trans e_450) (distinctMessages m18.term m231.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_451) (distinctMessages m18.term m240.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_452) (distinctMessages m18.term m193.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_453) (distinctMessages m18.term m230.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_454) (distinctMessages m18.term m123.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_455) (distinctMessages m18.term m45.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_456) (distinctMessages m18.term m44.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_457) (distinctMessages m18.term m241.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_458) (distinctMessages m18.term m242.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_459) (distinctMessages m18.term m232.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_460) (distinctMessages m18.term m15.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_461) (distinctMessages m18.term m243.term (by decide +kernel))
    · decide
    · exact absurd (e_449.symm.trans e_463) (distinctMessages m18.term m233.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_464) (distinctMessages m18.term m30.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_465) (distinctMessages m18.term m244.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_466) (distinctMessages m18.term m33.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_467) (distinctMessages m18.term m245.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_468) (distinctMessages m18.term m246.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_469) (distinctMessages m18.term m234.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_470) (distinctMessages m18.term m120.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_471) (distinctMessages m18.term m235.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_472) (distinctMessages m18.term m134.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_473) (distinctMessages m18.term m247.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_474) (distinctMessages m18.term m137.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_475) (distinctMessages m18.term m236.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_476) (distinctMessages m18.term m152.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_477) (distinctMessages m18.term m248.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_478) (distinctMessages m18.term m155.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_479) (distinctMessages m18.term m237.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_480) (distinctMessages m18.term m166.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_481) (distinctMessages m18.term m238.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_482) (distinctMessages m18.term m249.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_483) (distinctMessages m18.term m179.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_484) (distinctMessages m18.term m239.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_485) (distinctMessages m18.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_487⟩ | ⟨rfl, e_488⟩ | ⟨rfl, e_489⟩ | ⟨rfl, e_490⟩ | ⟨rfl, e_491⟩ | ⟨rfl, e_492⟩ | ⟨rfl, e_493⟩ | ⟨rfl, e_494⟩ | ⟨rfl, e_495⟩ | ⟨rfl, e_496⟩ | ⟨rfl, e_497⟩ | ⟨rfl, e_498⟩ | ⟨rfl, e_499⟩ | ⟨rfl, e_500⟩ | ⟨rfl, e_501⟩ | ⟨rfl, e_502⟩ | ⟨rfl, e_503⟩ | ⟨rfl, e_504⟩ | ⟨rfl, e_505⟩ | ⟨rfl, e_506⟩ | ⟨rfl, e_507⟩ | ⟨rfl, e_508⟩ | ⟨rfl, e_509⟩ | ⟨rfl, e_510⟩ | ⟨rfl, e_511⟩ | ⟨rfl, e_512⟩ | ⟨rfl, e_513⟩ | ⟨rfl, e_514⟩ | ⟨rfl, e_515⟩ | ⟨rfl, e_516⟩ | ⟨rfl, e_517⟩ | ⟨rfl, e_518⟩ | ⟨rfl, e_519⟩ | ⟨rfl, e_520⟩ | ⟨rfl, e_521⟩ | ⟨rfl, e_522⟩
    · exact absurd (e_486.symm.trans e_487) (distinctMessages m233.term m231.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_488) (distinctMessages m233.term m240.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_489) (distinctMessages m233.term m193.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_490) (distinctMessages m233.term m230.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_491) (distinctMessages m233.term m123.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_492) (distinctMessages m233.term m45.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_493) (distinctMessages m233.term m44.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_494) (distinctMessages m233.term m241.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_495) (distinctMessages m233.term m242.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_496) (distinctMessages m233.term m232.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_497) (distinctMessages m233.term m15.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_498) (distinctMessages m233.term m243.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_499) (distinctMessages m233.term m18.term (by decide +kernel))
    · decide
    · exact absurd (e_486.symm.trans e_501) (distinctMessages m233.term m30.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_502) (distinctMessages m233.term m244.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_503) (distinctMessages m233.term m33.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_504) (distinctMessages m233.term m245.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_505) (distinctMessages m233.term m246.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_506) (distinctMessages m233.term m234.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_507) (distinctMessages m233.term m120.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_508) (distinctMessages m233.term m235.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_509) (distinctMessages m233.term m134.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_510) (distinctMessages m233.term m247.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_511) (distinctMessages m233.term m137.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_512) (distinctMessages m233.term m236.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_513) (distinctMessages m233.term m152.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_514) (distinctMessages m233.term m248.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_515) (distinctMessages m233.term m155.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_516) (distinctMessages m233.term m237.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_517) (distinctMessages m233.term m166.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_518) (distinctMessages m233.term m238.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_519) (distinctMessages m233.term m249.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_520) (distinctMessages m233.term m179.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_521) (distinctMessages m233.term m239.term (by decide +kernel))
    · exact absurd (e_486.symm.trans e_522) (distinctMessages m233.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_524⟩ | ⟨rfl, e_525⟩ | ⟨rfl, e_526⟩ | ⟨rfl, e_527⟩ | ⟨rfl, e_528⟩ | ⟨rfl, e_529⟩ | ⟨rfl, e_530⟩ | ⟨rfl, e_531⟩ | ⟨rfl, e_532⟩ | ⟨rfl, e_533⟩ | ⟨rfl, e_534⟩ | ⟨rfl, e_535⟩ | ⟨rfl, e_536⟩ | ⟨rfl, e_537⟩ | ⟨rfl, e_538⟩ | ⟨rfl, e_539⟩ | ⟨rfl, e_540⟩ | ⟨rfl, e_541⟩ | ⟨rfl, e_542⟩ | ⟨rfl, e_543⟩ | ⟨rfl, e_544⟩ | ⟨rfl, e_545⟩ | ⟨rfl, e_546⟩ | ⟨rfl, e_547⟩ | ⟨rfl, e_548⟩ | ⟨rfl, e_549⟩ | ⟨rfl, e_550⟩ | ⟨rfl, e_551⟩ | ⟨rfl, e_552⟩ | ⟨rfl, e_553⟩ | ⟨rfl, e_554⟩ | ⟨rfl, e_555⟩ | ⟨rfl, e_556⟩ | ⟨rfl, e_557⟩ | ⟨rfl, e_558⟩ | ⟨rfl, e_559⟩
    · exact absurd (e_523.symm.trans e_524) (distinctMessages m30.term m231.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_525) (distinctMessages m30.term m240.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_526) (distinctMessages m30.term m193.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_527) (distinctMessages m30.term m230.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_528) (distinctMessages m30.term m123.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_529) (distinctMessages m30.term m45.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_530) (distinctMessages m30.term m44.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_531) (distinctMessages m30.term m241.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_532) (distinctMessages m30.term m242.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_533) (distinctMessages m30.term m232.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_534) (distinctMessages m30.term m15.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_535) (distinctMessages m30.term m243.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_536) (distinctMessages m30.term m18.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_537) (distinctMessages m30.term m233.term (by decide +kernel))
    · decide
    · exact absurd (e_523.symm.trans e_539) (distinctMessages m30.term m244.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_540) (distinctMessages m30.term m33.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_541) (distinctMessages m30.term m245.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_542) (distinctMessages m30.term m246.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_543) (distinctMessages m30.term m234.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_544) (distinctMessages m30.term m120.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_545) (distinctMessages m30.term m235.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_546) (distinctMessages m30.term m134.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_547) (distinctMessages m30.term m247.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_548) (distinctMessages m30.term m137.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_549) (distinctMessages m30.term m236.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_550) (distinctMessages m30.term m152.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_551) (distinctMessages m30.term m248.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_552) (distinctMessages m30.term m155.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_553) (distinctMessages m30.term m237.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_554) (distinctMessages m30.term m166.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_555) (distinctMessages m30.term m238.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_556) (distinctMessages m30.term m249.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_557) (distinctMessages m30.term m179.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_558) (distinctMessages m30.term m239.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_559) (distinctMessages m30.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_561⟩ | ⟨rfl, e_562⟩ | ⟨rfl, e_563⟩ | ⟨rfl, e_564⟩ | ⟨rfl, e_565⟩ | ⟨rfl, e_566⟩ | ⟨rfl, e_567⟩ | ⟨rfl, e_568⟩ | ⟨rfl, e_569⟩ | ⟨rfl, e_570⟩ | ⟨rfl, e_571⟩ | ⟨rfl, e_572⟩ | ⟨rfl, e_573⟩ | ⟨rfl, e_574⟩ | ⟨rfl, e_575⟩ | ⟨rfl, e_576⟩ | ⟨rfl, e_577⟩ | ⟨rfl, e_578⟩ | ⟨rfl, e_579⟩ | ⟨rfl, e_580⟩ | ⟨rfl, e_581⟩ | ⟨rfl, e_582⟩ | ⟨rfl, e_583⟩ | ⟨rfl, e_584⟩ | ⟨rfl, e_585⟩ | ⟨rfl, e_586⟩ | ⟨rfl, e_587⟩ | ⟨rfl, e_588⟩ | ⟨rfl, e_589⟩ | ⟨rfl, e_590⟩ | ⟨rfl, e_591⟩ | ⟨rfl, e_592⟩ | ⟨rfl, e_593⟩ | ⟨rfl, e_594⟩ | ⟨rfl, e_595⟩ | ⟨rfl, e_596⟩
    · exact absurd (e_560.symm.trans e_561) (distinctMessages m244.term m231.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_562) (distinctMessages m244.term m240.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_563) (distinctMessages m244.term m193.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_564) (distinctMessages m244.term m230.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_565) (distinctMessages m244.term m123.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_566) (distinctMessages m244.term m45.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_567) (distinctMessages m244.term m44.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_568) (distinctMessages m244.term m241.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_569) (distinctMessages m244.term m242.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_570) (distinctMessages m244.term m232.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_571) (distinctMessages m244.term m15.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_572) (distinctMessages m244.term m243.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_573) (distinctMessages m244.term m18.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_574) (distinctMessages m244.term m233.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_575) (distinctMessages m244.term m30.term (by decide +kernel))
    · decide
    · exact absurd (e_560.symm.trans e_577) (distinctMessages m244.term m33.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_578) (distinctMessages m244.term m245.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_579) (distinctMessages m244.term m246.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_580) (distinctMessages m244.term m234.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_581) (distinctMessages m244.term m120.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_582) (distinctMessages m244.term m235.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_583) (distinctMessages m244.term m134.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_584) (distinctMessages m244.term m247.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_585) (distinctMessages m244.term m137.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_586) (distinctMessages m244.term m236.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_587) (distinctMessages m244.term m152.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_588) (distinctMessages m244.term m248.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_589) (distinctMessages m244.term m155.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_590) (distinctMessages m244.term m237.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_591) (distinctMessages m244.term m166.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_592) (distinctMessages m244.term m238.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_593) (distinctMessages m244.term m249.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_594) (distinctMessages m244.term m179.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_595) (distinctMessages m244.term m239.term (by decide +kernel))
    · exact absurd (e_560.symm.trans e_596) (distinctMessages m244.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_598⟩ | ⟨rfl, e_599⟩ | ⟨rfl, e_600⟩ | ⟨rfl, e_601⟩ | ⟨rfl, e_602⟩ | ⟨rfl, e_603⟩ | ⟨rfl, e_604⟩ | ⟨rfl, e_605⟩ | ⟨rfl, e_606⟩ | ⟨rfl, e_607⟩ | ⟨rfl, e_608⟩ | ⟨rfl, e_609⟩ | ⟨rfl, e_610⟩ | ⟨rfl, e_611⟩ | ⟨rfl, e_612⟩ | ⟨rfl, e_613⟩ | ⟨rfl, e_614⟩ | ⟨rfl, e_615⟩ | ⟨rfl, e_616⟩ | ⟨rfl, e_617⟩ | ⟨rfl, e_618⟩ | ⟨rfl, e_619⟩ | ⟨rfl, e_620⟩ | ⟨rfl, e_621⟩ | ⟨rfl, e_622⟩ | ⟨rfl, e_623⟩ | ⟨rfl, e_624⟩ | ⟨rfl, e_625⟩ | ⟨rfl, e_626⟩ | ⟨rfl, e_627⟩ | ⟨rfl, e_628⟩ | ⟨rfl, e_629⟩ | ⟨rfl, e_630⟩ | ⟨rfl, e_631⟩ | ⟨rfl, e_632⟩ | ⟨rfl, e_633⟩
    · exact absurd (e_597.symm.trans e_598) (distinctMessages m33.term m231.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_599) (distinctMessages m33.term m240.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_600) (distinctMessages m33.term m193.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_601) (distinctMessages m33.term m230.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_602) (distinctMessages m33.term m123.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_603) (distinctMessages m33.term m45.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_604) (distinctMessages m33.term m44.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_605) (distinctMessages m33.term m241.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_606) (distinctMessages m33.term m242.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_607) (distinctMessages m33.term m232.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_608) (distinctMessages m33.term m15.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_609) (distinctMessages m33.term m243.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_610) (distinctMessages m33.term m18.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_611) (distinctMessages m33.term m233.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_612) (distinctMessages m33.term m30.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_613) (distinctMessages m33.term m244.term (by decide +kernel))
    · decide
    · exact absurd (e_597.symm.trans e_615) (distinctMessages m33.term m245.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_616) (distinctMessages m33.term m246.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_617) (distinctMessages m33.term m234.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_618) (distinctMessages m33.term m120.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_619) (distinctMessages m33.term m235.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_620) (distinctMessages m33.term m134.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_621) (distinctMessages m33.term m247.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_622) (distinctMessages m33.term m137.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_623) (distinctMessages m33.term m236.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_624) (distinctMessages m33.term m152.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_625) (distinctMessages m33.term m248.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_626) (distinctMessages m33.term m155.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_627) (distinctMessages m33.term m237.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_628) (distinctMessages m33.term m166.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_629) (distinctMessages m33.term m238.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_630) (distinctMessages m33.term m249.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_631) (distinctMessages m33.term m179.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_632) (distinctMessages m33.term m239.term (by decide +kernel))
    · exact absurd (e_597.symm.trans e_633) (distinctMessages m33.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_635⟩ | ⟨rfl, e_636⟩ | ⟨rfl, e_637⟩ | ⟨rfl, e_638⟩ | ⟨rfl, e_639⟩ | ⟨rfl, e_640⟩ | ⟨rfl, e_641⟩ | ⟨rfl, e_642⟩ | ⟨rfl, e_643⟩ | ⟨rfl, e_644⟩ | ⟨rfl, e_645⟩ | ⟨rfl, e_646⟩ | ⟨rfl, e_647⟩ | ⟨rfl, e_648⟩ | ⟨rfl, e_649⟩ | ⟨rfl, e_650⟩ | ⟨rfl, e_651⟩ | ⟨rfl, e_652⟩ | ⟨rfl, e_653⟩ | ⟨rfl, e_654⟩ | ⟨rfl, e_655⟩ | ⟨rfl, e_656⟩ | ⟨rfl, e_657⟩ | ⟨rfl, e_658⟩ | ⟨rfl, e_659⟩ | ⟨rfl, e_660⟩ | ⟨rfl, e_661⟩ | ⟨rfl, e_662⟩ | ⟨rfl, e_663⟩ | ⟨rfl, e_664⟩ | ⟨rfl, e_665⟩ | ⟨rfl, e_666⟩ | ⟨rfl, e_667⟩ | ⟨rfl, e_668⟩ | ⟨rfl, e_669⟩ | ⟨rfl, e_670⟩
    · exact absurd (e_634.symm.trans e_635) (distinctMessages m245.term m231.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_636) (distinctMessages m245.term m240.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_637) (distinctMessages m245.term m193.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_638) (distinctMessages m245.term m230.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_639) (distinctMessages m245.term m123.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_640) (distinctMessages m245.term m45.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_641) (distinctMessages m245.term m44.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_642) (distinctMessages m245.term m241.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_643) (distinctMessages m245.term m242.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_644) (distinctMessages m245.term m232.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_645) (distinctMessages m245.term m15.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_646) (distinctMessages m245.term m243.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_647) (distinctMessages m245.term m18.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_648) (distinctMessages m245.term m233.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_649) (distinctMessages m245.term m30.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_650) (distinctMessages m245.term m244.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_651) (distinctMessages m245.term m33.term (by decide +kernel))
    · decide
    · exact absurd (e_634.symm.trans e_653) (distinctMessages m245.term m246.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_654) (distinctMessages m245.term m234.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_655) (distinctMessages m245.term m120.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_656) (distinctMessages m245.term m235.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_657) (distinctMessages m245.term m134.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_658) (distinctMessages m245.term m247.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_659) (distinctMessages m245.term m137.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_660) (distinctMessages m245.term m236.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_661) (distinctMessages m245.term m152.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_662) (distinctMessages m245.term m248.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_663) (distinctMessages m245.term m155.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_664) (distinctMessages m245.term m237.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_665) (distinctMessages m245.term m166.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_666) (distinctMessages m245.term m238.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_667) (distinctMessages m245.term m249.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_668) (distinctMessages m245.term m179.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_669) (distinctMessages m245.term m239.term (by decide +kernel))
    · exact absurd (e_634.symm.trans e_670) (distinctMessages m245.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_672⟩ | ⟨rfl, e_673⟩ | ⟨rfl, e_674⟩ | ⟨rfl, e_675⟩ | ⟨rfl, e_676⟩ | ⟨rfl, e_677⟩ | ⟨rfl, e_678⟩ | ⟨rfl, e_679⟩ | ⟨rfl, e_680⟩ | ⟨rfl, e_681⟩ | ⟨rfl, e_682⟩ | ⟨rfl, e_683⟩ | ⟨rfl, e_684⟩ | ⟨rfl, e_685⟩ | ⟨rfl, e_686⟩ | ⟨rfl, e_687⟩ | ⟨rfl, e_688⟩ | ⟨rfl, e_689⟩ | ⟨rfl, e_690⟩ | ⟨rfl, e_691⟩ | ⟨rfl, e_692⟩ | ⟨rfl, e_693⟩ | ⟨rfl, e_694⟩ | ⟨rfl, e_695⟩ | ⟨rfl, e_696⟩ | ⟨rfl, e_697⟩ | ⟨rfl, e_698⟩ | ⟨rfl, e_699⟩ | ⟨rfl, e_700⟩ | ⟨rfl, e_701⟩ | ⟨rfl, e_702⟩ | ⟨rfl, e_703⟩ | ⟨rfl, e_704⟩ | ⟨rfl, e_705⟩ | ⟨rfl, e_706⟩ | ⟨rfl, e_707⟩
    · exact absurd (e_671.symm.trans e_672) (distinctMessages m246.term m231.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_673) (distinctMessages m246.term m240.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_674) (distinctMessages m246.term m193.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_675) (distinctMessages m246.term m230.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_676) (distinctMessages m246.term m123.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_677) (distinctMessages m246.term m45.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_678) (distinctMessages m246.term m44.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_679) (distinctMessages m246.term m241.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_680) (distinctMessages m246.term m242.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_681) (distinctMessages m246.term m232.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_682) (distinctMessages m246.term m15.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_683) (distinctMessages m246.term m243.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_684) (distinctMessages m246.term m18.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_685) (distinctMessages m246.term m233.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_686) (distinctMessages m246.term m30.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_687) (distinctMessages m246.term m244.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_688) (distinctMessages m246.term m33.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_689) (distinctMessages m246.term m245.term (by decide +kernel))
    · decide
    · exact absurd (e_671.symm.trans e_691) (distinctMessages m246.term m234.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_692) (distinctMessages m246.term m120.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_693) (distinctMessages m246.term m235.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_694) (distinctMessages m246.term m134.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_695) (distinctMessages m246.term m247.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_696) (distinctMessages m246.term m137.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_697) (distinctMessages m246.term m236.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_698) (distinctMessages m246.term m152.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_699) (distinctMessages m246.term m248.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_700) (distinctMessages m246.term m155.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_701) (distinctMessages m246.term m237.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_702) (distinctMessages m246.term m166.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_703) (distinctMessages m246.term m238.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_704) (distinctMessages m246.term m249.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_705) (distinctMessages m246.term m179.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_706) (distinctMessages m246.term m239.term (by decide +kernel))
    · exact absurd (e_671.symm.trans e_707) (distinctMessages m246.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_709⟩ | ⟨rfl, e_710⟩ | ⟨rfl, e_711⟩ | ⟨rfl, e_712⟩ | ⟨rfl, e_713⟩ | ⟨rfl, e_714⟩ | ⟨rfl, e_715⟩ | ⟨rfl, e_716⟩ | ⟨rfl, e_717⟩ | ⟨rfl, e_718⟩ | ⟨rfl, e_719⟩ | ⟨rfl, e_720⟩ | ⟨rfl, e_721⟩ | ⟨rfl, e_722⟩ | ⟨rfl, e_723⟩ | ⟨rfl, e_724⟩ | ⟨rfl, e_725⟩ | ⟨rfl, e_726⟩ | ⟨rfl, e_727⟩ | ⟨rfl, e_728⟩ | ⟨rfl, e_729⟩ | ⟨rfl, e_730⟩ | ⟨rfl, e_731⟩ | ⟨rfl, e_732⟩ | ⟨rfl, e_733⟩ | ⟨rfl, e_734⟩ | ⟨rfl, e_735⟩ | ⟨rfl, e_736⟩ | ⟨rfl, e_737⟩ | ⟨rfl, e_738⟩ | ⟨rfl, e_739⟩ | ⟨rfl, e_740⟩ | ⟨rfl, e_741⟩ | ⟨rfl, e_742⟩ | ⟨rfl, e_743⟩ | ⟨rfl, e_744⟩
    · exact absurd (e_708.symm.trans e_709) (distinctMessages m234.term m231.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_710) (distinctMessages m234.term m240.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_711) (distinctMessages m234.term m193.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_712) (distinctMessages m234.term m230.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_713) (distinctMessages m234.term m123.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_714) (distinctMessages m234.term m45.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_715) (distinctMessages m234.term m44.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_716) (distinctMessages m234.term m241.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_717) (distinctMessages m234.term m242.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_718) (distinctMessages m234.term m232.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_719) (distinctMessages m234.term m15.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_720) (distinctMessages m234.term m243.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_721) (distinctMessages m234.term m18.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_722) (distinctMessages m234.term m233.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_723) (distinctMessages m234.term m30.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_724) (distinctMessages m234.term m244.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_725) (distinctMessages m234.term m33.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_726) (distinctMessages m234.term m245.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_727) (distinctMessages m234.term m246.term (by decide +kernel))
    · decide
    · exact absurd (e_708.symm.trans e_729) (distinctMessages m234.term m120.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_730) (distinctMessages m234.term m235.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_731) (distinctMessages m234.term m134.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_732) (distinctMessages m234.term m247.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_733) (distinctMessages m234.term m137.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_734) (distinctMessages m234.term m236.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_735) (distinctMessages m234.term m152.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_736) (distinctMessages m234.term m248.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_737) (distinctMessages m234.term m155.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_738) (distinctMessages m234.term m237.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_739) (distinctMessages m234.term m166.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_740) (distinctMessages m234.term m238.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_741) (distinctMessages m234.term m249.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_742) (distinctMessages m234.term m179.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_743) (distinctMessages m234.term m239.term (by decide +kernel))
    · exact absurd (e_708.symm.trans e_744) (distinctMessages m234.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_746⟩ | ⟨rfl, e_747⟩ | ⟨rfl, e_748⟩ | ⟨rfl, e_749⟩ | ⟨rfl, e_750⟩ | ⟨rfl, e_751⟩ | ⟨rfl, e_752⟩ | ⟨rfl, e_753⟩ | ⟨rfl, e_754⟩ | ⟨rfl, e_755⟩ | ⟨rfl, e_756⟩ | ⟨rfl, e_757⟩ | ⟨rfl, e_758⟩ | ⟨rfl, e_759⟩ | ⟨rfl, e_760⟩ | ⟨rfl, e_761⟩ | ⟨rfl, e_762⟩ | ⟨rfl, e_763⟩ | ⟨rfl, e_764⟩ | ⟨rfl, e_765⟩ | ⟨rfl, e_766⟩ | ⟨rfl, e_767⟩ | ⟨rfl, e_768⟩ | ⟨rfl, e_769⟩ | ⟨rfl, e_770⟩ | ⟨rfl, e_771⟩ | ⟨rfl, e_772⟩ | ⟨rfl, e_773⟩ | ⟨rfl, e_774⟩ | ⟨rfl, e_775⟩ | ⟨rfl, e_776⟩ | ⟨rfl, e_777⟩ | ⟨rfl, e_778⟩ | ⟨rfl, e_779⟩ | ⟨rfl, e_780⟩ | ⟨rfl, e_781⟩
    · exact absurd (e_745.symm.trans e_746) (distinctMessages m120.term m231.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_747) (distinctMessages m120.term m240.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_748) (distinctMessages m120.term m193.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_749) (distinctMessages m120.term m230.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_750) (distinctMessages m120.term m123.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_751) (distinctMessages m120.term m45.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_752) (distinctMessages m120.term m44.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_753) (distinctMessages m120.term m241.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_754) (distinctMessages m120.term m242.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_755) (distinctMessages m120.term m232.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_756) (distinctMessages m120.term m15.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_757) (distinctMessages m120.term m243.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_758) (distinctMessages m120.term m18.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_759) (distinctMessages m120.term m233.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_760) (distinctMessages m120.term m30.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_761) (distinctMessages m120.term m244.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_762) (distinctMessages m120.term m33.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_763) (distinctMessages m120.term m245.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_764) (distinctMessages m120.term m246.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_765) (distinctMessages m120.term m234.term (by decide +kernel))
    · decide
    · exact absurd (e_745.symm.trans e_767) (distinctMessages m120.term m235.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_768) (distinctMessages m120.term m134.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_769) (distinctMessages m120.term m247.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_770) (distinctMessages m120.term m137.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_771) (distinctMessages m120.term m236.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_772) (distinctMessages m120.term m152.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_773) (distinctMessages m120.term m248.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_774) (distinctMessages m120.term m155.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_775) (distinctMessages m120.term m237.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_776) (distinctMessages m120.term m166.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_777) (distinctMessages m120.term m238.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_778) (distinctMessages m120.term m249.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_779) (distinctMessages m120.term m179.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_780) (distinctMessages m120.term m239.term (by decide +kernel))
    · exact absurd (e_745.symm.trans e_781) (distinctMessages m120.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_783⟩ | ⟨rfl, e_784⟩ | ⟨rfl, e_785⟩ | ⟨rfl, e_786⟩ | ⟨rfl, e_787⟩ | ⟨rfl, e_788⟩ | ⟨rfl, e_789⟩ | ⟨rfl, e_790⟩ | ⟨rfl, e_791⟩ | ⟨rfl, e_792⟩ | ⟨rfl, e_793⟩ | ⟨rfl, e_794⟩ | ⟨rfl, e_795⟩ | ⟨rfl, e_796⟩ | ⟨rfl, e_797⟩ | ⟨rfl, e_798⟩ | ⟨rfl, e_799⟩ | ⟨rfl, e_800⟩ | ⟨rfl, e_801⟩ | ⟨rfl, e_802⟩ | ⟨rfl, e_803⟩ | ⟨rfl, e_804⟩ | ⟨rfl, e_805⟩ | ⟨rfl, e_806⟩ | ⟨rfl, e_807⟩ | ⟨rfl, e_808⟩ | ⟨rfl, e_809⟩ | ⟨rfl, e_810⟩ | ⟨rfl, e_811⟩ | ⟨rfl, e_812⟩ | ⟨rfl, e_813⟩ | ⟨rfl, e_814⟩ | ⟨rfl, e_815⟩ | ⟨rfl, e_816⟩ | ⟨rfl, e_817⟩ | ⟨rfl, e_818⟩
    · exact absurd (e_782.symm.trans e_783) (distinctMessages m235.term m231.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_784) (distinctMessages m235.term m240.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_785) (distinctMessages m235.term m193.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_786) (distinctMessages m235.term m230.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_787) (distinctMessages m235.term m123.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_788) (distinctMessages m235.term m45.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_789) (distinctMessages m235.term m44.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_790) (distinctMessages m235.term m241.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_791) (distinctMessages m235.term m242.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_792) (distinctMessages m235.term m232.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_793) (distinctMessages m235.term m15.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_794) (distinctMessages m235.term m243.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_795) (distinctMessages m235.term m18.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_796) (distinctMessages m235.term m233.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_797) (distinctMessages m235.term m30.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_798) (distinctMessages m235.term m244.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_799) (distinctMessages m235.term m33.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_800) (distinctMessages m235.term m245.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_801) (distinctMessages m235.term m246.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_802) (distinctMessages m235.term m234.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_803) (distinctMessages m235.term m120.term (by decide +kernel))
    · decide
    · exact absurd (e_782.symm.trans e_805) (distinctMessages m235.term m134.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_806) (distinctMessages m235.term m247.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_807) (distinctMessages m235.term m137.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_808) (distinctMessages m235.term m236.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_809) (distinctMessages m235.term m152.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_810) (distinctMessages m235.term m248.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_811) (distinctMessages m235.term m155.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_812) (distinctMessages m235.term m237.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_813) (distinctMessages m235.term m166.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_814) (distinctMessages m235.term m238.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_815) (distinctMessages m235.term m249.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_816) (distinctMessages m235.term m179.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_817) (distinctMessages m235.term m239.term (by decide +kernel))
    · exact absurd (e_782.symm.trans e_818) (distinctMessages m235.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_820⟩ | ⟨rfl, e_821⟩ | ⟨rfl, e_822⟩ | ⟨rfl, e_823⟩ | ⟨rfl, e_824⟩ | ⟨rfl, e_825⟩ | ⟨rfl, e_826⟩ | ⟨rfl, e_827⟩ | ⟨rfl, e_828⟩ | ⟨rfl, e_829⟩ | ⟨rfl, e_830⟩ | ⟨rfl, e_831⟩ | ⟨rfl, e_832⟩ | ⟨rfl, e_833⟩ | ⟨rfl, e_834⟩ | ⟨rfl, e_835⟩ | ⟨rfl, e_836⟩ | ⟨rfl, e_837⟩ | ⟨rfl, e_838⟩ | ⟨rfl, e_839⟩ | ⟨rfl, e_840⟩ | ⟨rfl, e_841⟩ | ⟨rfl, e_842⟩ | ⟨rfl, e_843⟩ | ⟨rfl, e_844⟩ | ⟨rfl, e_845⟩ | ⟨rfl, e_846⟩ | ⟨rfl, e_847⟩ | ⟨rfl, e_848⟩ | ⟨rfl, e_849⟩ | ⟨rfl, e_850⟩ | ⟨rfl, e_851⟩ | ⟨rfl, e_852⟩ | ⟨rfl, e_853⟩ | ⟨rfl, e_854⟩ | ⟨rfl, e_855⟩
    · exact absurd (e_819.symm.trans e_820) (distinctMessages m134.term m231.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_821) (distinctMessages m134.term m240.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_822) (distinctMessages m134.term m193.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_823) (distinctMessages m134.term m230.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_824) (distinctMessages m134.term m123.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_825) (distinctMessages m134.term m45.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_826) (distinctMessages m134.term m44.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_827) (distinctMessages m134.term m241.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_828) (distinctMessages m134.term m242.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_829) (distinctMessages m134.term m232.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_830) (distinctMessages m134.term m15.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_831) (distinctMessages m134.term m243.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_832) (distinctMessages m134.term m18.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_833) (distinctMessages m134.term m233.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_834) (distinctMessages m134.term m30.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_835) (distinctMessages m134.term m244.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_836) (distinctMessages m134.term m33.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_837) (distinctMessages m134.term m245.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_838) (distinctMessages m134.term m246.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_839) (distinctMessages m134.term m234.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_840) (distinctMessages m134.term m120.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_841) (distinctMessages m134.term m235.term (by decide +kernel))
    · decide
    · exact absurd (e_819.symm.trans e_843) (distinctMessages m134.term m247.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_844) (distinctMessages m134.term m137.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_845) (distinctMessages m134.term m236.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_846) (distinctMessages m134.term m152.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_847) (distinctMessages m134.term m248.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_848) (distinctMessages m134.term m155.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_849) (distinctMessages m134.term m237.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_850) (distinctMessages m134.term m166.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_851) (distinctMessages m134.term m238.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_852) (distinctMessages m134.term m249.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_853) (distinctMessages m134.term m179.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_854) (distinctMessages m134.term m239.term (by decide +kernel))
    · exact absurd (e_819.symm.trans e_855) (distinctMessages m134.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_857⟩ | ⟨rfl, e_858⟩ | ⟨rfl, e_859⟩ | ⟨rfl, e_860⟩ | ⟨rfl, e_861⟩ | ⟨rfl, e_862⟩ | ⟨rfl, e_863⟩ | ⟨rfl, e_864⟩ | ⟨rfl, e_865⟩ | ⟨rfl, e_866⟩ | ⟨rfl, e_867⟩ | ⟨rfl, e_868⟩ | ⟨rfl, e_869⟩ | ⟨rfl, e_870⟩ | ⟨rfl, e_871⟩ | ⟨rfl, e_872⟩ | ⟨rfl, e_873⟩ | ⟨rfl, e_874⟩ | ⟨rfl, e_875⟩ | ⟨rfl, e_876⟩ | ⟨rfl, e_877⟩ | ⟨rfl, e_878⟩ | ⟨rfl, e_879⟩ | ⟨rfl, e_880⟩ | ⟨rfl, e_881⟩ | ⟨rfl, e_882⟩ | ⟨rfl, e_883⟩ | ⟨rfl, e_884⟩ | ⟨rfl, e_885⟩ | ⟨rfl, e_886⟩ | ⟨rfl, e_887⟩ | ⟨rfl, e_888⟩ | ⟨rfl, e_889⟩ | ⟨rfl, e_890⟩ | ⟨rfl, e_891⟩ | ⟨rfl, e_892⟩
    · exact absurd (e_856.symm.trans e_857) (distinctMessages m247.term m231.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_858) (distinctMessages m247.term m240.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_859) (distinctMessages m247.term m193.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_860) (distinctMessages m247.term m230.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_861) (distinctMessages m247.term m123.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_862) (distinctMessages m247.term m45.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_863) (distinctMessages m247.term m44.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_864) (distinctMessages m247.term m241.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_865) (distinctMessages m247.term m242.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_866) (distinctMessages m247.term m232.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_867) (distinctMessages m247.term m15.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_868) (distinctMessages m247.term m243.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_869) (distinctMessages m247.term m18.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_870) (distinctMessages m247.term m233.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_871) (distinctMessages m247.term m30.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_872) (distinctMessages m247.term m244.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_873) (distinctMessages m247.term m33.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_874) (distinctMessages m247.term m245.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_875) (distinctMessages m247.term m246.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_876) (distinctMessages m247.term m234.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_877) (distinctMessages m247.term m120.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_878) (distinctMessages m247.term m235.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_879) (distinctMessages m247.term m134.term (by decide +kernel))
    · decide
    · exact absurd (e_856.symm.trans e_881) (distinctMessages m247.term m137.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_882) (distinctMessages m247.term m236.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_883) (distinctMessages m247.term m152.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_884) (distinctMessages m247.term m248.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_885) (distinctMessages m247.term m155.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_886) (distinctMessages m247.term m237.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_887) (distinctMessages m247.term m166.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_888) (distinctMessages m247.term m238.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_889) (distinctMessages m247.term m249.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_890) (distinctMessages m247.term m179.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_891) (distinctMessages m247.term m239.term (by decide +kernel))
    · exact absurd (e_856.symm.trans e_892) (distinctMessages m247.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_894⟩ | ⟨rfl, e_895⟩ | ⟨rfl, e_896⟩ | ⟨rfl, e_897⟩ | ⟨rfl, e_898⟩ | ⟨rfl, e_899⟩ | ⟨rfl, e_900⟩ | ⟨rfl, e_901⟩ | ⟨rfl, e_902⟩ | ⟨rfl, e_903⟩ | ⟨rfl, e_904⟩ | ⟨rfl, e_905⟩ | ⟨rfl, e_906⟩ | ⟨rfl, e_907⟩ | ⟨rfl, e_908⟩ | ⟨rfl, e_909⟩ | ⟨rfl, e_910⟩ | ⟨rfl, e_911⟩ | ⟨rfl, e_912⟩ | ⟨rfl, e_913⟩ | ⟨rfl, e_914⟩ | ⟨rfl, e_915⟩ | ⟨rfl, e_916⟩ | ⟨rfl, e_917⟩ | ⟨rfl, e_918⟩ | ⟨rfl, e_919⟩ | ⟨rfl, e_920⟩ | ⟨rfl, e_921⟩ | ⟨rfl, e_922⟩ | ⟨rfl, e_923⟩ | ⟨rfl, e_924⟩ | ⟨rfl, e_925⟩ | ⟨rfl, e_926⟩ | ⟨rfl, e_927⟩ | ⟨rfl, e_928⟩ | ⟨rfl, e_929⟩
    · exact absurd (e_893.symm.trans e_894) (distinctMessages m137.term m231.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_895) (distinctMessages m137.term m240.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_896) (distinctMessages m137.term m193.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_897) (distinctMessages m137.term m230.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_898) (distinctMessages m137.term m123.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_899) (distinctMessages m137.term m45.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_900) (distinctMessages m137.term m44.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_901) (distinctMessages m137.term m241.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_902) (distinctMessages m137.term m242.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_903) (distinctMessages m137.term m232.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_904) (distinctMessages m137.term m15.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_905) (distinctMessages m137.term m243.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_906) (distinctMessages m137.term m18.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_907) (distinctMessages m137.term m233.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_908) (distinctMessages m137.term m30.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_909) (distinctMessages m137.term m244.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_910) (distinctMessages m137.term m33.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_911) (distinctMessages m137.term m245.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_912) (distinctMessages m137.term m246.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_913) (distinctMessages m137.term m234.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_914) (distinctMessages m137.term m120.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_915) (distinctMessages m137.term m235.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_916) (distinctMessages m137.term m134.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_917) (distinctMessages m137.term m247.term (by decide +kernel))
    · decide
    · exact absurd (e_893.symm.trans e_919) (distinctMessages m137.term m236.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_920) (distinctMessages m137.term m152.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_921) (distinctMessages m137.term m248.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_922) (distinctMessages m137.term m155.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_923) (distinctMessages m137.term m237.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_924) (distinctMessages m137.term m166.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_925) (distinctMessages m137.term m238.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_926) (distinctMessages m137.term m249.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_927) (distinctMessages m137.term m179.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_928) (distinctMessages m137.term m239.term (by decide +kernel))
    · exact absurd (e_893.symm.trans e_929) (distinctMessages m137.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_931⟩ | ⟨rfl, e_932⟩ | ⟨rfl, e_933⟩ | ⟨rfl, e_934⟩ | ⟨rfl, e_935⟩ | ⟨rfl, e_936⟩ | ⟨rfl, e_937⟩ | ⟨rfl, e_938⟩ | ⟨rfl, e_939⟩ | ⟨rfl, e_940⟩ | ⟨rfl, e_941⟩ | ⟨rfl, e_942⟩ | ⟨rfl, e_943⟩ | ⟨rfl, e_944⟩ | ⟨rfl, e_945⟩ | ⟨rfl, e_946⟩ | ⟨rfl, e_947⟩ | ⟨rfl, e_948⟩ | ⟨rfl, e_949⟩ | ⟨rfl, e_950⟩ | ⟨rfl, e_951⟩ | ⟨rfl, e_952⟩ | ⟨rfl, e_953⟩ | ⟨rfl, e_954⟩ | ⟨rfl, e_955⟩ | ⟨rfl, e_956⟩ | ⟨rfl, e_957⟩ | ⟨rfl, e_958⟩ | ⟨rfl, e_959⟩ | ⟨rfl, e_960⟩ | ⟨rfl, e_961⟩ | ⟨rfl, e_962⟩ | ⟨rfl, e_963⟩ | ⟨rfl, e_964⟩ | ⟨rfl, e_965⟩ | ⟨rfl, e_966⟩
    · exact absurd (e_930.symm.trans e_931) (distinctMessages m236.term m231.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_932) (distinctMessages m236.term m240.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_933) (distinctMessages m236.term m193.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_934) (distinctMessages m236.term m230.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_935) (distinctMessages m236.term m123.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_936) (distinctMessages m236.term m45.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_937) (distinctMessages m236.term m44.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_938) (distinctMessages m236.term m241.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_939) (distinctMessages m236.term m242.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_940) (distinctMessages m236.term m232.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_941) (distinctMessages m236.term m15.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_942) (distinctMessages m236.term m243.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_943) (distinctMessages m236.term m18.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_944) (distinctMessages m236.term m233.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_945) (distinctMessages m236.term m30.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_946) (distinctMessages m236.term m244.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_947) (distinctMessages m236.term m33.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_948) (distinctMessages m236.term m245.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_949) (distinctMessages m236.term m246.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_950) (distinctMessages m236.term m234.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_951) (distinctMessages m236.term m120.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_952) (distinctMessages m236.term m235.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_953) (distinctMessages m236.term m134.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_954) (distinctMessages m236.term m247.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_955) (distinctMessages m236.term m137.term (by decide +kernel))
    · decide
    · exact absurd (e_930.symm.trans e_957) (distinctMessages m236.term m152.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_958) (distinctMessages m236.term m248.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_959) (distinctMessages m236.term m155.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_960) (distinctMessages m236.term m237.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_961) (distinctMessages m236.term m166.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_962) (distinctMessages m236.term m238.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_963) (distinctMessages m236.term m249.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_964) (distinctMessages m236.term m179.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_965) (distinctMessages m236.term m239.term (by decide +kernel))
    · exact absurd (e_930.symm.trans e_966) (distinctMessages m236.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_968⟩ | ⟨rfl, e_969⟩ | ⟨rfl, e_970⟩ | ⟨rfl, e_971⟩ | ⟨rfl, e_972⟩ | ⟨rfl, e_973⟩ | ⟨rfl, e_974⟩ | ⟨rfl, e_975⟩ | ⟨rfl, e_976⟩ | ⟨rfl, e_977⟩ | ⟨rfl, e_978⟩ | ⟨rfl, e_979⟩ | ⟨rfl, e_980⟩ | ⟨rfl, e_981⟩ | ⟨rfl, e_982⟩ | ⟨rfl, e_983⟩ | ⟨rfl, e_984⟩ | ⟨rfl, e_985⟩ | ⟨rfl, e_986⟩ | ⟨rfl, e_987⟩ | ⟨rfl, e_988⟩ | ⟨rfl, e_989⟩ | ⟨rfl, e_990⟩ | ⟨rfl, e_991⟩ | ⟨rfl, e_992⟩ | ⟨rfl, e_993⟩ | ⟨rfl, e_994⟩ | ⟨rfl, e_995⟩ | ⟨rfl, e_996⟩ | ⟨rfl, e_997⟩ | ⟨rfl, e_998⟩ | ⟨rfl, e_999⟩ | ⟨rfl, e_1000⟩ | ⟨rfl, e_1001⟩ | ⟨rfl, e_1002⟩ | ⟨rfl, e_1003⟩
    · exact absurd (e_967.symm.trans e_968) (distinctMessages m152.term m231.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_969) (distinctMessages m152.term m240.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_970) (distinctMessages m152.term m193.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_971) (distinctMessages m152.term m230.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_972) (distinctMessages m152.term m123.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_973) (distinctMessages m152.term m45.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_974) (distinctMessages m152.term m44.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_975) (distinctMessages m152.term m241.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_976) (distinctMessages m152.term m242.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_977) (distinctMessages m152.term m232.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_978) (distinctMessages m152.term m15.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_979) (distinctMessages m152.term m243.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_980) (distinctMessages m152.term m18.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_981) (distinctMessages m152.term m233.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_982) (distinctMessages m152.term m30.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_983) (distinctMessages m152.term m244.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_984) (distinctMessages m152.term m33.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_985) (distinctMessages m152.term m245.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_986) (distinctMessages m152.term m246.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_987) (distinctMessages m152.term m234.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_988) (distinctMessages m152.term m120.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_989) (distinctMessages m152.term m235.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_990) (distinctMessages m152.term m134.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_991) (distinctMessages m152.term m247.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_992) (distinctMessages m152.term m137.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_993) (distinctMessages m152.term m236.term (by decide +kernel))
    · decide
    · exact absurd (e_967.symm.trans e_995) (distinctMessages m152.term m248.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_996) (distinctMessages m152.term m155.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_997) (distinctMessages m152.term m237.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_998) (distinctMessages m152.term m166.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_999) (distinctMessages m152.term m238.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_1000) (distinctMessages m152.term m249.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_1001) (distinctMessages m152.term m179.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_1002) (distinctMessages m152.term m239.term (by decide +kernel))
    · exact absurd (e_967.symm.trans e_1003) (distinctMessages m152.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1005⟩ | ⟨rfl, e_1006⟩ | ⟨rfl, e_1007⟩ | ⟨rfl, e_1008⟩ | ⟨rfl, e_1009⟩ | ⟨rfl, e_1010⟩ | ⟨rfl, e_1011⟩ | ⟨rfl, e_1012⟩ | ⟨rfl, e_1013⟩ | ⟨rfl, e_1014⟩ | ⟨rfl, e_1015⟩ | ⟨rfl, e_1016⟩ | ⟨rfl, e_1017⟩ | ⟨rfl, e_1018⟩ | ⟨rfl, e_1019⟩ | ⟨rfl, e_1020⟩ | ⟨rfl, e_1021⟩ | ⟨rfl, e_1022⟩ | ⟨rfl, e_1023⟩ | ⟨rfl, e_1024⟩ | ⟨rfl, e_1025⟩ | ⟨rfl, e_1026⟩ | ⟨rfl, e_1027⟩ | ⟨rfl, e_1028⟩ | ⟨rfl, e_1029⟩ | ⟨rfl, e_1030⟩ | ⟨rfl, e_1031⟩ | ⟨rfl, e_1032⟩ | ⟨rfl, e_1033⟩ | ⟨rfl, e_1034⟩ | ⟨rfl, e_1035⟩ | ⟨rfl, e_1036⟩ | ⟨rfl, e_1037⟩ | ⟨rfl, e_1038⟩ | ⟨rfl, e_1039⟩ | ⟨rfl, e_1040⟩
    · exact absurd (e_1004.symm.trans e_1005) (distinctMessages m248.term m231.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1006) (distinctMessages m248.term m240.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1007) (distinctMessages m248.term m193.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1008) (distinctMessages m248.term m230.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1009) (distinctMessages m248.term m123.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1010) (distinctMessages m248.term m45.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1011) (distinctMessages m248.term m44.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1012) (distinctMessages m248.term m241.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1013) (distinctMessages m248.term m242.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1014) (distinctMessages m248.term m232.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1015) (distinctMessages m248.term m15.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1016) (distinctMessages m248.term m243.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1017) (distinctMessages m248.term m18.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1018) (distinctMessages m248.term m233.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1019) (distinctMessages m248.term m30.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1020) (distinctMessages m248.term m244.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1021) (distinctMessages m248.term m33.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1022) (distinctMessages m248.term m245.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1023) (distinctMessages m248.term m246.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1024) (distinctMessages m248.term m234.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1025) (distinctMessages m248.term m120.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1026) (distinctMessages m248.term m235.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1027) (distinctMessages m248.term m134.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1028) (distinctMessages m248.term m247.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1029) (distinctMessages m248.term m137.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1030) (distinctMessages m248.term m236.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1031) (distinctMessages m248.term m152.term (by decide +kernel))
    · decide
    · exact absurd (e_1004.symm.trans e_1033) (distinctMessages m248.term m155.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1034) (distinctMessages m248.term m237.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1035) (distinctMessages m248.term m166.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1036) (distinctMessages m248.term m238.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1037) (distinctMessages m248.term m249.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1038) (distinctMessages m248.term m179.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1039) (distinctMessages m248.term m239.term (by decide +kernel))
    · exact absurd (e_1004.symm.trans e_1040) (distinctMessages m248.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1042⟩ | ⟨rfl, e_1043⟩ | ⟨rfl, e_1044⟩ | ⟨rfl, e_1045⟩ | ⟨rfl, e_1046⟩ | ⟨rfl, e_1047⟩ | ⟨rfl, e_1048⟩ | ⟨rfl, e_1049⟩ | ⟨rfl, e_1050⟩ | ⟨rfl, e_1051⟩ | ⟨rfl, e_1052⟩ | ⟨rfl, e_1053⟩ | ⟨rfl, e_1054⟩ | ⟨rfl, e_1055⟩ | ⟨rfl, e_1056⟩ | ⟨rfl, e_1057⟩ | ⟨rfl, e_1058⟩ | ⟨rfl, e_1059⟩ | ⟨rfl, e_1060⟩ | ⟨rfl, e_1061⟩ | ⟨rfl, e_1062⟩ | ⟨rfl, e_1063⟩ | ⟨rfl, e_1064⟩ | ⟨rfl, e_1065⟩ | ⟨rfl, e_1066⟩ | ⟨rfl, e_1067⟩ | ⟨rfl, e_1068⟩ | ⟨rfl, e_1069⟩ | ⟨rfl, e_1070⟩ | ⟨rfl, e_1071⟩ | ⟨rfl, e_1072⟩ | ⟨rfl, e_1073⟩ | ⟨rfl, e_1074⟩ | ⟨rfl, e_1075⟩ | ⟨rfl, e_1076⟩ | ⟨rfl, e_1077⟩
    · exact absurd (e_1041.symm.trans e_1042) (distinctMessages m155.term m231.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1043) (distinctMessages m155.term m240.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1044) (distinctMessages m155.term m193.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1045) (distinctMessages m155.term m230.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1046) (distinctMessages m155.term m123.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1047) (distinctMessages m155.term m45.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1048) (distinctMessages m155.term m44.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1049) (distinctMessages m155.term m241.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1050) (distinctMessages m155.term m242.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1051) (distinctMessages m155.term m232.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1052) (distinctMessages m155.term m15.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1053) (distinctMessages m155.term m243.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1054) (distinctMessages m155.term m18.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1055) (distinctMessages m155.term m233.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1056) (distinctMessages m155.term m30.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1057) (distinctMessages m155.term m244.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1058) (distinctMessages m155.term m33.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1059) (distinctMessages m155.term m245.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1060) (distinctMessages m155.term m246.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1061) (distinctMessages m155.term m234.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1062) (distinctMessages m155.term m120.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1063) (distinctMessages m155.term m235.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1064) (distinctMessages m155.term m134.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1065) (distinctMessages m155.term m247.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1066) (distinctMessages m155.term m137.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1067) (distinctMessages m155.term m236.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1068) (distinctMessages m155.term m152.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1069) (distinctMessages m155.term m248.term (by decide +kernel))
    · decide
    · exact absurd (e_1041.symm.trans e_1071) (distinctMessages m155.term m237.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1072) (distinctMessages m155.term m166.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1073) (distinctMessages m155.term m238.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1074) (distinctMessages m155.term m249.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1075) (distinctMessages m155.term m179.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1076) (distinctMessages m155.term m239.term (by decide +kernel))
    · exact absurd (e_1041.symm.trans e_1077) (distinctMessages m155.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1079⟩ | ⟨rfl, e_1080⟩ | ⟨rfl, e_1081⟩ | ⟨rfl, e_1082⟩ | ⟨rfl, e_1083⟩ | ⟨rfl, e_1084⟩ | ⟨rfl, e_1085⟩ | ⟨rfl, e_1086⟩ | ⟨rfl, e_1087⟩ | ⟨rfl, e_1088⟩ | ⟨rfl, e_1089⟩ | ⟨rfl, e_1090⟩ | ⟨rfl, e_1091⟩ | ⟨rfl, e_1092⟩ | ⟨rfl, e_1093⟩ | ⟨rfl, e_1094⟩ | ⟨rfl, e_1095⟩ | ⟨rfl, e_1096⟩ | ⟨rfl, e_1097⟩ | ⟨rfl, e_1098⟩ | ⟨rfl, e_1099⟩ | ⟨rfl, e_1100⟩ | ⟨rfl, e_1101⟩ | ⟨rfl, e_1102⟩ | ⟨rfl, e_1103⟩ | ⟨rfl, e_1104⟩ | ⟨rfl, e_1105⟩ | ⟨rfl, e_1106⟩ | ⟨rfl, e_1107⟩ | ⟨rfl, e_1108⟩ | ⟨rfl, e_1109⟩ | ⟨rfl, e_1110⟩ | ⟨rfl, e_1111⟩ | ⟨rfl, e_1112⟩ | ⟨rfl, e_1113⟩ | ⟨rfl, e_1114⟩
    · exact absurd (e_1078.symm.trans e_1079) (distinctMessages m237.term m231.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1080) (distinctMessages m237.term m240.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1081) (distinctMessages m237.term m193.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1082) (distinctMessages m237.term m230.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1083) (distinctMessages m237.term m123.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1084) (distinctMessages m237.term m45.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1085) (distinctMessages m237.term m44.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1086) (distinctMessages m237.term m241.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1087) (distinctMessages m237.term m242.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1088) (distinctMessages m237.term m232.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1089) (distinctMessages m237.term m15.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1090) (distinctMessages m237.term m243.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1091) (distinctMessages m237.term m18.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1092) (distinctMessages m237.term m233.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1093) (distinctMessages m237.term m30.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1094) (distinctMessages m237.term m244.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1095) (distinctMessages m237.term m33.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1096) (distinctMessages m237.term m245.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1097) (distinctMessages m237.term m246.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1098) (distinctMessages m237.term m234.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1099) (distinctMessages m237.term m120.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1100) (distinctMessages m237.term m235.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1101) (distinctMessages m237.term m134.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1102) (distinctMessages m237.term m247.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1103) (distinctMessages m237.term m137.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1104) (distinctMessages m237.term m236.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1105) (distinctMessages m237.term m152.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1106) (distinctMessages m237.term m248.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1107) (distinctMessages m237.term m155.term (by decide +kernel))
    · decide
    · exact absurd (e_1078.symm.trans e_1109) (distinctMessages m237.term m166.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1110) (distinctMessages m237.term m238.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1111) (distinctMessages m237.term m249.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1112) (distinctMessages m237.term m179.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1113) (distinctMessages m237.term m239.term (by decide +kernel))
    · exact absurd (e_1078.symm.trans e_1114) (distinctMessages m237.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1116⟩ | ⟨rfl, e_1117⟩ | ⟨rfl, e_1118⟩ | ⟨rfl, e_1119⟩ | ⟨rfl, e_1120⟩ | ⟨rfl, e_1121⟩ | ⟨rfl, e_1122⟩ | ⟨rfl, e_1123⟩ | ⟨rfl, e_1124⟩ | ⟨rfl, e_1125⟩ | ⟨rfl, e_1126⟩ | ⟨rfl, e_1127⟩ | ⟨rfl, e_1128⟩ | ⟨rfl, e_1129⟩ | ⟨rfl, e_1130⟩ | ⟨rfl, e_1131⟩ | ⟨rfl, e_1132⟩ | ⟨rfl, e_1133⟩ | ⟨rfl, e_1134⟩ | ⟨rfl, e_1135⟩ | ⟨rfl, e_1136⟩ | ⟨rfl, e_1137⟩ | ⟨rfl, e_1138⟩ | ⟨rfl, e_1139⟩ | ⟨rfl, e_1140⟩ | ⟨rfl, e_1141⟩ | ⟨rfl, e_1142⟩ | ⟨rfl, e_1143⟩ | ⟨rfl, e_1144⟩ | ⟨rfl, e_1145⟩ | ⟨rfl, e_1146⟩ | ⟨rfl, e_1147⟩ | ⟨rfl, e_1148⟩ | ⟨rfl, e_1149⟩ | ⟨rfl, e_1150⟩ | ⟨rfl, e_1151⟩
    · exact absurd (e_1115.symm.trans e_1116) (distinctMessages m166.term m231.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1117) (distinctMessages m166.term m240.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1118) (distinctMessages m166.term m193.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1119) (distinctMessages m166.term m230.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1120) (distinctMessages m166.term m123.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1121) (distinctMessages m166.term m45.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1122) (distinctMessages m166.term m44.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1123) (distinctMessages m166.term m241.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1124) (distinctMessages m166.term m242.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1125) (distinctMessages m166.term m232.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1126) (distinctMessages m166.term m15.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1127) (distinctMessages m166.term m243.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1128) (distinctMessages m166.term m18.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1129) (distinctMessages m166.term m233.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1130) (distinctMessages m166.term m30.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1131) (distinctMessages m166.term m244.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1132) (distinctMessages m166.term m33.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1133) (distinctMessages m166.term m245.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1134) (distinctMessages m166.term m246.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1135) (distinctMessages m166.term m234.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1136) (distinctMessages m166.term m120.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1137) (distinctMessages m166.term m235.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1138) (distinctMessages m166.term m134.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1139) (distinctMessages m166.term m247.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1140) (distinctMessages m166.term m137.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1141) (distinctMessages m166.term m236.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1142) (distinctMessages m166.term m152.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1143) (distinctMessages m166.term m248.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1144) (distinctMessages m166.term m155.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1145) (distinctMessages m166.term m237.term (by decide +kernel))
    · decide
    · exact absurd (e_1115.symm.trans e_1147) (distinctMessages m166.term m238.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1148) (distinctMessages m166.term m249.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1149) (distinctMessages m166.term m179.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1150) (distinctMessages m166.term m239.term (by decide +kernel))
    · exact absurd (e_1115.symm.trans e_1151) (distinctMessages m166.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1153⟩ | ⟨rfl, e_1154⟩ | ⟨rfl, e_1155⟩ | ⟨rfl, e_1156⟩ | ⟨rfl, e_1157⟩ | ⟨rfl, e_1158⟩ | ⟨rfl, e_1159⟩ | ⟨rfl, e_1160⟩ | ⟨rfl, e_1161⟩ | ⟨rfl, e_1162⟩ | ⟨rfl, e_1163⟩ | ⟨rfl, e_1164⟩ | ⟨rfl, e_1165⟩ | ⟨rfl, e_1166⟩ | ⟨rfl, e_1167⟩ | ⟨rfl, e_1168⟩ | ⟨rfl, e_1169⟩ | ⟨rfl, e_1170⟩ | ⟨rfl, e_1171⟩ | ⟨rfl, e_1172⟩ | ⟨rfl, e_1173⟩ | ⟨rfl, e_1174⟩ | ⟨rfl, e_1175⟩ | ⟨rfl, e_1176⟩ | ⟨rfl, e_1177⟩ | ⟨rfl, e_1178⟩ | ⟨rfl, e_1179⟩ | ⟨rfl, e_1180⟩ | ⟨rfl, e_1181⟩ | ⟨rfl, e_1182⟩ | ⟨rfl, e_1183⟩ | ⟨rfl, e_1184⟩ | ⟨rfl, e_1185⟩ | ⟨rfl, e_1186⟩ | ⟨rfl, e_1187⟩ | ⟨rfl, e_1188⟩
    · exact absurd (e_1152.symm.trans e_1153) (distinctMessages m238.term m231.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1154) (distinctMessages m238.term m240.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1155) (distinctMessages m238.term m193.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1156) (distinctMessages m238.term m230.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1157) (distinctMessages m238.term m123.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1158) (distinctMessages m238.term m45.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1159) (distinctMessages m238.term m44.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1160) (distinctMessages m238.term m241.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1161) (distinctMessages m238.term m242.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1162) (distinctMessages m238.term m232.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1163) (distinctMessages m238.term m15.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1164) (distinctMessages m238.term m243.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1165) (distinctMessages m238.term m18.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1166) (distinctMessages m238.term m233.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1167) (distinctMessages m238.term m30.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1168) (distinctMessages m238.term m244.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1169) (distinctMessages m238.term m33.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1170) (distinctMessages m238.term m245.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1171) (distinctMessages m238.term m246.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1172) (distinctMessages m238.term m234.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1173) (distinctMessages m238.term m120.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1174) (distinctMessages m238.term m235.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1175) (distinctMessages m238.term m134.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1176) (distinctMessages m238.term m247.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1177) (distinctMessages m238.term m137.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1178) (distinctMessages m238.term m236.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1179) (distinctMessages m238.term m152.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1180) (distinctMessages m238.term m248.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1181) (distinctMessages m238.term m155.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1182) (distinctMessages m238.term m237.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1183) (distinctMessages m238.term m166.term (by decide +kernel))
    · decide
    · exact absurd (e_1152.symm.trans e_1185) (distinctMessages m238.term m249.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1186) (distinctMessages m238.term m179.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1187) (distinctMessages m238.term m239.term (by decide +kernel))
    · exact absurd (e_1152.symm.trans e_1188) (distinctMessages m238.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1190⟩ | ⟨rfl, e_1191⟩ | ⟨rfl, e_1192⟩ | ⟨rfl, e_1193⟩ | ⟨rfl, e_1194⟩ | ⟨rfl, e_1195⟩ | ⟨rfl, e_1196⟩ | ⟨rfl, e_1197⟩ | ⟨rfl, e_1198⟩ | ⟨rfl, e_1199⟩ | ⟨rfl, e_1200⟩ | ⟨rfl, e_1201⟩ | ⟨rfl, e_1202⟩ | ⟨rfl, e_1203⟩ | ⟨rfl, e_1204⟩ | ⟨rfl, e_1205⟩ | ⟨rfl, e_1206⟩ | ⟨rfl, e_1207⟩ | ⟨rfl, e_1208⟩ | ⟨rfl, e_1209⟩ | ⟨rfl, e_1210⟩ | ⟨rfl, e_1211⟩ | ⟨rfl, e_1212⟩ | ⟨rfl, e_1213⟩ | ⟨rfl, e_1214⟩ | ⟨rfl, e_1215⟩ | ⟨rfl, e_1216⟩ | ⟨rfl, e_1217⟩ | ⟨rfl, e_1218⟩ | ⟨rfl, e_1219⟩ | ⟨rfl, e_1220⟩ | ⟨rfl, e_1221⟩ | ⟨rfl, e_1222⟩ | ⟨rfl, e_1223⟩ | ⟨rfl, e_1224⟩ | ⟨rfl, e_1225⟩
    · exact absurd (e_1189.symm.trans e_1190) (distinctMessages m249.term m231.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1191) (distinctMessages m249.term m240.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1192) (distinctMessages m249.term m193.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1193) (distinctMessages m249.term m230.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1194) (distinctMessages m249.term m123.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1195) (distinctMessages m249.term m45.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1196) (distinctMessages m249.term m44.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1197) (distinctMessages m249.term m241.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1198) (distinctMessages m249.term m242.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1199) (distinctMessages m249.term m232.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1200) (distinctMessages m249.term m15.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1201) (distinctMessages m249.term m243.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1202) (distinctMessages m249.term m18.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1203) (distinctMessages m249.term m233.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1204) (distinctMessages m249.term m30.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1205) (distinctMessages m249.term m244.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1206) (distinctMessages m249.term m33.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1207) (distinctMessages m249.term m245.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1208) (distinctMessages m249.term m246.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1209) (distinctMessages m249.term m234.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1210) (distinctMessages m249.term m120.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1211) (distinctMessages m249.term m235.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1212) (distinctMessages m249.term m134.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1213) (distinctMessages m249.term m247.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1214) (distinctMessages m249.term m137.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1215) (distinctMessages m249.term m236.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1216) (distinctMessages m249.term m152.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1217) (distinctMessages m249.term m248.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1218) (distinctMessages m249.term m155.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1219) (distinctMessages m249.term m237.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1220) (distinctMessages m249.term m166.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1221) (distinctMessages m249.term m238.term (by decide +kernel))
    · decide
    · exact absurd (e_1189.symm.trans e_1223) (distinctMessages m249.term m179.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1224) (distinctMessages m249.term m239.term (by decide +kernel))
    · exact absurd (e_1189.symm.trans e_1225) (distinctMessages m249.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1227⟩ | ⟨rfl, e_1228⟩ | ⟨rfl, e_1229⟩ | ⟨rfl, e_1230⟩ | ⟨rfl, e_1231⟩ | ⟨rfl, e_1232⟩ | ⟨rfl, e_1233⟩ | ⟨rfl, e_1234⟩ | ⟨rfl, e_1235⟩ | ⟨rfl, e_1236⟩ | ⟨rfl, e_1237⟩ | ⟨rfl, e_1238⟩ | ⟨rfl, e_1239⟩ | ⟨rfl, e_1240⟩ | ⟨rfl, e_1241⟩ | ⟨rfl, e_1242⟩ | ⟨rfl, e_1243⟩ | ⟨rfl, e_1244⟩ | ⟨rfl, e_1245⟩ | ⟨rfl, e_1246⟩ | ⟨rfl, e_1247⟩ | ⟨rfl, e_1248⟩ | ⟨rfl, e_1249⟩ | ⟨rfl, e_1250⟩ | ⟨rfl, e_1251⟩ | ⟨rfl, e_1252⟩ | ⟨rfl, e_1253⟩ | ⟨rfl, e_1254⟩ | ⟨rfl, e_1255⟩ | ⟨rfl, e_1256⟩ | ⟨rfl, e_1257⟩ | ⟨rfl, e_1258⟩ | ⟨rfl, e_1259⟩ | ⟨rfl, e_1260⟩ | ⟨rfl, e_1261⟩ | ⟨rfl, e_1262⟩
    · exact absurd (e_1226.symm.trans e_1227) (distinctMessages m179.term m231.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1228) (distinctMessages m179.term m240.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1229) (distinctMessages m179.term m193.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1230) (distinctMessages m179.term m230.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1231) (distinctMessages m179.term m123.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1232) (distinctMessages m179.term m45.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1233) (distinctMessages m179.term m44.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1234) (distinctMessages m179.term m241.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1235) (distinctMessages m179.term m242.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1236) (distinctMessages m179.term m232.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1237) (distinctMessages m179.term m15.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1238) (distinctMessages m179.term m243.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1239) (distinctMessages m179.term m18.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1240) (distinctMessages m179.term m233.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1241) (distinctMessages m179.term m30.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1242) (distinctMessages m179.term m244.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1243) (distinctMessages m179.term m33.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1244) (distinctMessages m179.term m245.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1245) (distinctMessages m179.term m246.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1246) (distinctMessages m179.term m234.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1247) (distinctMessages m179.term m120.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1248) (distinctMessages m179.term m235.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1249) (distinctMessages m179.term m134.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1250) (distinctMessages m179.term m247.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1251) (distinctMessages m179.term m137.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1252) (distinctMessages m179.term m236.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1253) (distinctMessages m179.term m152.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1254) (distinctMessages m179.term m248.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1255) (distinctMessages m179.term m155.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1256) (distinctMessages m179.term m237.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1257) (distinctMessages m179.term m166.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1258) (distinctMessages m179.term m238.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1259) (distinctMessages m179.term m249.term (by decide +kernel))
    · decide
    · exact absurd (e_1226.symm.trans e_1261) (distinctMessages m179.term m239.term (by decide +kernel))
    · exact absurd (e_1226.symm.trans e_1262) (distinctMessages m179.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1264⟩ | ⟨rfl, e_1265⟩ | ⟨rfl, e_1266⟩ | ⟨rfl, e_1267⟩ | ⟨rfl, e_1268⟩ | ⟨rfl, e_1269⟩ | ⟨rfl, e_1270⟩ | ⟨rfl, e_1271⟩ | ⟨rfl, e_1272⟩ | ⟨rfl, e_1273⟩ | ⟨rfl, e_1274⟩ | ⟨rfl, e_1275⟩ | ⟨rfl, e_1276⟩ | ⟨rfl, e_1277⟩ | ⟨rfl, e_1278⟩ | ⟨rfl, e_1279⟩ | ⟨rfl, e_1280⟩ | ⟨rfl, e_1281⟩ | ⟨rfl, e_1282⟩ | ⟨rfl, e_1283⟩ | ⟨rfl, e_1284⟩ | ⟨rfl, e_1285⟩ | ⟨rfl, e_1286⟩ | ⟨rfl, e_1287⟩ | ⟨rfl, e_1288⟩ | ⟨rfl, e_1289⟩ | ⟨rfl, e_1290⟩ | ⟨rfl, e_1291⟩ | ⟨rfl, e_1292⟩ | ⟨rfl, e_1293⟩ | ⟨rfl, e_1294⟩ | ⟨rfl, e_1295⟩ | ⟨rfl, e_1296⟩ | ⟨rfl, e_1297⟩ | ⟨rfl, e_1298⟩ | ⟨rfl, e_1299⟩
    · exact absurd (e_1263.symm.trans e_1264) (distinctMessages m239.term m231.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1265) (distinctMessages m239.term m240.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1266) (distinctMessages m239.term m193.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1267) (distinctMessages m239.term m230.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1268) (distinctMessages m239.term m123.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1269) (distinctMessages m239.term m45.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1270) (distinctMessages m239.term m44.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1271) (distinctMessages m239.term m241.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1272) (distinctMessages m239.term m242.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1273) (distinctMessages m239.term m232.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1274) (distinctMessages m239.term m15.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1275) (distinctMessages m239.term m243.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1276) (distinctMessages m239.term m18.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1277) (distinctMessages m239.term m233.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1278) (distinctMessages m239.term m30.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1279) (distinctMessages m239.term m244.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1280) (distinctMessages m239.term m33.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1281) (distinctMessages m239.term m245.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1282) (distinctMessages m239.term m246.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1283) (distinctMessages m239.term m234.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1284) (distinctMessages m239.term m120.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1285) (distinctMessages m239.term m235.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1286) (distinctMessages m239.term m134.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1287) (distinctMessages m239.term m247.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1288) (distinctMessages m239.term m137.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1289) (distinctMessages m239.term m236.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1290) (distinctMessages m239.term m152.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1291) (distinctMessages m239.term m248.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1292) (distinctMessages m239.term m155.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1293) (distinctMessages m239.term m237.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1294) (distinctMessages m239.term m166.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1295) (distinctMessages m239.term m238.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1296) (distinctMessages m239.term m249.term (by decide +kernel))
    · exact absurd (e_1263.symm.trans e_1297) (distinctMessages m239.term m179.term (by decide +kernel))
    · decide
    · exact absurd (e_1263.symm.trans e_1299) (distinctMessages m239.term m190.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_1301⟩ | ⟨rfl, e_1302⟩ | ⟨rfl, e_1303⟩ | ⟨rfl, e_1304⟩ | ⟨rfl, e_1305⟩ | ⟨rfl, e_1306⟩ | ⟨rfl, e_1307⟩ | ⟨rfl, e_1308⟩ | ⟨rfl, e_1309⟩ | ⟨rfl, e_1310⟩ | ⟨rfl, e_1311⟩ | ⟨rfl, e_1312⟩ | ⟨rfl, e_1313⟩ | ⟨rfl, e_1314⟩ | ⟨rfl, e_1315⟩ | ⟨rfl, e_1316⟩ | ⟨rfl, e_1317⟩ | ⟨rfl, e_1318⟩ | ⟨rfl, e_1319⟩ | ⟨rfl, e_1320⟩ | ⟨rfl, e_1321⟩ | ⟨rfl, e_1322⟩ | ⟨rfl, e_1323⟩ | ⟨rfl, e_1324⟩ | ⟨rfl, e_1325⟩ | ⟨rfl, e_1326⟩ | ⟨rfl, e_1327⟩ | ⟨rfl, e_1328⟩ | ⟨rfl, e_1329⟩ | ⟨rfl, e_1330⟩ | ⟨rfl, e_1331⟩ | ⟨rfl, e_1332⟩ | ⟨rfl, e_1333⟩ | ⟨rfl, e_1334⟩ | ⟨rfl, e_1335⟩ | ⟨rfl, e_1336⟩
    · exact absurd (e_1300.symm.trans e_1301) (distinctMessages m190.term m231.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1302) (distinctMessages m190.term m240.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1303) (distinctMessages m190.term m193.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1304) (distinctMessages m190.term m230.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1305) (distinctMessages m190.term m123.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1306) (distinctMessages m190.term m45.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1307) (distinctMessages m190.term m44.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1308) (distinctMessages m190.term m241.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1309) (distinctMessages m190.term m242.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1310) (distinctMessages m190.term m232.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1311) (distinctMessages m190.term m15.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1312) (distinctMessages m190.term m243.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1313) (distinctMessages m190.term m18.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1314) (distinctMessages m190.term m233.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1315) (distinctMessages m190.term m30.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1316) (distinctMessages m190.term m244.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1317) (distinctMessages m190.term m33.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1318) (distinctMessages m190.term m245.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1319) (distinctMessages m190.term m246.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1320) (distinctMessages m190.term m234.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1321) (distinctMessages m190.term m120.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1322) (distinctMessages m190.term m235.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1323) (distinctMessages m190.term m134.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1324) (distinctMessages m190.term m247.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1325) (distinctMessages m190.term m137.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1326) (distinctMessages m190.term m236.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1327) (distinctMessages m190.term m152.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1328) (distinctMessages m190.term m248.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1329) (distinctMessages m190.term m155.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1330) (distinctMessages m190.term m237.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1331) (distinctMessages m190.term m166.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1332) (distinctMessages m190.term m238.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1333) (distinctMessages m190.term m249.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1334) (distinctMessages m190.term m179.term (by decide +kernel))
    · exact absurd (e_1300.symm.trans e_1335) (distinctMessages m190.term m239.term (by decide +kernel))
    · decide

private theorem law_No_Corrupt_to_Corrupt_TLS : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_ClientSP.No_Corrupt_to_Corrupt_TLS.deep := by
  intro θ _
  change (∀ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C → (∀ (msg_S : Message), InDomain sourceTheory.sig .msg msg_S → (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((observed "Client_Starts_TLS" [cls msg_C, cls msg_S, cls msg_id] time_i) ∧ (observed "Compromise_Agent" [cls msg_C] time_j)) ∧ (observed "Compromise_Agent" [cls msg_S] time_k)) → False)))))))
  intro x_1337 _ x_1338 _ x_1339 _ t_1340 t_1341 t_1342
  rintro ⟨⟨h_1343, h_1344⟩, h_1345⟩
  rcases rowsA_Client_Starts_TLS h_1343 with ⟨rfl, e_1346, e_1347, e_1348⟩ | ⟨rfl, e_1371, e_1372, e_1373⟩ | ⟨rfl, e_1385, e_1386, e_1387⟩ | ⟨rfl, e_1399, e_1400, e_1401⟩ | ⟨rfl, e_1413, e_1414, e_1415⟩ | ⟨rfl, e_1438, e_1439, e_1440⟩ | ⟨rfl, e_1452, e_1453, e_1454⟩ | ⟨rfl, e_1477, e_1478, e_1479⟩ | ⟨rfl, e_1491, e_1492, e_1493⟩ | ⟨rfl, e_1516, e_1517, e_1518⟩ | ⟨rfl, e_1541, e_1542, e_1543⟩ | ⟨rfl, e_1566, e_1567, e_1568⟩ | ⟨rfl, e_1591, e_1592, e_1593⟩ | ⟨rfl, e_1616, e_1617, e_1618⟩
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1349⟩ | ⟨rfl, e_1361⟩ | ⟨rfl, e_1362⟩ | ⟨rfl, e_1363⟩ | ⟨rfl, e_1364⟩ | ⟨rfl, e_1365⟩ | ⟨rfl, e_1366⟩ | ⟨rfl, e_1367⟩ | ⟨rfl, e_1368⟩ | ⟨rfl, e_1369⟩ | ⟨rfl, e_1370⟩
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1350⟩ | ⟨rfl, e_1351⟩ | ⟨rfl, e_1352⟩ | ⟨rfl, e_1353⟩ | ⟨rfl, e_1354⟩ | ⟨rfl, e_1355⟩ | ⟨rfl, e_1356⟩ | ⟨rfl, e_1357⟩ | ⟨rfl, e_1358⟩ | ⟨rfl, e_1359⟩ | ⟨rfl, e_1360⟩
      · exact absurd (e_1347.symm.trans e_1350) (distinctMessages m45.term m230.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1351) (distinctMessages m45.term m123.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1352) (distinctMessages m45.term m44.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1353) (distinctMessages m45.term m232.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1354) (distinctMessages m45.term m233.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1355) (distinctMessages m45.term m234.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1356) (distinctMessages m45.term m235.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1357) (distinctMessages m45.term m236.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1358) (distinctMessages m45.term m237.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1359) (distinctMessages m45.term m238.term (by decide +kernel))
      · exact absurd (e_1347.symm.trans e_1360) (distinctMessages m45.term m239.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1361) (distinctMessages m230.term m123.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1362) (distinctMessages m230.term m44.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1363) (distinctMessages m230.term m232.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1364) (distinctMessages m230.term m233.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1365) (distinctMessages m230.term m234.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1366) (distinctMessages m230.term m235.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1367) (distinctMessages m230.term m236.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1368) (distinctMessages m230.term m237.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1369) (distinctMessages m230.term m238.term (by decide +kernel))
    · exact absurd (e_1346.symm.trans e_1370) (distinctMessages m230.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1374⟩ | ⟨rfl, e_1375⟩ | ⟨rfl, e_1376⟩ | ⟨rfl, e_1377⟩ | ⟨rfl, e_1378⟩ | ⟨rfl, e_1379⟩ | ⟨rfl, e_1380⟩ | ⟨rfl, e_1381⟩ | ⟨rfl, e_1382⟩ | ⟨rfl, e_1383⟩ | ⟨rfl, e_1384⟩
    · exact absurd (e_1371.symm.trans e_1374) (distinctMessages m231.term m230.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1375) (distinctMessages m231.term m123.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1376) (distinctMessages m231.term m44.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1377) (distinctMessages m231.term m232.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1378) (distinctMessages m231.term m233.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1379) (distinctMessages m231.term m234.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1380) (distinctMessages m231.term m235.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1381) (distinctMessages m231.term m236.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1382) (distinctMessages m231.term m237.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1383) (distinctMessages m231.term m238.term (by decide +kernel))
    · exact absurd (e_1371.symm.trans e_1384) (distinctMessages m231.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1388⟩ | ⟨rfl, e_1389⟩ | ⟨rfl, e_1390⟩ | ⟨rfl, e_1391⟩ | ⟨rfl, e_1392⟩ | ⟨rfl, e_1393⟩ | ⟨rfl, e_1394⟩ | ⟨rfl, e_1395⟩ | ⟨rfl, e_1396⟩ | ⟨rfl, e_1397⟩ | ⟨rfl, e_1398⟩
    · exact absurd (e_1385.symm.trans e_1388) (distinctMessages m231.term m230.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1389) (distinctMessages m231.term m123.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1390) (distinctMessages m231.term m44.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1391) (distinctMessages m231.term m232.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1392) (distinctMessages m231.term m233.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1393) (distinctMessages m231.term m234.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1394) (distinctMessages m231.term m235.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1395) (distinctMessages m231.term m236.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1396) (distinctMessages m231.term m237.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1397) (distinctMessages m231.term m238.term (by decide +kernel))
    · exact absurd (e_1385.symm.trans e_1398) (distinctMessages m231.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1402⟩ | ⟨rfl, e_1403⟩ | ⟨rfl, e_1404⟩ | ⟨rfl, e_1405⟩ | ⟨rfl, e_1406⟩ | ⟨rfl, e_1407⟩ | ⟨rfl, e_1408⟩ | ⟨rfl, e_1409⟩ | ⟨rfl, e_1410⟩ | ⟨rfl, e_1411⟩ | ⟨rfl, e_1412⟩
    · exact absurd (e_1399.symm.trans e_1402) (distinctMessages m231.term m230.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1403) (distinctMessages m231.term m123.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1404) (distinctMessages m231.term m44.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1405) (distinctMessages m231.term m232.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1406) (distinctMessages m231.term m233.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1407) (distinctMessages m231.term m234.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1408) (distinctMessages m231.term m235.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1409) (distinctMessages m231.term m236.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1410) (distinctMessages m231.term m237.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1411) (distinctMessages m231.term m238.term (by decide +kernel))
    · exact absurd (e_1399.symm.trans e_1412) (distinctMessages m231.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1416⟩ | ⟨rfl, e_1417⟩ | ⟨rfl, e_1418⟩ | ⟨rfl, e_1419⟩ | ⟨rfl, e_1431⟩ | ⟨rfl, e_1432⟩ | ⟨rfl, e_1433⟩ | ⟨rfl, e_1434⟩ | ⟨rfl, e_1435⟩ | ⟨rfl, e_1436⟩ | ⟨rfl, e_1437⟩
    · exact absurd (e_1413.symm.trans e_1416) (distinctMessages m232.term m230.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1417) (distinctMessages m232.term m123.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1418) (distinctMessages m232.term m44.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1420⟩ | ⟨rfl, e_1421⟩ | ⟨rfl, e_1422⟩ | ⟨rfl, e_1423⟩ | ⟨rfl, e_1424⟩ | ⟨rfl, e_1425⟩ | ⟨rfl, e_1426⟩ | ⟨rfl, e_1427⟩ | ⟨rfl, e_1428⟩ | ⟨rfl, e_1429⟩ | ⟨rfl, e_1430⟩
      · exact absurd (e_1414.symm.trans e_1420) (distinctMessages m15.term m230.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1421) (distinctMessages m15.term m123.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1422) (distinctMessages m15.term m44.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1423) (distinctMessages m15.term m232.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1424) (distinctMessages m15.term m233.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1425) (distinctMessages m15.term m234.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1426) (distinctMessages m15.term m235.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1427) (distinctMessages m15.term m236.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1428) (distinctMessages m15.term m237.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1429) (distinctMessages m15.term m238.term (by decide +kernel))
      · exact absurd (e_1414.symm.trans e_1430) (distinctMessages m15.term m239.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1431) (distinctMessages m232.term m233.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1432) (distinctMessages m232.term m234.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1433) (distinctMessages m232.term m235.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1434) (distinctMessages m232.term m236.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1435) (distinctMessages m232.term m237.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1436) (distinctMessages m232.term m238.term (by decide +kernel))
    · exact absurd (e_1413.symm.trans e_1437) (distinctMessages m232.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1441⟩ | ⟨rfl, e_1442⟩ | ⟨rfl, e_1443⟩ | ⟨rfl, e_1444⟩ | ⟨rfl, e_1445⟩ | ⟨rfl, e_1446⟩ | ⟨rfl, e_1447⟩ | ⟨rfl, e_1448⟩ | ⟨rfl, e_1449⟩ | ⟨rfl, e_1450⟩ | ⟨rfl, e_1451⟩
    · exact absurd (e_1438.symm.trans e_1441) (distinctMessages m231.term m230.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1442) (distinctMessages m231.term m123.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1443) (distinctMessages m231.term m44.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1444) (distinctMessages m231.term m232.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1445) (distinctMessages m231.term m233.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1446) (distinctMessages m231.term m234.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1447) (distinctMessages m231.term m235.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1448) (distinctMessages m231.term m236.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1449) (distinctMessages m231.term m237.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1450) (distinctMessages m231.term m238.term (by decide +kernel))
    · exact absurd (e_1438.symm.trans e_1451) (distinctMessages m231.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1455⟩ | ⟨rfl, e_1456⟩ | ⟨rfl, e_1457⟩ | ⟨rfl, e_1458⟩ | ⟨rfl, e_1459⟩ | ⟨rfl, e_1471⟩ | ⟨rfl, e_1472⟩ | ⟨rfl, e_1473⟩ | ⟨rfl, e_1474⟩ | ⟨rfl, e_1475⟩ | ⟨rfl, e_1476⟩
    · exact absurd (e_1452.symm.trans e_1455) (distinctMessages m233.term m230.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1456) (distinctMessages m233.term m123.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1457) (distinctMessages m233.term m44.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1458) (distinctMessages m233.term m232.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1460⟩ | ⟨rfl, e_1461⟩ | ⟨rfl, e_1462⟩ | ⟨rfl, e_1463⟩ | ⟨rfl, e_1464⟩ | ⟨rfl, e_1465⟩ | ⟨rfl, e_1466⟩ | ⟨rfl, e_1467⟩ | ⟨rfl, e_1468⟩ | ⟨rfl, e_1469⟩ | ⟨rfl, e_1470⟩
      · exact absurd (e_1453.symm.trans e_1460) (distinctMessages m30.term m230.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1461) (distinctMessages m30.term m123.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1462) (distinctMessages m30.term m44.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1463) (distinctMessages m30.term m232.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1464) (distinctMessages m30.term m233.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1465) (distinctMessages m30.term m234.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1466) (distinctMessages m30.term m235.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1467) (distinctMessages m30.term m236.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1468) (distinctMessages m30.term m237.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1469) (distinctMessages m30.term m238.term (by decide +kernel))
      · exact absurd (e_1453.symm.trans e_1470) (distinctMessages m30.term m239.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1471) (distinctMessages m233.term m234.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1472) (distinctMessages m233.term m235.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1473) (distinctMessages m233.term m236.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1474) (distinctMessages m233.term m237.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1475) (distinctMessages m233.term m238.term (by decide +kernel))
    · exact absurd (e_1452.symm.trans e_1476) (distinctMessages m233.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1480⟩ | ⟨rfl, e_1481⟩ | ⟨rfl, e_1482⟩ | ⟨rfl, e_1483⟩ | ⟨rfl, e_1484⟩ | ⟨rfl, e_1485⟩ | ⟨rfl, e_1486⟩ | ⟨rfl, e_1487⟩ | ⟨rfl, e_1488⟩ | ⟨rfl, e_1489⟩ | ⟨rfl, e_1490⟩
    · exact absurd (e_1477.symm.trans e_1480) (distinctMessages m120.term m230.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1481) (distinctMessages m120.term m123.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1482) (distinctMessages m120.term m44.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1483) (distinctMessages m120.term m232.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1484) (distinctMessages m120.term m233.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1485) (distinctMessages m120.term m234.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1486) (distinctMessages m120.term m235.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1487) (distinctMessages m120.term m236.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1488) (distinctMessages m120.term m237.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1489) (distinctMessages m120.term m238.term (by decide +kernel))
    · exact absurd (e_1477.symm.trans e_1490) (distinctMessages m120.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1494⟩ | ⟨rfl, e_1495⟩ | ⟨rfl, e_1496⟩ | ⟨rfl, e_1497⟩ | ⟨rfl, e_1498⟩ | ⟨rfl, e_1499⟩ | ⟨rfl, e_1511⟩ | ⟨rfl, e_1512⟩ | ⟨rfl, e_1513⟩ | ⟨rfl, e_1514⟩ | ⟨rfl, e_1515⟩
    · exact absurd (e_1491.symm.trans e_1494) (distinctMessages m234.term m230.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1495) (distinctMessages m234.term m123.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1496) (distinctMessages m234.term m44.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1497) (distinctMessages m234.term m232.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1498) (distinctMessages m234.term m233.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1500⟩ | ⟨rfl, e_1501⟩ | ⟨rfl, e_1502⟩ | ⟨rfl, e_1503⟩ | ⟨rfl, e_1504⟩ | ⟨rfl, e_1505⟩ | ⟨rfl, e_1506⟩ | ⟨rfl, e_1507⟩ | ⟨rfl, e_1508⟩ | ⟨rfl, e_1509⟩ | ⟨rfl, e_1510⟩
      · exact absurd (e_1492.symm.trans e_1500) (distinctMessages m120.term m230.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1501) (distinctMessages m120.term m123.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1502) (distinctMessages m120.term m44.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1503) (distinctMessages m120.term m232.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1504) (distinctMessages m120.term m233.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1505) (distinctMessages m120.term m234.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1506) (distinctMessages m120.term m235.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1507) (distinctMessages m120.term m236.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1508) (distinctMessages m120.term m237.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1509) (distinctMessages m120.term m238.term (by decide +kernel))
      · exact absurd (e_1492.symm.trans e_1510) (distinctMessages m120.term m239.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1511) (distinctMessages m234.term m235.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1512) (distinctMessages m234.term m236.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1513) (distinctMessages m234.term m237.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1514) (distinctMessages m234.term m238.term (by decide +kernel))
    · exact absurd (e_1491.symm.trans e_1515) (distinctMessages m234.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1519⟩ | ⟨rfl, e_1520⟩ | ⟨rfl, e_1521⟩ | ⟨rfl, e_1522⟩ | ⟨rfl, e_1523⟩ | ⟨rfl, e_1524⟩ | ⟨rfl, e_1525⟩ | ⟨rfl, e_1537⟩ | ⟨rfl, e_1538⟩ | ⟨rfl, e_1539⟩ | ⟨rfl, e_1540⟩
    · exact absurd (e_1516.symm.trans e_1519) (distinctMessages m235.term m230.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1520) (distinctMessages m235.term m123.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1521) (distinctMessages m235.term m44.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1522) (distinctMessages m235.term m232.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1523) (distinctMessages m235.term m233.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1524) (distinctMessages m235.term m234.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1526⟩ | ⟨rfl, e_1527⟩ | ⟨rfl, e_1528⟩ | ⟨rfl, e_1529⟩ | ⟨rfl, e_1530⟩ | ⟨rfl, e_1531⟩ | ⟨rfl, e_1532⟩ | ⟨rfl, e_1533⟩ | ⟨rfl, e_1534⟩ | ⟨rfl, e_1535⟩ | ⟨rfl, e_1536⟩
      · exact absurd (e_1517.symm.trans e_1526) (distinctMessages m134.term m230.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1527) (distinctMessages m134.term m123.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1528) (distinctMessages m134.term m44.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1529) (distinctMessages m134.term m232.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1530) (distinctMessages m134.term m233.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1531) (distinctMessages m134.term m234.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1532) (distinctMessages m134.term m235.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1533) (distinctMessages m134.term m236.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1534) (distinctMessages m134.term m237.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1535) (distinctMessages m134.term m238.term (by decide +kernel))
      · exact absurd (e_1517.symm.trans e_1536) (distinctMessages m134.term m239.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1537) (distinctMessages m235.term m236.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1538) (distinctMessages m235.term m237.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1539) (distinctMessages m235.term m238.term (by decide +kernel))
    · exact absurd (e_1516.symm.trans e_1540) (distinctMessages m235.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1544⟩ | ⟨rfl, e_1545⟩ | ⟨rfl, e_1546⟩ | ⟨rfl, e_1547⟩ | ⟨rfl, e_1548⟩ | ⟨rfl, e_1549⟩ | ⟨rfl, e_1550⟩ | ⟨rfl, e_1551⟩ | ⟨rfl, e_1563⟩ | ⟨rfl, e_1564⟩ | ⟨rfl, e_1565⟩
    · exact absurd (e_1541.symm.trans e_1544) (distinctMessages m236.term m230.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1545) (distinctMessages m236.term m123.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1546) (distinctMessages m236.term m44.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1547) (distinctMessages m236.term m232.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1548) (distinctMessages m236.term m233.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1549) (distinctMessages m236.term m234.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1550) (distinctMessages m236.term m235.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1552⟩ | ⟨rfl, e_1553⟩ | ⟨rfl, e_1554⟩ | ⟨rfl, e_1555⟩ | ⟨rfl, e_1556⟩ | ⟨rfl, e_1557⟩ | ⟨rfl, e_1558⟩ | ⟨rfl, e_1559⟩ | ⟨rfl, e_1560⟩ | ⟨rfl, e_1561⟩ | ⟨rfl, e_1562⟩
      · exact absurd (e_1542.symm.trans e_1552) (distinctMessages m152.term m230.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1553) (distinctMessages m152.term m123.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1554) (distinctMessages m152.term m44.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1555) (distinctMessages m152.term m232.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1556) (distinctMessages m152.term m233.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1557) (distinctMessages m152.term m234.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1558) (distinctMessages m152.term m235.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1559) (distinctMessages m152.term m236.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1560) (distinctMessages m152.term m237.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1561) (distinctMessages m152.term m238.term (by decide +kernel))
      · exact absurd (e_1542.symm.trans e_1562) (distinctMessages m152.term m239.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1563) (distinctMessages m236.term m237.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1564) (distinctMessages m236.term m238.term (by decide +kernel))
    · exact absurd (e_1541.symm.trans e_1565) (distinctMessages m236.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1569⟩ | ⟨rfl, e_1570⟩ | ⟨rfl, e_1571⟩ | ⟨rfl, e_1572⟩ | ⟨rfl, e_1573⟩ | ⟨rfl, e_1574⟩ | ⟨rfl, e_1575⟩ | ⟨rfl, e_1576⟩ | ⟨rfl, e_1577⟩ | ⟨rfl, e_1589⟩ | ⟨rfl, e_1590⟩
    · exact absurd (e_1566.symm.trans e_1569) (distinctMessages m237.term m230.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1570) (distinctMessages m237.term m123.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1571) (distinctMessages m237.term m44.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1572) (distinctMessages m237.term m232.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1573) (distinctMessages m237.term m233.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1574) (distinctMessages m237.term m234.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1575) (distinctMessages m237.term m235.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1576) (distinctMessages m237.term m236.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1578⟩ | ⟨rfl, e_1579⟩ | ⟨rfl, e_1580⟩ | ⟨rfl, e_1581⟩ | ⟨rfl, e_1582⟩ | ⟨rfl, e_1583⟩ | ⟨rfl, e_1584⟩ | ⟨rfl, e_1585⟩ | ⟨rfl, e_1586⟩ | ⟨rfl, e_1587⟩ | ⟨rfl, e_1588⟩
      · exact absurd (e_1567.symm.trans e_1578) (distinctMessages m166.term m230.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1579) (distinctMessages m166.term m123.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1580) (distinctMessages m166.term m44.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1581) (distinctMessages m166.term m232.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1582) (distinctMessages m166.term m233.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1583) (distinctMessages m166.term m234.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1584) (distinctMessages m166.term m235.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1585) (distinctMessages m166.term m236.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1586) (distinctMessages m166.term m237.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1587) (distinctMessages m166.term m238.term (by decide +kernel))
      · exact absurd (e_1567.symm.trans e_1588) (distinctMessages m166.term m239.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1589) (distinctMessages m237.term m238.term (by decide +kernel))
    · exact absurd (e_1566.symm.trans e_1590) (distinctMessages m237.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1594⟩ | ⟨rfl, e_1595⟩ | ⟨rfl, e_1596⟩ | ⟨rfl, e_1597⟩ | ⟨rfl, e_1598⟩ | ⟨rfl, e_1599⟩ | ⟨rfl, e_1600⟩ | ⟨rfl, e_1601⟩ | ⟨rfl, e_1602⟩ | ⟨rfl, e_1603⟩ | ⟨rfl, e_1615⟩
    · exact absurd (e_1591.symm.trans e_1594) (distinctMessages m238.term m230.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1595) (distinctMessages m238.term m123.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1596) (distinctMessages m238.term m44.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1597) (distinctMessages m238.term m232.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1598) (distinctMessages m238.term m233.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1599) (distinctMessages m238.term m234.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1600) (distinctMessages m238.term m235.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1601) (distinctMessages m238.term m236.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1602) (distinctMessages m238.term m237.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1604⟩ | ⟨rfl, e_1605⟩ | ⟨rfl, e_1606⟩ | ⟨rfl, e_1607⟩ | ⟨rfl, e_1608⟩ | ⟨rfl, e_1609⟩ | ⟨rfl, e_1610⟩ | ⟨rfl, e_1611⟩ | ⟨rfl, e_1612⟩ | ⟨rfl, e_1613⟩ | ⟨rfl, e_1614⟩
      · exact absurd (e_1592.symm.trans e_1604) (distinctMessages m120.term m230.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1605) (distinctMessages m120.term m123.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1606) (distinctMessages m120.term m44.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1607) (distinctMessages m120.term m232.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1608) (distinctMessages m120.term m233.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1609) (distinctMessages m120.term m234.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1610) (distinctMessages m120.term m235.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1611) (distinctMessages m120.term m236.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1612) (distinctMessages m120.term m237.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1613) (distinctMessages m120.term m238.term (by decide +kernel))
      · exact absurd (e_1592.symm.trans e_1614) (distinctMessages m120.term m239.term (by decide +kernel))
    · exact absurd (e_1591.symm.trans e_1615) (distinctMessages m238.term m239.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_1344 with ⟨rfl, e_1619⟩ | ⟨rfl, e_1620⟩ | ⟨rfl, e_1621⟩ | ⟨rfl, e_1622⟩ | ⟨rfl, e_1623⟩ | ⟨rfl, e_1624⟩ | ⟨rfl, e_1625⟩ | ⟨rfl, e_1626⟩ | ⟨rfl, e_1627⟩ | ⟨rfl, e_1628⟩ | ⟨rfl, e_1629⟩
    · exact absurd (e_1616.symm.trans e_1619) (distinctMessages m239.term m230.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1620) (distinctMessages m239.term m123.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1621) (distinctMessages m239.term m44.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1622) (distinctMessages m239.term m232.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1623) (distinctMessages m239.term m233.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1624) (distinctMessages m239.term m234.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1625) (distinctMessages m239.term m235.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1626) (distinctMessages m239.term m236.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1627) (distinctMessages m239.term m237.term (by decide +kernel))
    · exact absurd (e_1616.symm.trans e_1628) (distinctMessages m239.term m238.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_1345 with ⟨rfl, e_1630⟩ | ⟨rfl, e_1631⟩ | ⟨rfl, e_1632⟩ | ⟨rfl, e_1633⟩ | ⟨rfl, e_1634⟩ | ⟨rfl, e_1635⟩ | ⟨rfl, e_1636⟩ | ⟨rfl, e_1637⟩ | ⟨rfl, e_1638⟩ | ⟨rfl, e_1639⟩ | ⟨rfl, e_1640⟩
      · exact absurd (e_1617.symm.trans e_1630) (distinctMessages m190.term m230.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1631) (distinctMessages m190.term m123.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1632) (distinctMessages m190.term m44.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1633) (distinctMessages m190.term m232.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1634) (distinctMessages m190.term m233.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1635) (distinctMessages m190.term m234.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1636) (distinctMessages m190.term m235.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1637) (distinctMessages m190.term m236.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1638) (distinctMessages m190.term m237.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1639) (distinctMessages m190.term m238.term (by decide +kernel))
      · exact absurd (e_1617.symm.trans e_1640) (distinctMessages m190.term m239.term (by decide +kernel))

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [SAML_signed_norelaystate_weakid_ClientSP.Agent_Initializes_Once.deep, SAML_signed_norelaystate_weakid_ClientSP.No_Corrupt_to_Corrupt_TLS.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_Agent_Initializes_Once
  · exact law_No_Corrupt_to_Corrupt_TLS

theorem refutation : ¬ SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy_Strong := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C → (∀ (msg_S : Message), InDomain sourceTheory.sig .msg msg_S → (∀ (msg_url : Message), InDomain sourceTheory.sig .msg msg_url → (∀ (msg_res : Message), InDomain sourceTheory.sig .msg msg_res → (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), ((observed "Register_Resource_at_SP" [cls msg_C, cls msg_S, cls msg_id, cls msg_res, cls msg_url] time_i) → ((¬ (∃ (time_j : Rat), (observed "K" [cls msg_res] time_j))) ∨ (∃ (time_j : Rat), (observed "Compromise_Agent" [cls msg_S] time_j)))))))))) at claimed
  have h_1641 := claimed m231.term m231.built m120.term m120.built m150.term m150.built m225.term m225.built m67.term m67.built 235
  have h_1642 := h_1641 (by
      exact (hasAction_sound (i := 234) (rep := rep) («as» := witness) (name := "Register_Resource_at_SP") (args := [m231.term, m120.term, m67.term, m225.term, m150.term]) (by decide +kernel)))
  rcases h_1642 with h_1643 | h_1644
  · refine (h_1643 ?_).elim
    refine ⟨465, ?_⟩
    exact (hasAction_sound (i := 464) (rep := rep) («as» := witness) (name := "K") (args := [m225.term]) (by decide +kernel))
  · obtain ⟨t_1645, h_1646⟩ := h_1644
    rcases rowsA_Compromise_Agent h_1646 with ⟨rfl, e_1647⟩ | ⟨rfl, e_1648⟩ | ⟨rfl, e_1649⟩ | ⟨rfl, e_1650⟩ | ⟨rfl, e_1651⟩ | ⟨rfl, e_1652⟩ | ⟨rfl, e_1653⟩ | ⟨rfl, e_1654⟩ | ⟨rfl, e_1655⟩ | ⟨rfl, e_1656⟩ | ⟨rfl, e_1657⟩
    · exact absurd e_1647 (distinctMessages m120.term m230.term (by decide +kernel))
    · exact absurd e_1648 (distinctMessages m120.term m123.term (by decide +kernel))
    · exact absurd e_1649 (distinctMessages m120.term m44.term (by decide +kernel))
    · exact absurd e_1650 (distinctMessages m120.term m232.term (by decide +kernel))
    · exact absurd e_1651 (distinctMessages m120.term m233.term (by decide +kernel))
    · exact absurd e_1652 (distinctMessages m120.term m234.term (by decide +kernel))
    · exact absurd e_1653 (distinctMessages m120.term m235.term (by decide +kernel))
    · exact absurd e_1654 (distinctMessages m120.term m236.term (by decide +kernel))
    · exact absurd e_1655 (distinctMessages m120.term m237.term (by decide +kernel))
    · exact absurd e_1656 (distinctMessages m120.term m238.term (by decide +kernel))
    · exact absurd e_1657 (distinctMessages m120.term m239.term (by decide +kernel))

#tamarin_check_axioms refutation

end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy_Strong
