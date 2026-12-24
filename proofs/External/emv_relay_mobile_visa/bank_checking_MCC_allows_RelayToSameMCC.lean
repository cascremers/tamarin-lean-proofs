import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC
open Tamarin.Semantics GroundExecution
open Mobile_Visa_EMV_with_MagicBytes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := Mobile_Visa_EMV_with_MagicBytes.deep

private def m0 : Value sourceTheory.sig := .pub "?typeP"
private def m1 : Value sourceTheory.sig := .pub "?UN.2"
private def m2 : Value sourceTheory.sig := .pub "?date"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "?currency"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .pub "?country"
private def m7 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m8 : Value sourceTheory.sig := .pub "Low"
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m10 : Value sourceTheory.sig := .pub "$amount.2"
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m12 : Value sourceTheory.sig := .pub "?TTQ"
private def m13 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m14 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m16 : Value sourceTheory.sig := .pub "NoMagicBytes"
private def m17 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "?typeP.2"
private def m20 : Value sourceTheory.sig := .pub "?UN.4"
private def m21 : Value sourceTheory.sig := .pub "?date.2"
private def m22 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m23 : Value sourceTheory.sig := .pub "?currency.2"
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m25 : Value sourceTheory.sig := .pub "?country.2"
private def m26 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m27 : Value sourceTheory.sig := .pub "?value.1"
private def m28 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m29 : Value sourceTheory.sig := .pub "$amount.4"
private def m30 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m31 : Value sourceTheory.sig := .pub "?TTQ.2"
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "MagicBytes"
private def m35 : Value sourceTheory.sig := .app "pair" [m14, m33] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .pub "?typeP.1"
private def m38 : Value sourceTheory.sig := .pub "?UN.3"
private def m39 : Value sourceTheory.sig := .pub "?date.1"
private def m40 : Value sourceTheory.sig := .app "pair" [m37, m38] (by decide)
private def m41 : Value sourceTheory.sig := .pub "?currency.1"
private def m42 : Value sourceTheory.sig := .app "pair" [m39, m40] (by decide)
private def m43 : Value sourceTheory.sig := .pub "?country.1"
private def m44 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m45 : Value sourceTheory.sig := .pub "?value"
private def m46 : Value sourceTheory.sig := .app "pair" [m43, m44] (by decide)
private def m47 : Value sourceTheory.sig := .pub "$amount.3"
private def m48 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m49 : Value sourceTheory.sig := .pub "?TTQ.1"
private def m50 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m49, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m14, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m34, m52] (by decide)
private def m54 : Value sourceTheory.sig := .pub "02"
private def m55 : Value sourceTheory.sig := .pub "$Bank"
private def m56 : Value sourceTheory.sig := .fresh 13
private def m57 : Value sourceTheory.sig := .app "pk" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "$CA.1"
private def m59 : Value sourceTheory.sig := .app "pair" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m55, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m54, m60] (by decide)
private def m62 : Value sourceTheory.sig := .fresh 8
private def m63 : Value sourceTheory.sig := .app "sign" [m61, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m61, m63] (by decide)
private def m65 : Value sourceTheory.sig := .pub "$Bank.1"
private def m66 : Value sourceTheory.sig := .fresh 41
private def m67 : Value sourceTheory.sig := .app "pk" [m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "$CA"
private def m69 : Value sourceTheory.sig := .app "pair" [m67, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m65, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m54, m70] (by decide)
private def m72 : Value sourceTheory.sig := .fresh 36
private def m73 : Value sourceTheory.sig := .app "sign" [m71, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m71, m73] (by decide)
private def m75 : Value sourceTheory.sig := .fresh 66
private def m76 : Value sourceTheory.sig := .pub "noAuth"
private def m77 : Value sourceTheory.sig := .pub "transport"
private def m78 : Value sourceTheory.sig := .pub "EMV"
private def m79 : Value sourceTheory.sig := .pub "?furtherData.1"
private def m80 : Value sourceTheory.sig := .pub "EMVDDA"
private def m81 : Value sourceTheory.sig := .pub "$furtherData.3"
private def m82 : Value sourceTheory.sig := .app "pair" [m80, m81] (by decide)
private def m83 : Value sourceTheory.sig := .pub "AFL"
private def m84 : Value sourceTheory.sig := .fresh 47
private def m85 : Value sourceTheory.sig := .fresh 48
private def m86 : Value sourceTheory.sig := .app "pair" [m84, m85] (by decide)
private def m87 : Value sourceTheory.sig := .pub "IADmobile"
private def m88 : Value sourceTheory.sig := .pub "ARQC"
private def m89 : Value sourceTheory.sig := .app "pair" [m76, m45] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m89, m77] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m88, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m87, m91] (by decide)
private def m93 : Value sourceTheory.sig := .fresh 50
private def m94 : Value sourceTheory.sig := .app "f" [m93, m75] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m75, m92] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m82, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m51, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "MAC" [m94, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m75, m76] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m88, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m98, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m92, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m86, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m83, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m82, m104] (by decide)
private def m106 : Value sourceTheory.sig := .pub "?expDate.1"
private def m107 : Value sourceTheory.sig := .pub "?valueType"
private def m108 : Value sourceTheory.sig := .app "pair" [m76, m107] (by decide)
private def m109 : Value sourceTheory.sig := .pub "?perceivedAppMode"
private def m110 : Value sourceTheory.sig := .pub "?CID"
private def m111 : Value sourceTheory.sig := .app "pair" [m108, m109] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m110, m111] (by decide)
private def m113 : Value sourceTheory.sig := .pub "?ATC.1"
private def m114 : Value sourceTheory.sig := .app "pair" [m113, m76] (by decide)
private def m115 : Value sourceTheory.sig := .pub "?AC"
private def m116 : Value sourceTheory.sig := .app "pair" [m110, m114] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m87, m112] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m115, m116] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m84, m106] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m117, m118] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m119, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m78, m79] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m83, m121] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m122, m123] (by decide)
private def m125 : Value sourceTheory.sig := .fresh 83
private def m126 : Value sourceTheory.sig := .pub "nontransport"
private def m127 : Value sourceTheory.sig := .pub "a"
private def m128 : Value sourceTheory.sig := .pub "b"
private def m129 : Value sourceTheory.sig := .app "country" [m127] (by decide)
private def m130 : Value sourceTheory.sig := .app "currency" [m128] (by decide)
private def m131 : Value sourceTheory.sig := .pub "?furtherData.2"
private def m132 : Value sourceTheory.sig := .pub "$furtherData.4"
private def m133 : Value sourceTheory.sig := .app "pair" [m80, m132] (by decide)
private def m134 : Value sourceTheory.sig := .fresh 19
private def m135 : Value sourceTheory.sig := .fresh 20
private def m136 : Value sourceTheory.sig := .app "pair" [m134, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m76, m27] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m137, m77] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m88, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m87, m139] (by decide)
private def m141 : Value sourceTheory.sig := .fresh 22
private def m142 : Value sourceTheory.sig := .app "f" [m141, m125] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m125, m140] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m133, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m33, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "MAC" [m142, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m125, m76] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m88, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m146, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m140, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m136, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m83, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m133, m152] (by decide)
private def m154 : Value sourceTheory.sig := .pub "?expDate.3"
private def m155 : Value sourceTheory.sig := .pub "?cardValidation"
private def m156 : Value sourceTheory.sig := .app "pair" [m155, m8] (by decide)
private def m157 : Value sourceTheory.sig := .pub "?CID.1"
private def m158 : Value sourceTheory.sig := .app "pair" [m156, m126] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m157, m158] (by decide)
private def m160 : Value sourceTheory.sig := .pub "?ATC.2"
private def m161 : Value sourceTheory.sig := .pub "$amount"
private def m162 : Value sourceTheory.sig := .pub "YYMMDD"
private def m163 : Value sourceTheory.sig := .pub "Purchase"
private def m164 : Value sourceTheory.sig := .fresh 96
private def m165 : Value sourceTheory.sig := .app "pair" [m163, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m162, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m130, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m129, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m8, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m161, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m88, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m14, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m16, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m87, m159] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m78, m131] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m160, m174] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m175, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "f" [m141, m160] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m171, m177] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m160, m155] (by decide)
private def m181 : Value sourceTheory.sig := .app "MAC" [m178, m179] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m157, m180] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m181, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m134, m154] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m174, m183] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m184, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m83, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m175, m187] (by decide)
private def m189 : Value sourceTheory.sig := .pub "$Terminal.3"
private def m190 : Value sourceTheory.sig := .fresh 105
private def m191 : Value sourceTheory.sig := .pub "Visa"
private def m192 : Value sourceTheory.sig := .pub "1"
private def m193 : Value sourceTheory.sig := .app "pair" [m191, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m190, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m174, m126] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m181, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m160, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m171, m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m156, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m175, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m134, m200] (by decide)
private def m202 : Value sourceTheory.sig := .pub "$amount.1"
private def m203 : Value sourceTheory.sig := .fresh 123
private def m204 : Value sourceTheory.sig := .app "pair" [m163, m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m162, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m130, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m129, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m8, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m202, m208] (by decide)
private def m210 : Value sourceTheory.sig := .app "pair" [m88, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m14, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m16, m211] (by decide)
private def m213 : Value sourceTheory.sig := .fresh 32
private def m214 : Value sourceTheory.sig := .pub "Zero_Low"
private def m215 : Value sourceTheory.sig := .pub "Amount"
private def m216 : Value sourceTheory.sig := .app "pair" [m161, m215] (by decide)
private def m217 : Value sourceTheory.sig := .pub "Card"
private def m218 : Value sourceTheory.sig := .app "pair" [m75, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "pair" [m84, m218] (by decide)
private def m220 : Value sourceTheory.sig := .app "pair" [m125, m217] (by decide)
private def m221 : Value sourceTheory.sig := .app "pair" [m134, m220] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m202, m215] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m213, m217] (by decide)
private def m224 : Value sourceTheory.sig := .app "pair" [m134, m223] (by decide)
private def m225 : Value sourceTheory.sig := .pub "Bank"
private def m226 : Value sourceTheory.sig := .app "pair" [m160, m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m134, m226] (by decide)
private def m228 : Value sourceTheory.sig := .pub "CA"
private def m229 : Value sourceTheory.sig := .pub "$Terminal"
private def m230 : Value sourceTheory.sig := .pub "Terminal"
private def m231 : Value sourceTheory.sig := .pub "$Terminal.1"
private def m232 : Value sourceTheory.sig := .pub "$Terminal.2"
private def m233 : Value sourceTheory.sig := .pub "Zero"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "NoMagicBytes",
    publicName sourceTheory "GET_PROCESSING_OPTIONS",
    publicName sourceTheory "?TTQ",
    publicName sourceTheory "$amount.2",
    publicName sourceTheory "Low",
    publicName sourceTheory "?country",
    publicName sourceTheory "?currency",
    publicName sourceTheory "?date",
    publicName sourceTheory "?typeP",
    publicName sourceTheory "?UN.2",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    construct sourceTheory "pair" [m8, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    construct sourceTheory "pair" [m12, m13] (by decide +kernel),
    construct sourceTheory "pair" [m14, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    send sourceTheory m18,
    publicName sourceTheory "MagicBytes",
    publicName sourceTheory "?TTQ.2",
    publicName sourceTheory "$amount.4",
    publicName sourceTheory "?value.1",
    publicName sourceTheory "?country.2",
    publicName sourceTheory "?currency.2",
    publicName sourceTheory "?date.2",
    publicName sourceTheory "?typeP.2",
    publicName sourceTheory "?UN.4",
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    construct sourceTheory "pair" [m21, m22] (by decide +kernel),
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    construct sourceTheory "pair" [m25, m26] (by decide +kernel),
    construct sourceTheory "pair" [m27, m28] (by decide +kernel),
    construct sourceTheory "pair" [m29, m30] (by decide +kernel),
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    construct sourceTheory "pair" [m14, m33] (by decide +kernel),
    construct sourceTheory "pair" [m34, m35] (by decide +kernel),
    send sourceTheory m36,
    publicName sourceTheory "?TTQ.1",
    publicName sourceTheory "$amount.3",
    publicName sourceTheory "?value",
    publicName sourceTheory "?country.1",
    publicName sourceTheory "?currency.1",
    publicName sourceTheory "?date.1",
    publicName sourceTheory "?typeP.1",
    publicName sourceTheory "?UN.3",
    construct sourceTheory "pair" [m37, m38] (by decide +kernel),
    construct sourceTheory "pair" [m39, m40] (by decide +kernel),
    construct sourceTheory "pair" [m41, m42] (by decide +kernel),
    construct sourceTheory "pair" [m43, m44] (by decide +kernel),
    construct sourceTheory "pair" [m45, m46] (by decide +kernel),
    construct sourceTheory "pair" [m47, m48] (by decide +kernel),
    construct sourceTheory "pair" [m49, m50] (by decide +kernel),
    construct sourceTheory "pair" [m14, m51] (by decide +kernel),
    construct sourceTheory "pair" [m34, m52] (by decide +kernel),
    send sourceTheory m53,
    -- Generate_Amount_Low
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 8,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("privkCA", 8)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 13,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("privkBank", 13), ("privkCA", 8)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1")] },
    fresh sourceTheory 19,
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("MK", 22), ("PAN", 19), ("expDate", 20), ("privkBank", 13), ("privkCard", 21)],
        messages := [("certBank", m64)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1")] },
    fresh sourceTheory 32,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 32)] },
    fresh sourceTheory 36,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("privkCA", 36)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 41,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("privkBank", 41), ("privkCA", 36)],
        publicNames := [("Bank", "$Bank.1"), ("CA", "$CA")] },
    fresh sourceTheory 47,
    fresh sourceTheory 48,
    fresh sourceTheory 49,
    fresh sourceTheory 50,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("MK", 50), ("PAN", 47), ("expDate", 48), ("privkBank", 41), ("privkCard", 49)],
        messages := [("certBank", m74)],
        publicNames := [("Bank", "$Bank.1"), ("CA", "$CA")] },
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- computeCVR_Transport
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        messages := [("TTQ", m49), ("UN", m38), ("country", m43), ("currency", m41), ("date", m39), ("typeP", m37), ("value", m45)],
        publicNames := [("amount", "$amount.3")] },
    fresh sourceTheory 66,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 66)] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 50), ("PAN", 47), ("expDate", 48), ("privkCard", 49)],
        messages := [("ATC", m75), ("CDCVM_noCDCVM", m76), ("TTQ", m49), ("UN", m38), ("country", m43), ("currency", m41), ("date", m39), ("perceivedAppMode", m77), ("typeP", m37), ("value", m45), ("valueType", m45)],
        publicNames := [("Bank", "$Bank.1"), ("amount", "$amount.3"), ("furtherData", "$furtherData.3")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "?furtherData.1",
    construct sourceTheory "pair" [m78, m79] (by decide +kernel),
    publicName sourceTheory "AFL",
    observe sourceTheory m105,
    construct sourceTheory "snd" [m105] (by decide +kernel),
    construct sourceTheory "snd" [m104] (by decide +kernel),
    construct sourceTheory "fst" [m103] (by decide +kernel),
    construct sourceTheory "fst" [m86] (by decide +kernel),
    publicName sourceTheory "?expDate.1",
    construct sourceTheory "pair" [m84, m106] (by decide +kernel),
    publicName sourceTheory "IADmobile",
    publicName sourceTheory "?CID",
    publicName sourceTheory "noAuth",
    publicName sourceTheory "?valueType",
    construct sourceTheory "pair" [m76, m107] (by decide +kernel),
    publicName sourceTheory "?perceivedAppMode",
    construct sourceTheory "pair" [m108, m109] (by decide +kernel),
    construct sourceTheory "pair" [m110, m111] (by decide +kernel),
    construct sourceTheory "pair" [m87, m112] (by decide +kernel),
    publicName sourceTheory "?AC",
    publicName sourceTheory "?ATC.1",
    construct sourceTheory "pair" [m113, m76] (by decide +kernel),
    construct sourceTheory "pair" [m110, m114] (by decide +kernel),
    construct sourceTheory "pair" [m115, m116] (by decide +kernel),
    construct sourceTheory "pair" [m117, m118] (by decide +kernel),
    construct sourceTheory "pair" [m119, m120] (by decide +kernel),
    construct sourceTheory "pair" [m83, m121] (by decide +kernel),
    construct sourceTheory "pair" [m122, m123] (by decide +kernel),
    send sourceTheory m124,
    -- Compromise_Bank_Card_ShK
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("MK", 22), ("PAN", 19)],
        publicNames := [("Bank", "$Bank")] },
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- computeCVR_Transport
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        messages := [("TTQ", m31), ("UN", m20), ("country", m25), ("currency", m23), ("date", m21), ("typeP", m19), ("value", m27)],
        publicNames := [("amount", "$amount.4")] },
    fresh sourceTheory 83,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 83)] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 22), ("PAN", 19), ("expDate", 20), ("privkCard", 21)],
        messages := [("ATC", m125), ("CDCVM_noCDCVM", m76), ("TTQ", m31), ("UN", m20), ("country", m25), ("currency", m23), ("date", m21), ("perceivedAppMode", m77), ("typeP", m19), ("value", m27), ("valueType", m27)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount.4"), ("furtherData", "$furtherData.4")] },
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        messages := [("mode", m126), ("optBytes", m16), ("val1", m127), ("val2", m128)],
        publicNames := [("Terminal", "$Terminal.4")] },
    fresh sourceTheory 96,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 96)],
        messages := [("cty", m129), ("curr", m130), ("mode", m126), ("optBytes", m16), ("value", m8)],
        publicNames := [("Terminal", "$Terminal"), ("amount", "$amount")] },
    -- Generate_Amount_Low
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        publicNames := [("amount", "$amount.1")] },
    publicName sourceTheory "?furtherData.2",
    construct sourceTheory "pair" [m78, m131] (by decide +kernel),
    observe sourceTheory m153,
    construct sourceTheory "snd" [m153] (by decide +kernel),
    construct sourceTheory "snd" [m152] (by decide +kernel),
    construct sourceTheory "fst" [m151] (by decide +kernel),
    construct sourceTheory "fst" [m136] (by decide +kernel),
    publicName sourceTheory "?expDate.3",
    construct sourceTheory "pair" [m134, m154] (by decide +kernel),
    publicName sourceTheory "?CID.1",
    publicName sourceTheory "?cardValidation",
    construct sourceTheory "pair" [m155, m8] (by decide +kernel),
    publicName sourceTheory "nontransport",
    construct sourceTheory "pair" [m156, m126] (by decide +kernel),
    construct sourceTheory "pair" [m157, m158] (by decide +kernel),
    construct sourceTheory "pair" [m87, m159] (by decide +kernel),
    observe sourceTheory m141,
    publicName sourceTheory "?ATC.2",
    construct sourceTheory "f" [m141, m160] (by decide +kernel),
    publicName sourceTheory "ARQC",
    publicName sourceTheory "$amount",
    publicName sourceTheory "a",
    construct sourceTheory "country" [m127] (by decide +kernel),
    publicName sourceTheory "b",
    construct sourceTheory "currency" [m128] (by decide +kernel),
    publicName sourceTheory "YYMMDD",
    publicName sourceTheory "Purchase",
    observe sourceTheory m173,
    construct sourceTheory "snd" [m173] (by decide +kernel),
    construct sourceTheory "snd" [m172] (by decide +kernel),
    construct sourceTheory "snd" [m171] (by decide +kernel),
    construct sourceTheory "snd" [m170] (by decide +kernel),
    construct sourceTheory "snd" [m169] (by decide +kernel),
    construct sourceTheory "snd" [m168] (by decide +kernel),
    construct sourceTheory "snd" [m167] (by decide +kernel),
    construct sourceTheory "snd" [m166] (by decide +kernel),
    construct sourceTheory "snd" [m165] (by decide +kernel),
    construct sourceTheory "pair" [m160, m174] (by decide +kernel),
    construct sourceTheory "pair" [m175, m176] (by decide +kernel),
    construct sourceTheory "pair" [m171, m177] (by decide +kernel),
    construct sourceTheory "MAC" [m178, m179] (by decide +kernel),
    construct sourceTheory "pair" [m160, m155] (by decide +kernel),
    construct sourceTheory "pair" [m157, m180] (by decide +kernel),
    construct sourceTheory "pair" [m181, m182] (by decide +kernel),
    construct sourceTheory "pair" [m174, m183] (by decide +kernel),
    construct sourceTheory "pair" [m184, m185] (by decide +kernel),
    construct sourceTheory "pair" [m83, m186] (by decide +kernel),
    construct sourceTheory "pair" [m175, m187] (by decide +kernel),
    send sourceTheory m188,
    fresh sourceTheory 105,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 96), ("channelID", 105)],
        messages := [("AC", m181), ("ATC", m160), ("CDCVM_noCDCVM", m155), ("CID", m157), ("CTQ", m155), ("PAN", m134), ("TTQ", m88), ("amount", m161), ("cty", m129), ("curr", m130), ("date", m162), ("expDate", m154), ("furtherData", m131), ("mode", m126), ("perceivedAppMode", m126), ("pubkBank", m57), ("sign2", m63), ("typeP", m163), ("value", m8), ("valueType", m8)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1"), ("Terminal", "$Terminal.3")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m55), ("S", m189), ("channelID", m194), ("msg", m201)] },
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        messages := [("mode", m126), ("optBytes", m16), ("val1", m127), ("val2", m128)],
        publicNames := [("Terminal", "$Terminal.5")] },
    fresh sourceTheory 123,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 123)],
        messages := [("cty", m129), ("curr", m130), ("mode", m126), ("optBytes", m16), ("value", m8)],
        publicNames := [("Terminal", "$Terminal.1"), ("amount", "$amount.1")] },
    -- computeCVR_Low_NonTransport
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        messages := [("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("typeP", m0)],
        publicNames := [("amount", "$amount.2")] },
    publicName sourceTheory "$amount.1",
    observe sourceTheory m212,
    construct sourceTheory "snd" [m212] (by decide +kernel),
    construct sourceTheory "snd" [m211] (by decide +kernel),
    construct sourceTheory "snd" [m210] (by decide +kernel),
    construct sourceTheory "snd" [m209] (by decide +kernel),
    construct sourceTheory "snd" [m208] (by decide +kernel),
    construct sourceTheory "snd" [m207] (by decide +kernel),
    construct sourceTheory "snd" [m206] (by decide +kernel),
    construct sourceTheory "snd" [m205] (by decide +kernel),
    construct sourceTheory "snd" [m204] (by decide +kernel),
    send sourceTheory m212,
    -- computeCVR_Low_NonTransport
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        messages := [("TTQ", m88), ("UN", m203), ("country", m129), ("currency", m130), ("date", m162), ("typeP", m163)],
        publicNames := [("amount", "$amount.1")] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 22), ("PAN", 19), ("expDate", 20), ("privkCard", 21)],
        messages := [("ATC", m213), ("CDCVM_noCDCVM", m76), ("TTQ", m88), ("UN", m203), ("country", m129), ("currency", m130), ("date", m162), ("perceivedAppMode", m126), ("typeP", m163), ("value", m8), ("valueType", m214)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount.1"), ("furtherData", "$furtherData")] },
    fresh sourceTheory 139,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 123), ("channelID", 139)],
        messages := [("AC", m115), ("ATC", m113), ("CDCVM_noCDCVM", m76), ("CID", m110), ("CTQ", m76), ("PAN", m84), ("TTQ", m88), ("amount", m202), ("cty", m129), ("curr", m130), ("date", m162), ("expDate", m106), ("furtherData", m79), ("mode", m126), ("perceivedAppMode", m109), ("pubkBank", m67), ("sign2", m73), ("typeP", m163), ("value", m8), ("valueType", m107)],
        publicNames := [("Bank", "$Bank.1"), ("CA", "$CA"), ("Terminal", "$Terminal.2")] },
    -- Bank_ChecksMCC_noCheckCVR
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        fresh := [("MK", 22), ("PAN", 19)],
        messages := [("AC", m181), ("AIP", m175), ("ATC", m160), ("CID", m157), ("CVM", m156), ("MCC", m126), ("UN", m164), ("amount", m161), ("cardValidation", m155), ("cardValue", m8), ("channelID", m190), ("cty", m129), ("curr", m130), ("date", m162), ("format", m126), ("typeP", m163), ("value", m8)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal.3")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Got_checkMCC_full {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Got_checkMCC_full" xs q) :
    (q = 200 ∧ xs = [cls m164.term, cls m134.term, cls m8.term, cls m126.term, cls m126.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(200, [m164.term, m134.term, m8.term, m126.term, m126.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Card_PostGPO {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Card_PostGPO" xs q) :
    (q = 83 ∧ xs = [cls m84.term, cls m51.term, cls m45.term, cls m77.term, cls m76.term]) ∨
    (q = 119 ∧ xs = [cls m134.term, cls m33.term, cls m27.term, cls m77.term, cls m76.term]) ∨
    (q = 197 ∧ xs = [cls m134.term, cls m210.term, cls m8.term, cls m126.term, cls m76.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(83, [m84.term, m51.term, m45.term, m77.term, m76.term]), (119, [m134.term, m33.term, m27.term, m77.term, m76.term]), (197, [m134.term, m210.term, m8.term, m126.term, m76.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_ComputeCVR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ComputeCVR" xs q) :
    (q = 80 ∧ xs = [cls m45.term, cls m77.term, cls m76.term]) ∨
    (q = 116 ∧ xs = [cls m27.term, cls m77.term, cls m76.term]) ∨
    (q = 183 ∧ xs = [cls m8.term, cls m126.term, cls m76.term]) ∨
    (q = 196 ∧ xs = [cls m8.term, cls m126.term, cls m76.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(80, [m45.term, m77.term, m76.term]), (116, [m27.term, m77.term, m76.term]), (183, [m8.term, m126.term, m76.term]), (196, [m8.term, m126.term, m76.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 58 ∧ xs = [cls m216.term]) ∨
    (q = 60 ∧ xs = [cls m58.term]) ∨
    (q = 62 ∧ xs = [cls m55.term]) ∨
    (q = 71 ∧ xs = [cls m68.term]) ∨
    (q = 73 ∧ xs = [cls m65.term]) ∨
    (q = 83 ∧ xs = [cls m219.term]) ∨
    (q = 119 ∧ xs = [cls m221.term]) ∨
    (q = 124 ∧ xs = [cls m222.term]) ∨
    (q = 197 ∧ xs = [cls m224.term]) ∨
    (q = 200 ∧ xs = [cls m227.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(58, [m216.term]), (60, [m58.term]), (62, [m55.term]), (71, [m68.term]), (73, [m65.term]), (83, [m219.term]), (119, [m221.term]), (124, [m222.term]), (197, [m224.term]), (200, [m227.term])] at hr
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

private theorem possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" xs q) :
    (q = 123 ∧ xs = [cls m126.term, cls m8.term, cls m126.term]) ∨
    (q = 182 ∧ xs = [cls m126.term, cls m8.term, cls m126.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(123, [m126.term, m8.term, m126.term]), (182, [m126.term, m8.term, m126.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 60 ∧ xs = [cls m58.term, cls m228.term]) ∨
    (q = 62 ∧ xs = [cls m55.term, cls m225.term]) ∨
    (q = 67 ∧ xs = [cls m134.term, cls m217.term]) ∨
    (q = 71 ∧ xs = [cls m68.term, cls m228.term]) ∨
    (q = 73 ∧ xs = [cls m65.term, cls m225.term]) ∨
    (q = 78 ∧ xs = [cls m84.term, cls m217.term]) ∨
    (q = 83 ∧ xs = [cls m84.term, cls m217.term]) ∨
    (q = 119 ∧ xs = [cls m134.term, cls m217.term]) ∨
    (q = 123 ∧ xs = [cls m229.term, cls m230.term]) ∨
    (q = 175 ∧ xs = [cls m189.term, cls m230.term]) ∨
    (q = 182 ∧ xs = [cls m231.term, cls m230.term]) ∨
    (q = 197 ∧ xs = [cls m134.term, cls m217.term]) ∨
    (q = 199 ∧ xs = [cls m232.term, cls m230.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(60, [m58.term, m228.term]), (62, [m55.term, m225.term]), (67, [m134.term, m217.term]), (71, [m68.term, m228.term]), (73, [m65.term, m225.term]), (78, [m84.term, m217.term]), (83, [m84.term, m217.term]), (119, [m134.term, m217.term]), (123, [m229.term, m230.term]), (175, [m189.term, m230.term]), (182, [m231.term, m230.term]), (197, [m134.term, m217.term]), (199, [m232.term, m230.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))

private theorem possibilities_Terminal_AC_in {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_AC_in" xs q) :
    (q = 175 ∧ xs = [cls m171.term, cls m126.term, cls m8.term, cls m155.term]) ∨
    (q = 199 ∧ xs = [cls m210.term, cls m126.term, cls m8.term, cls m76.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(175, [m171.term, m126.term, m8.term, m155.term]), (199, [m210.term, m126.term, m8.term, m76.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Terminal_TTQ_out_full {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_TTQ_out_full" xs q) :
    (q = 123 ∧ xs = [cls m164.term, cls m171.term, cls m126.term, cls m8.term]) ∨
    (q = 182 ∧ xs = [cls m203.term, cls m210.term, cls m126.term, cls m8.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(123, [m164.term, m171.term, m126.term, m8.term]), (182, [m203.term, m210.term, m126.term, m8.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem rowsA_Once {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Once" [a0] q) :
    (q = 58 ∧ a0 = cls m216.term) ∨
    (q = 60 ∧ a0 = cls m58.term) ∨
    (q = 62 ∧ a0 = cls m55.term) ∨
    (q = 71 ∧ a0 = cls m68.term) ∨
    (q = 73 ∧ a0 = cls m65.term) ∨
    (q = 83 ∧ a0 = cls m219.term) ∨
    (q = 119 ∧ a0 = cls m221.term) ∨
    (q = 124 ∧ a0 = cls m222.term) ∨
    (q = 197 ∧ a0 = cls m224.term) ∨
    (q = 200 ∧ a0 = cls m227.term) := by
  rcases possibilities_Once h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))))))

private theorem rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [a0, a1, a2] q) :
    (q = 123 ∧ a0 = cls m126.term ∧ a1 = cls m8.term ∧ a2 = cls m126.term) ∨
    (q = 182 ∧ a0 = cls m126.term ∧ a1 = cls m8.term ∧ a2 = cls m126.term) := by
  rcases possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (⟨hq, e0, e1, e2⟩)

private theorem rowsA_Role {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Role" [a0, a1] q) :
    (q = 60 ∧ a0 = cls m58.term ∧ a1 = cls m228.term) ∨
    (q = 62 ∧ a0 = cls m55.term ∧ a1 = cls m225.term) ∨
    (q = 67 ∧ a0 = cls m134.term ∧ a1 = cls m217.term) ∨
    (q = 71 ∧ a0 = cls m68.term ∧ a1 = cls m228.term) ∨
    (q = 73 ∧ a0 = cls m65.term ∧ a1 = cls m225.term) ∨
    (q = 78 ∧ a0 = cls m84.term ∧ a1 = cls m217.term) ∨
    (q = 83 ∧ a0 = cls m84.term ∧ a1 = cls m217.term) ∨
    (q = 119 ∧ a0 = cls m134.term ∧ a1 = cls m217.term) ∨
    (q = 123 ∧ a0 = cls m229.term ∧ a1 = cls m230.term) ∨
    (q = 175 ∧ a0 = cls m189.term ∧ a1 = cls m230.term) ∨
    (q = 182 ∧ a0 = cls m231.term ∧ a1 = cls m230.term) ∨
    (q = 197 ∧ a0 = cls m134.term ∧ a1 = cls m217.term) ∨
    (q = 199 ∧ a0 = cls m232.term ∧ a1 = cls m230.term) := by
  rcases possibilities_Role h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))

private theorem law_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (time_NOW : Rat), ((observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "nontransport".toUTF8)) ∧ (¬ (EqE sourceTheory.sig.equations msg_x_2 (.pub "Zero".toUTF8)))) ∨ (EqE sourceTheory.sig.equations msg_x_3 (.pub "transport".toUTF8))))))))
  intro x_0 _ x_1 _ x_2 _ t_3
  rintro h_4
  rcases rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h_4 with ⟨rfl, e_5, e_6, e_7⟩ | ⟨rfl, e_9, e_10, e_11⟩
  · refine Or.inl ?_
    refine ⟨?_, ?_⟩
    · exact Msg.cls_eq_iff.mp (e_5.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m126.term = rep.repr (.pub "nontransport".toUTF8))).trans (rep.sound _))))
    · intro h_8
      exact absurd (e_6.symm.trans (Msg.cls_eq_iff.mpr h_8)) (distinctFreeMessages m8.term m233.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · refine Or.inl ?_
    refine ⟨?_, ?_⟩
    · exact Msg.cls_eq_iff.mp (e_9.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m126.term = rep.repr (.pub "nontransport".toUTF8))).trans (rep.sound _))))
    · intro h_12
      exact absurd (e_10.symm.trans (Msg.cls_eq_iff.mpr h_12)) (distinctFreeMessages m8.term m233.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (msg_x_5 : Message), InDomain sourceTheory.sig .msg msg_x_5 → (∀ (msg_x_6 : Message), InDomain sourceTheory.sig .msg msg_x_6 → (∀ (msg_x_7 : Message), InDomain sourceTheory.sig .msg msg_x_7 → (∀ (msg_x_8 : Message), InDomain sourceTheory.sig .msg msg_x_8 → (∀ (msg_x_9 : Message), InDomain sourceTheory.sig .msg msg_x_9 → (∀ (time_NOW : Rat), ((observed "Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4, cls msg_x_5, cls msg_x_6, cls msg_x_7, cls msg_x_8, cls msg_x_9] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_2 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_3 (.pub "Zero".toUTF8)))) ∨ (((EqE sourceTheory.sig.equations msg_x_4 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_5 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_6 (.pub "Low".toUTF8)))) ∨ ((EqE sourceTheory.sig.equations msg_x_7 (.pub "Auth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_8 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_9 (.pub "High".toUTF8)))))))))))))))))
  intro x_13 _ x_14 _ x_15 _ x_16 _ x_17 _ x_18 _ x_19 _ x_20 _ x_21 _ t_22
  rintro h_23
  exact (absent (steps := witness) (f := _) (by rfl) h_23).elim

private theorem law_Restr_Bank_checkCVR_noCheckMCC_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (time_NOW : Rat), ((observed "Restr_Bank_checkCVR_noCheckMCC_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_2 (.pub "noAuth".toUTF8))) ∨ ((EqE sourceTheory.sig.equations msg_x_3 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_4 (.pub "Auth".toUTF8))))))))))
  intro x_24 _ x_25 _ x_26 _ x_27 _ t_28
  rintro h_29
  exact (absent (steps := witness) (f := _) (by rfl) h_29).elim

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (time_i : Rat), ((observed "Eq" [cls msg_a, cls msg_b] time_i) → (EqE sourceTheory.sig.equations msg_a msg_b)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "NEq" [cls msg_a, cls msg_a] time_i) → False)))
  intro x_30 _ t_31
  rintro h_32
  exact (absent (steps := witness) (f := _) (by rfl) h_32).elim

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro x_33 _ t_34 t_35
  rintro ⟨h_36, h_37⟩
  rcases rowsA_Once h_36 with ⟨rfl, e_38⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_71⟩ | ⟨rfl, e_82⟩ | ⟨rfl, e_93⟩ | ⟨rfl, e_104⟩ | ⟨rfl, e_115⟩ | ⟨rfl, e_126⟩ | ⟨rfl, e_137⟩
  · rcases rowsA_Once h_37 with ⟨rfl, e_39⟩ | ⟨rfl, e_40⟩ | ⟨rfl, e_41⟩ | ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩ | ⟨rfl, e_46⟩ | ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩
    · decide
    · exact absurd (e_38.symm.trans e_40) (distinctFreeMessages m216.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_41) (distinctFreeMessages m216.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_42) (distinctFreeMessages m216.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_43) (distinctFreeMessages m216.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_44) (distinctFreeMessages m216.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_45) (distinctFreeMessages m216.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_46) (distinctFreeMessages m216.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_47) (distinctFreeMessages m216.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_38.symm.trans e_48) (distinctFreeMessages m216.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩ | ⟨rfl, e_52⟩ | ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩ | ⟨rfl, e_58⟩ | ⟨rfl, e_59⟩
    · exact absurd (e_49.symm.trans e_50) (distinctFreeMessages m58.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_49.symm.trans e_52) (distinctFreeMessages m58.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_53) (distinctFreeMessages m58.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_54) (distinctFreeMessages m58.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_55) (distinctFreeMessages m58.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_56) (distinctFreeMessages m58.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_57) (distinctFreeMessages m58.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_58) (distinctFreeMessages m58.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_49.symm.trans e_59) (distinctFreeMessages m58.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩ | ⟨rfl, e_64⟩ | ⟨rfl, e_65⟩ | ⟨rfl, e_66⟩ | ⟨rfl, e_67⟩ | ⟨rfl, e_68⟩ | ⟨rfl, e_69⟩ | ⟨rfl, e_70⟩
    · exact absurd (e_60.symm.trans e_61) (distinctFreeMessages m55.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_62) (distinctFreeMessages m55.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_60.symm.trans e_64) (distinctFreeMessages m55.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_65) (distinctFreeMessages m55.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_66) (distinctFreeMessages m55.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_67) (distinctFreeMessages m55.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_68) (distinctFreeMessages m55.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_69) (distinctFreeMessages m55.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_60.symm.trans e_70) (distinctFreeMessages m55.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_72⟩ | ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩ | ⟨rfl, e_76⟩ | ⟨rfl, e_77⟩ | ⟨rfl, e_78⟩ | ⟨rfl, e_79⟩ | ⟨rfl, e_80⟩ | ⟨rfl, e_81⟩
    · exact absurd (e_71.symm.trans e_72) (distinctFreeMessages m68.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_73) (distinctFreeMessages m68.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_74) (distinctFreeMessages m68.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_71.symm.trans e_76) (distinctFreeMessages m68.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_77) (distinctFreeMessages m68.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_78) (distinctFreeMessages m68.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_79) (distinctFreeMessages m68.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_80) (distinctFreeMessages m68.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_81) (distinctFreeMessages m68.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_83⟩ | ⟨rfl, e_84⟩ | ⟨rfl, e_85⟩ | ⟨rfl, e_86⟩ | ⟨rfl, e_87⟩ | ⟨rfl, e_88⟩ | ⟨rfl, e_89⟩ | ⟨rfl, e_90⟩ | ⟨rfl, e_91⟩ | ⟨rfl, e_92⟩
    · exact absurd (e_82.symm.trans e_83) (distinctFreeMessages m65.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_84) (distinctFreeMessages m65.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_85) (distinctFreeMessages m65.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_86) (distinctFreeMessages m65.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_82.symm.trans e_88) (distinctFreeMessages m65.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_89) (distinctFreeMessages m65.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_90) (distinctFreeMessages m65.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_91) (distinctFreeMessages m65.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_82.symm.trans e_92) (distinctFreeMessages m65.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_94⟩ | ⟨rfl, e_95⟩ | ⟨rfl, e_96⟩ | ⟨rfl, e_97⟩ | ⟨rfl, e_98⟩ | ⟨rfl, e_99⟩ | ⟨rfl, e_100⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_102⟩ | ⟨rfl, e_103⟩
    · exact absurd (e_93.symm.trans e_94) (distinctFreeMessages m219.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_95) (distinctFreeMessages m219.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_96) (distinctFreeMessages m219.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_97) (distinctFreeMessages m219.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_98) (distinctFreeMessages m219.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_93.symm.trans e_100) (distinctFreeMessages m219.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_101) (distinctFreeMessages m219.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_102) (distinctFreeMessages m219.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_93.symm.trans e_103) (distinctFreeMessages m219.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩ | ⟨rfl, e_112⟩ | ⟨rfl, e_113⟩ | ⟨rfl, e_114⟩
    · exact absurd (e_104.symm.trans e_105) (distinctFreeMessages m221.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_106) (distinctFreeMessages m221.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_107) (distinctFreeMessages m221.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_108) (distinctFreeMessages m221.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_109) (distinctFreeMessages m221.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_110) (distinctFreeMessages m221.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_104.symm.trans e_112) (distinctFreeMessages m221.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_113) (distinctFreeMessages m221.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_104.symm.trans e_114) (distinctFreeMessages m221.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_116⟩ | ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩ | ⟨rfl, e_125⟩
    · exact absurd (e_115.symm.trans e_116) (distinctFreeMessages m222.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_117) (distinctFreeMessages m222.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_118) (distinctFreeMessages m222.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_119) (distinctFreeMessages m222.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_120) (distinctFreeMessages m222.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_121) (distinctFreeMessages m222.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_122) (distinctFreeMessages m222.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_115.symm.trans e_124) (distinctFreeMessages m222.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_115.symm.trans e_125) (distinctFreeMessages m222.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_136⟩
    · exact absurd (e_126.symm.trans e_127) (distinctFreeMessages m224.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_128) (distinctFreeMessages m224.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_129) (distinctFreeMessages m224.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_130) (distinctFreeMessages m224.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_131) (distinctFreeMessages m224.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_132) (distinctFreeMessages m224.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_133) (distinctFreeMessages m224.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_126.symm.trans e_134) (distinctFreeMessages m224.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_126.symm.trans e_136) (distinctFreeMessages m224.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_37 with ⟨rfl, e_138⟩ | ⟨rfl, e_139⟩ | ⟨rfl, e_140⟩ | ⟨rfl, e_141⟩ | ⟨rfl, e_142⟩ | ⟨rfl, e_143⟩ | ⟨rfl, e_144⟩ | ⟨rfl, e_145⟩ | ⟨rfl, e_146⟩ | ⟨rfl, e_147⟩
    · exact absurd (e_137.symm.trans e_138) (distinctFreeMessages m227.term m216.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_139) (distinctFreeMessages m227.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_140) (distinctFreeMessages m227.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_141) (distinctFreeMessages m227.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_142) (distinctFreeMessages m227.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_143) (distinctFreeMessages m227.term m219.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_144) (distinctFreeMessages m227.term m221.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_145) (distinctFreeMessages m227.term m222.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_137.symm.trans e_146) (distinctFreeMessages m227.term m224.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro x_148 _ x_149 _ x_150 _ t_151 t_152
  rintro ⟨h_153, h_154⟩
  rcases rowsA_Role h_153 with ⟨rfl, e_155, e_156⟩ | ⟨rfl, e_183, e_184⟩ | ⟨rfl, e_211, e_212⟩ | ⟨rfl, e_239, e_240⟩ | ⟨rfl, e_267, e_268⟩ | ⟨rfl, e_295, e_296⟩ | ⟨rfl, e_323, e_324⟩ | ⟨rfl, e_351, e_352⟩ | ⟨rfl, e_379, e_380⟩ | ⟨rfl, e_407, e_408⟩ | ⟨rfl, e_435, e_436⟩ | ⟨rfl, e_463, e_464⟩ | ⟨rfl, e_491, e_492⟩
  · rcases rowsA_Role h_154 with ⟨rfl, e_157, e_158⟩ | ⟨rfl, e_159, e_160⟩ | ⟨rfl, e_161, e_162⟩ | ⟨rfl, e_163, e_164⟩ | ⟨rfl, e_165, e_166⟩ | ⟨rfl, e_167, e_168⟩ | ⟨rfl, e_169, e_170⟩ | ⟨rfl, e_171, e_172⟩ | ⟨rfl, e_173, e_174⟩ | ⟨rfl, e_175, e_176⟩ | ⟨rfl, e_177, e_178⟩ | ⟨rfl, e_179, e_180⟩ | ⟨rfl, e_181, e_182⟩
    · exact Msg.cls_eq_iff.mp (e_156.trans e_158.symm)
    · exact absurd (e_155.symm.trans e_159) (distinctFreeMessages m58.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_161) (distinctFreeMessages m58.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_163) (distinctFreeMessages m58.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_165) (distinctFreeMessages m58.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_167) (distinctFreeMessages m58.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_169) (distinctFreeMessages m58.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_171) (distinctFreeMessages m58.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_173) (distinctFreeMessages m58.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_175) (distinctFreeMessages m58.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_177) (distinctFreeMessages m58.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_179) (distinctFreeMessages m58.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_155.symm.trans e_181) (distinctFreeMessages m58.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_185, e_186⟩ | ⟨rfl, e_187, e_188⟩ | ⟨rfl, e_189, e_190⟩ | ⟨rfl, e_191, e_192⟩ | ⟨rfl, e_193, e_194⟩ | ⟨rfl, e_195, e_196⟩ | ⟨rfl, e_197, e_198⟩ | ⟨rfl, e_199, e_200⟩ | ⟨rfl, e_201, e_202⟩ | ⟨rfl, e_203, e_204⟩ | ⟨rfl, e_205, e_206⟩ | ⟨rfl, e_207, e_208⟩ | ⟨rfl, e_209, e_210⟩
    · exact absurd (e_183.symm.trans e_185) (distinctFreeMessages m55.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_184.trans e_188.symm)
    · exact absurd (e_183.symm.trans e_189) (distinctFreeMessages m55.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_191) (distinctFreeMessages m55.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_193) (distinctFreeMessages m55.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_195) (distinctFreeMessages m55.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_197) (distinctFreeMessages m55.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_199) (distinctFreeMessages m55.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_201) (distinctFreeMessages m55.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_203) (distinctFreeMessages m55.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_205) (distinctFreeMessages m55.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_207) (distinctFreeMessages m55.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_183.symm.trans e_209) (distinctFreeMessages m55.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_213, e_214⟩ | ⟨rfl, e_215, e_216⟩ | ⟨rfl, e_217, e_218⟩ | ⟨rfl, e_219, e_220⟩ | ⟨rfl, e_221, e_222⟩ | ⟨rfl, e_223, e_224⟩ | ⟨rfl, e_225, e_226⟩ | ⟨rfl, e_227, e_228⟩ | ⟨rfl, e_229, e_230⟩ | ⟨rfl, e_231, e_232⟩ | ⟨rfl, e_233, e_234⟩ | ⟨rfl, e_235, e_236⟩ | ⟨rfl, e_237, e_238⟩
    · exact absurd (e_211.symm.trans e_213) (distinctFreeMessages m134.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_215) (distinctFreeMessages m134.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_212.trans e_218.symm)
    · exact absurd (e_211.symm.trans e_219) (distinctFreeMessages m134.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_221) (distinctFreeMessages m134.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_223) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_225) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_212.trans e_228.symm)
    · exact absurd (e_211.symm.trans e_229) (distinctFreeMessages m134.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_231) (distinctFreeMessages m134.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_211.symm.trans e_233) (distinctFreeMessages m134.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_212.trans e_236.symm)
    · exact absurd (e_211.symm.trans e_237) (distinctFreeMessages m134.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_241, e_242⟩ | ⟨rfl, e_243, e_244⟩ | ⟨rfl, e_245, e_246⟩ | ⟨rfl, e_247, e_248⟩ | ⟨rfl, e_249, e_250⟩ | ⟨rfl, e_251, e_252⟩ | ⟨rfl, e_253, e_254⟩ | ⟨rfl, e_255, e_256⟩ | ⟨rfl, e_257, e_258⟩ | ⟨rfl, e_259, e_260⟩ | ⟨rfl, e_261, e_262⟩ | ⟨rfl, e_263, e_264⟩ | ⟨rfl, e_265, e_266⟩
    · exact absurd (e_239.symm.trans e_241) (distinctFreeMessages m68.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_243) (distinctFreeMessages m68.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_245) (distinctFreeMessages m68.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_240.trans e_248.symm)
    · exact absurd (e_239.symm.trans e_249) (distinctFreeMessages m68.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_251) (distinctFreeMessages m68.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_253) (distinctFreeMessages m68.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_255) (distinctFreeMessages m68.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_257) (distinctFreeMessages m68.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_259) (distinctFreeMessages m68.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_261) (distinctFreeMessages m68.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_263) (distinctFreeMessages m68.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_239.symm.trans e_265) (distinctFreeMessages m68.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_269, e_270⟩ | ⟨rfl, e_271, e_272⟩ | ⟨rfl, e_273, e_274⟩ | ⟨rfl, e_275, e_276⟩ | ⟨rfl, e_277, e_278⟩ | ⟨rfl, e_279, e_280⟩ | ⟨rfl, e_281, e_282⟩ | ⟨rfl, e_283, e_284⟩ | ⟨rfl, e_285, e_286⟩ | ⟨rfl, e_287, e_288⟩ | ⟨rfl, e_289, e_290⟩ | ⟨rfl, e_291, e_292⟩ | ⟨rfl, e_293, e_294⟩
    · exact absurd (e_267.symm.trans e_269) (distinctFreeMessages m65.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_271) (distinctFreeMessages m65.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_273) (distinctFreeMessages m65.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_275) (distinctFreeMessages m65.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_268.trans e_278.symm)
    · exact absurd (e_267.symm.trans e_279) (distinctFreeMessages m65.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_281) (distinctFreeMessages m65.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_283) (distinctFreeMessages m65.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_285) (distinctFreeMessages m65.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_287) (distinctFreeMessages m65.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_289) (distinctFreeMessages m65.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_291) (distinctFreeMessages m65.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_267.symm.trans e_293) (distinctFreeMessages m65.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_297, e_298⟩ | ⟨rfl, e_299, e_300⟩ | ⟨rfl, e_301, e_302⟩ | ⟨rfl, e_303, e_304⟩ | ⟨rfl, e_305, e_306⟩ | ⟨rfl, e_307, e_308⟩ | ⟨rfl, e_309, e_310⟩ | ⟨rfl, e_311, e_312⟩ | ⟨rfl, e_313, e_314⟩ | ⟨rfl, e_315, e_316⟩ | ⟨rfl, e_317, e_318⟩ | ⟨rfl, e_319, e_320⟩ | ⟨rfl, e_321, e_322⟩
    · exact absurd (e_295.symm.trans e_297) (distinctFreeMessages m84.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_299) (distinctFreeMessages m84.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_301) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_303) (distinctFreeMessages m84.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_305) (distinctFreeMessages m84.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_296.trans e_308.symm)
    · exact Msg.cls_eq_iff.mp (e_296.trans e_310.symm)
    · exact absurd (e_295.symm.trans e_311) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_313) (distinctFreeMessages m84.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_315) (distinctFreeMessages m84.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_317) (distinctFreeMessages m84.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_319) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_295.symm.trans e_321) (distinctFreeMessages m84.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_325, e_326⟩ | ⟨rfl, e_327, e_328⟩ | ⟨rfl, e_329, e_330⟩ | ⟨rfl, e_331, e_332⟩ | ⟨rfl, e_333, e_334⟩ | ⟨rfl, e_335, e_336⟩ | ⟨rfl, e_337, e_338⟩ | ⟨rfl, e_339, e_340⟩ | ⟨rfl, e_341, e_342⟩ | ⟨rfl, e_343, e_344⟩ | ⟨rfl, e_345, e_346⟩ | ⟨rfl, e_347, e_348⟩ | ⟨rfl, e_349, e_350⟩
    · exact absurd (e_323.symm.trans e_325) (distinctFreeMessages m84.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_327) (distinctFreeMessages m84.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_329) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_331) (distinctFreeMessages m84.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_333) (distinctFreeMessages m84.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_324.trans e_336.symm)
    · exact Msg.cls_eq_iff.mp (e_324.trans e_338.symm)
    · exact absurd (e_323.symm.trans e_339) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_341) (distinctFreeMessages m84.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_343) (distinctFreeMessages m84.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_345) (distinctFreeMessages m84.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_347) (distinctFreeMessages m84.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_323.symm.trans e_349) (distinctFreeMessages m84.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_353, e_354⟩ | ⟨rfl, e_355, e_356⟩ | ⟨rfl, e_357, e_358⟩ | ⟨rfl, e_359, e_360⟩ | ⟨rfl, e_361, e_362⟩ | ⟨rfl, e_363, e_364⟩ | ⟨rfl, e_365, e_366⟩ | ⟨rfl, e_367, e_368⟩ | ⟨rfl, e_369, e_370⟩ | ⟨rfl, e_371, e_372⟩ | ⟨rfl, e_373, e_374⟩ | ⟨rfl, e_375, e_376⟩ | ⟨rfl, e_377, e_378⟩
    · exact absurd (e_351.symm.trans e_353) (distinctFreeMessages m134.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_355) (distinctFreeMessages m134.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_352.trans e_358.symm)
    · exact absurd (e_351.symm.trans e_359) (distinctFreeMessages m134.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_361) (distinctFreeMessages m134.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_363) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_365) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_352.trans e_368.symm)
    · exact absurd (e_351.symm.trans e_369) (distinctFreeMessages m134.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_371) (distinctFreeMessages m134.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_351.symm.trans e_373) (distinctFreeMessages m134.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_352.trans e_376.symm)
    · exact absurd (e_351.symm.trans e_377) (distinctFreeMessages m134.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_381, e_382⟩ | ⟨rfl, e_383, e_384⟩ | ⟨rfl, e_385, e_386⟩ | ⟨rfl, e_387, e_388⟩ | ⟨rfl, e_389, e_390⟩ | ⟨rfl, e_391, e_392⟩ | ⟨rfl, e_393, e_394⟩ | ⟨rfl, e_395, e_396⟩ | ⟨rfl, e_397, e_398⟩ | ⟨rfl, e_399, e_400⟩ | ⟨rfl, e_401, e_402⟩ | ⟨rfl, e_403, e_404⟩ | ⟨rfl, e_405, e_406⟩
    · exact absurd (e_379.symm.trans e_381) (distinctFreeMessages m229.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_383) (distinctFreeMessages m229.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_385) (distinctFreeMessages m229.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_387) (distinctFreeMessages m229.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_389) (distinctFreeMessages m229.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_391) (distinctFreeMessages m229.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_393) (distinctFreeMessages m229.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_395) (distinctFreeMessages m229.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_380.trans e_398.symm)
    · exact absurd (e_379.symm.trans e_399) (distinctFreeMessages m229.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_401) (distinctFreeMessages m229.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_403) (distinctFreeMessages m229.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_379.symm.trans e_405) (distinctFreeMessages m229.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_409, e_410⟩ | ⟨rfl, e_411, e_412⟩ | ⟨rfl, e_413, e_414⟩ | ⟨rfl, e_415, e_416⟩ | ⟨rfl, e_417, e_418⟩ | ⟨rfl, e_419, e_420⟩ | ⟨rfl, e_421, e_422⟩ | ⟨rfl, e_423, e_424⟩ | ⟨rfl, e_425, e_426⟩ | ⟨rfl, e_427, e_428⟩ | ⟨rfl, e_429, e_430⟩ | ⟨rfl, e_431, e_432⟩ | ⟨rfl, e_433, e_434⟩
    · exact absurd (e_407.symm.trans e_409) (distinctFreeMessages m189.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_411) (distinctFreeMessages m189.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_413) (distinctFreeMessages m189.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_415) (distinctFreeMessages m189.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_417) (distinctFreeMessages m189.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_419) (distinctFreeMessages m189.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_421) (distinctFreeMessages m189.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_423) (distinctFreeMessages m189.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_425) (distinctFreeMessages m189.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_408.trans e_428.symm)
    · exact absurd (e_407.symm.trans e_429) (distinctFreeMessages m189.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_431) (distinctFreeMessages m189.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_407.symm.trans e_433) (distinctFreeMessages m189.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_437, e_438⟩ | ⟨rfl, e_439, e_440⟩ | ⟨rfl, e_441, e_442⟩ | ⟨rfl, e_443, e_444⟩ | ⟨rfl, e_445, e_446⟩ | ⟨rfl, e_447, e_448⟩ | ⟨rfl, e_449, e_450⟩ | ⟨rfl, e_451, e_452⟩ | ⟨rfl, e_453, e_454⟩ | ⟨rfl, e_455, e_456⟩ | ⟨rfl, e_457, e_458⟩ | ⟨rfl, e_459, e_460⟩ | ⟨rfl, e_461, e_462⟩
    · exact absurd (e_435.symm.trans e_437) (distinctFreeMessages m231.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_439) (distinctFreeMessages m231.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_441) (distinctFreeMessages m231.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_443) (distinctFreeMessages m231.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_445) (distinctFreeMessages m231.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_447) (distinctFreeMessages m231.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_449) (distinctFreeMessages m231.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_451) (distinctFreeMessages m231.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_453) (distinctFreeMessages m231.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_455) (distinctFreeMessages m231.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_436.trans e_458.symm)
    · exact absurd (e_435.symm.trans e_459) (distinctFreeMessages m231.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_435.symm.trans e_461) (distinctFreeMessages m231.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_465, e_466⟩ | ⟨rfl, e_467, e_468⟩ | ⟨rfl, e_469, e_470⟩ | ⟨rfl, e_471, e_472⟩ | ⟨rfl, e_473, e_474⟩ | ⟨rfl, e_475, e_476⟩ | ⟨rfl, e_477, e_478⟩ | ⟨rfl, e_479, e_480⟩ | ⟨rfl, e_481, e_482⟩ | ⟨rfl, e_483, e_484⟩ | ⟨rfl, e_485, e_486⟩ | ⟨rfl, e_487, e_488⟩ | ⟨rfl, e_489, e_490⟩
    · exact absurd (e_463.symm.trans e_465) (distinctFreeMessages m134.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_467) (distinctFreeMessages m134.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_464.trans e_470.symm)
    · exact absurd (e_463.symm.trans e_471) (distinctFreeMessages m134.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_473) (distinctFreeMessages m134.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_475) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_477) (distinctFreeMessages m134.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_464.trans e_480.symm)
    · exact absurd (e_463.symm.trans e_481) (distinctFreeMessages m134.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_483) (distinctFreeMessages m134.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_463.symm.trans e_485) (distinctFreeMessages m134.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_464.trans e_488.symm)
    · exact absurd (e_463.symm.trans e_489) (distinctFreeMessages m134.term m232.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_154 with ⟨rfl, e_493, e_494⟩ | ⟨rfl, e_495, e_496⟩ | ⟨rfl, e_497, e_498⟩ | ⟨rfl, e_499, e_500⟩ | ⟨rfl, e_501, e_502⟩ | ⟨rfl, e_503, e_504⟩ | ⟨rfl, e_505, e_506⟩ | ⟨rfl, e_507, e_508⟩ | ⟨rfl, e_509, e_510⟩ | ⟨rfl, e_511, e_512⟩ | ⟨rfl, e_513, e_514⟩ | ⟨rfl, e_515, e_516⟩ | ⟨rfl, e_517, e_518⟩
    · exact absurd (e_491.symm.trans e_493) (distinctFreeMessages m232.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_495) (distinctFreeMessages m232.term m55.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_497) (distinctFreeMessages m232.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_499) (distinctFreeMessages m232.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_501) (distinctFreeMessages m232.term m65.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_503) (distinctFreeMessages m232.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_505) (distinctFreeMessages m232.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_507) (distinctFreeMessages m232.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_509) (distinctFreeMessages m232.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_511) (distinctFreeMessages m232.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_513) (distinctFreeMessages m232.term m231.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_491.symm.trans e_515) (distinctFreeMessages m232.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_492.trans e_518.symm)

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep, Mobile_Visa_EMV_with_MagicBytes.equal.deep, Mobile_Visa_EMV_with_MagicBytes.not_equal.deep, Mobile_Visa_EMV_with_MagicBytes.once.deep, Mobile_Visa_EMV_with_MagicBytes.unique_role.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1
  · exact law_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1
  · exact law_Restr_Bank_checkCVR_noCheckMCC_1
  · exact law_equal
  · exact law_not_equal
  · exact law_once
  · exact law_unique_role

theorem proof : Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 ∧ (∃ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 ∧ (∃ (msg_mode : Message), InDomain sourceTheory.sig .msg msg_mode ∧ (∃ (msg_PAN : Message), InDomain sourceTheory.sig .msg msg_PAN ∧ (∃ (msg_PDOL1 : Message), InDomain sourceTheory.sig .msg msg_PDOL1 ∧ (∃ (msg_PDOL2 : Message), InDomain sourceTheory.sig .msg msg_PDOL2 ∧ (∃ (msg_value : Message), InDomain sourceTheory.sig .msg msg_value ∧ (∃ (msg_CDCVM_noCDCVM1 : Message), InDomain sourceTheory.sig .msg msg_CDCVM_noCDCVM1 ∧ (∃ (msg_formatIAD : Message), InDomain sourceTheory.sig .msg msg_formatIAD ∧ (∃ (msg_mcc : Message), InDomain sourceTheory.sig .msg msg_mcc ∧ (∃ (time_t01 : Rat), (∃ (time_t02 : Rat), (∃ (time_t03 : Rat), (∃ (time_t04 : Rat), (∃ (time_t05 : Rat), (∃ (time_t06 : Rat), ((observed "Terminal_TTQ_out_full" [cls msg_ID1, cls msg_PDOL1, cls msg_mode, cls (.pub "Low".toUTF8)] time_t01) ∧ ((observed "Terminal_TTQ_out_full" [cls msg_ID2, cls msg_PDOL2, cls msg_mode, cls (.pub "Low".toUTF8)] time_t02) ∧ ((observed "ComputeCVR" [cls msg_value, cls msg_mode, cls msg_CDCVM_noCDCVM1] time_t03) ∧ ((observed "Card_PostGPO" [cls msg_PAN, cls msg_PDOL2, cls msg_value, cls msg_mode, cls msg_CDCVM_noCDCVM1] time_t04) ∧ ((observed "Terminal_AC_in" [cls msg_PDOL2, cls msg_mode, cls msg_value, cls msg_CDCVM_noCDCVM1] time_t05) ∧ ((observed "Bank_Got_checkMCC_full" [cls msg_ID1, cls msg_PAN, cls msg_value, cls msg_formatIAD, cls msg_mcc] time_t06) ∧ ((time_t01 < time_t02) ∧ ((time_t02 < time_t03) ∧ ((time_t03 < time_t04) ∧ ((time_t04 < time_t05) ∧ (time_t05 < time_t06)))))))))))))))))))))))))))
  refine ⟨m164.term, m164.built, m203.term, m203.built, m126.term, m126.built, m134.term, m134.built, m171.term, m171.built, m210.term, m210.built, m8.term, m8.built, m76.term, m76.built, m126.term, m126.built, m126.term, m126.built, 123, 182, 183, 197, 199, 200, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 122) (rep := rep) («as» := witness) (name := "Terminal_TTQ_out_full") (args := [m164.term, m171.term, m126.term, (.pub "Low".toUTF8)]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 181) (rep := rep) («as» := witness) (name := "Terminal_TTQ_out_full") (args := [m203.term, m210.term, m126.term, (.pub "Low".toUTF8)]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 182) (rep := rep) («as» := witness) (name := "ComputeCVR") (args := [m8.term, m126.term, m76.term]) (by decide +kernel))
      · refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 196) (rep := rep) («as» := witness) (name := "Card_PostGPO") (args := [m134.term, m210.term, m8.term, m126.term, m76.term]) (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 198) (rep := rep) («as» := witness) (name := "Terminal_AC_in") (args := [m210.term, m126.term, m8.term, m76.term]) (by decide +kernel))
          · refine ⟨?_, ?_⟩
            · exact (hasAction_sound (i := 199) (rep := rep) («as» := witness) (name := "Bank_Got_checkMCC_full") (args := [m164.term, m134.term, m8.term, m126.term, m126.term]) (by decide +kernel))
            · refine ⟨?_, ?_⟩
              · decide
              · refine ⟨?_, ?_⟩
                · decide
                · refine ⟨?_, ?_⟩
                  · decide
                  · refine ⟨?_, ?_⟩
                    · decide
                    · decide

#tamarin_check_axioms proof

end Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC
