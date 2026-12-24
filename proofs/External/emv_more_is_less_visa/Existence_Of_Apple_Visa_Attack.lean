import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack
open Tamarin.Semantics GroundExecution
open Visa_PinPlasticAppleSamsung

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := Visa_PinPlasticAppleSamsung.deep

private def m0 : Value sourceTheory.sig := .pub "someMagic"
private def m1 : Value sourceTheory.sig := .pub "?WUPA"
private def m2 : Value sourceTheory.sig := .pub "VISA_AID"
private def m3 : Value sourceTheory.sig := .pub "READRECORD"
private def m4 : Value sourceTheory.sig := .pub "?cvmReq.1"
private def m5 : Value sourceTheory.sig := .pub "onlineOffline"
private def m6 : Value sourceTheory.sig := .pub "?amount.1"
private def m7 : Value sourceTheory.sig := .pub "?UN.3"
private def m8 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m10 : Value sourceTheory.sig := .pub "GPO"
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?WUPA.1"
private def m14 : Value sourceTheory.sig := .pub "?cvmReq.2"
private def m15 : Value sourceTheory.sig := .pub "?amount.2"
private def m16 : Value sourceTheory.sig := .pub "?UN.4"
private def m17 : Value sourceTheory.sig := .app "pair" [m14, m5] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m10, m19] (by decide)
private def m21 : Value sourceTheory.sig := .pub "?WUPA.2"
private def m22 : Value sourceTheory.sig := .pub "?cvmReq"
private def m23 : Value sourceTheory.sig := .pub "?amount"
private def m24 : Value sourceTheory.sig := .pub "?UN.2"
private def m25 : Value sourceTheory.sig := .app "pair" [m22, m5] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m10, m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "?WUPA.3"
private def m30 : Value sourceTheory.sig := .pub "transit"
private def m31 : Value sourceTheory.sig := .pub "Apple"
private def m32 : Value sourceTheory.sig := .pub "02"
private def m33 : Value sourceTheory.sig := .pub "$Bank"
private def m34 : Value sourceTheory.sig := .fresh 66
private def m35 : Value sourceTheory.sig := .app "pk" [m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "$CA.1"
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m33, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m32, m38] (by decide)
private def m40 : Value sourceTheory.sig := .fresh 61
private def m41 : Value sourceTheory.sig := .app "sign" [m39, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m39, m41] (by decide)
private def m43 : Value sourceTheory.sig := .pub "EMV"
private def m44 : Value sourceTheory.sig := .pub "DDA"
private def m45 : Value sourceTheory.sig := .app "pair" [m43, m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "04"
private def m47 : Value sourceTheory.sig := .fresh 72
private def m48 : Value sourceTheory.sig := .fresh 74
private def m49 : Value sourceTheory.sig := .app "pk" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m49, m33] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m47, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m46, m51] (by decide)
private def m53 : Value sourceTheory.sig := .fresh 55
private def m54 : Value sourceTheory.sig := .app "sign" [m52, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m52, m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 73
private def m57 : Value sourceTheory.sig := .pub "Online_Not_Pin_Req"
private def m58 : Value sourceTheory.sig := .pub "CTQ_CDCVM_not_used"
private def m59 : Value sourceTheory.sig := .app "pair" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .fresh 83
private def m61 : Value sourceTheory.sig := .fresh 94
private def m62 : Value sourceTheory.sig := .app "pk" [m61] (by decide)
private def m63 : Value sourceTheory.sig := .pub "$CA"
private def m64 : Value sourceTheory.sig := .app "pair" [m62, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m33, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m32, m65] (by decide)
private def m67 : Value sourceTheory.sig := .fresh 89
private def m68 : Value sourceTheory.sig := .app "sign" [m66, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m66, m68] (by decide)
private def m70 : Value sourceTheory.sig := .fresh 100
private def m71 : Value sourceTheory.sig := .fresh 102
private def m72 : Value sourceTheory.sig := .app "pk" [m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m72, m33] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m70, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m46, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "sign" [m75, m34] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m75, m76] (by decide)
private def m78 : Value sourceTheory.sig := .fresh 101
private def m79 : Value sourceTheory.sig := .fresh 111
private def m80 : Value sourceTheory.sig := .pub "retail"
private def m81 : Value sourceTheory.sig := .pub "cvm_req"
private def m82 : Value sourceTheory.sig := .app "pair" [m81, m5] (by decide)
private def m83 : Value sourceTheory.sig := .pub "amount_high"
private def m84 : Value sourceTheory.sig := .fresh 134
private def m85 : Value sourceTheory.sig := .app "pair" [m83, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m82, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m10, m86] (by decide)
private def m88 : Value sourceTheory.sig := .fresh 141
private def m89 : Value sourceTheory.sig := .pub "NoCDCVM"
private def m90 : Value sourceTheory.sig := .app "pair" [m31, m89] (by decide)
private def m91 : Value sourceTheory.sig := .fresh 120
private def m92 : Value sourceTheory.sig := .app "aenc" [m91, m78] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m91, m90] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m45, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m27, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "MAC" [m92, m95] (by decide)
private def m97 : Value sourceTheory.sig := .pub "95"
private def m98 : Value sourceTheory.sig := .fresh 121
private def m99 : Value sourceTheory.sig := .app "pair" [m98, m59] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m23, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m24, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m91, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m97, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "h" [m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m91, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m97, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "sign" [m106, m71] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m107, m70] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m59, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m91, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m96, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m90, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m45, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m79, m59] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m69, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m77, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m70, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m60, m59] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m42, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m55, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m47, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m88, m59] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m69, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m77, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m70, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m42, m122] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m77, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m70, m127] (by decide)
private def m129 : Value sourceTheory.sig := .fresh 140
private def m130 : Value sourceTheory.sig := .app "aenc" [m129, m78] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m129, m90] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m45, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m86, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "MAC" [m130, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m83, m122] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m84, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m129, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m97, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "h" [m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m129, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m97, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "sign" [m141, m71] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m142, m70] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m59, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m129, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m134, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m90, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m45, m147] (by decide)
private def m149 : Value sourceTheory.sig := .pub "CTQ_CDCVM_used"
private def m150 : Value sourceTheory.sig := .app "pair" [m57, m149] (by decide)
private def m151 : Value sourceTheory.sig := .pub "?ATC.1"
private def m152 : Value sourceTheory.sig := .app "pair" [m150, m70] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m151, m152] (by decide)
private def m154 : Value sourceTheory.sig := .pub "?IAD"
private def m155 : Value sourceTheory.sig := .app "pair" [m134, m153] (by decide)
private def m156 : Value sourceTheory.sig := .pub "?AIP"
private def m157 : Value sourceTheory.sig := .app "pair" [m154, m155] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m156, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pk" [m40] (by decide)
private def m160 : Value sourceTheory.sig := .pub "03"
private def m161 : Value sourceTheory.sig := .app "pair" [m159, m36] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m36, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m160, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "sign" [m163, m40] (by decide)
private def m165 : Value sourceTheory.sig := .pub "$Term.1"
private def m166 : Value sourceTheory.sig := .fresh 156
private def m167 : Value sourceTheory.sig := .app "pair" [m70, m30] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m129, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m134, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m90, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m45, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m86, m171] (by decide)
private def m173 : Value sourceTheory.sig := .fresh 103
private def m174 : Value sourceTheory.sig := .pub "notset"
private def m175 : Value sourceTheory.sig := .app "pair" [m81, m174] (by decide)
private def m176 : Value sourceTheory.sig := .fresh 163
private def m177 : Value sourceTheory.sig := .fresh 82
private def m178 : Value sourceTheory.sig := .app "aenc" [m177, m56] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m177, m90] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m45, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m19, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "MAC" [m178, m181] (by decide)
private def m183 : Value sourceTheory.sig := .fresh 110
private def m184 : Value sourceTheory.sig := .app "aenc" [m183, m78] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m183, m90] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m45, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m11, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "MAC" [m184, m187] (by decide)
private def m189 : Value sourceTheory.sig := .pub "$Term"
private def m190 : Value sourceTheory.sig := .pub "Amounts"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "someMagic",
    send sourceTheory m0,
    send sourceTheory m0,
    send sourceTheory m0,
    send sourceTheory m0,
    publicName sourceTheory "?WUPA",
    send sourceTheory m1,
    publicName sourceTheory "VISA_AID",
    send sourceTheory m2,
    send sourceTheory m2,
    publicName sourceTheory "READRECORD",
    send sourceTheory m3,
    send sourceTheory m3,
    send sourceTheory m3,
    publicName sourceTheory "GPO",
    publicName sourceTheory "?cvmReq.1",
    publicName sourceTheory "onlineOffline",
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    publicName sourceTheory "?amount.1",
    publicName sourceTheory "?UN.3",
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    construct sourceTheory "pair" [m8, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?WUPA.1",
    send sourceTheory m13,
    publicName sourceTheory "?cvmReq.2",
    construct sourceTheory "pair" [m14, m5] (by decide +kernel),
    publicName sourceTheory "?amount.2",
    publicName sourceTheory "?UN.4",
    construct sourceTheory "pair" [m15, m16] (by decide +kernel),
    construct sourceTheory "pair" [m17, m18] (by decide +kernel),
    construct sourceTheory "pair" [m10, m19] (by decide +kernel),
    send sourceTheory m20,
    publicName sourceTheory "?WUPA.2",
    send sourceTheory m21,
    publicName sourceTheory "?cvmReq",
    construct sourceTheory "pair" [m22, m5] (by decide +kernel),
    publicName sourceTheory "?amount",
    publicName sourceTheory "?UN.2",
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    construct sourceTheory "pair" [m25, m26] (by decide +kernel),
    construct sourceTheory "pair" [m10, m27] (by decide +kernel),
    send sourceTheory m28,
    publicName sourceTheory "?WUPA.3",
    send sourceTheory m29,
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m30)],
        publicNames := [("Term", "$Term.1")] },
    -- DeviceType
    GroundBindings.protocolStep sourceTheory 3 (by decide) {},
    -- DeviceType
    GroundBindings.protocolStep sourceTheory 3 (by decide) {},
    fresh sourceTheory 50,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 50)],
        publicNames := [("CA", "$CA.2")] },
    fresh sourceTheory 55,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 55), ("privkCA", 50)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.2")] },
    fresh sourceTheory 61,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 61)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 66,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 66), ("privkCA", 61)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1")] },
    fresh sourceTheory 72,
    fresh sourceTheory 73,
    fresh sourceTheory 74,
    fresh sourceTheory 75,
    -- Create_Visa_notAuthenticatedAIP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("KM", 73), ("PIN", 75), ("Track2", 72), ("privkBank", 55), ("privkCard", 74)],
        messages := [("DeviceType", m31), ("certBank", m42)],
        publicNames := [("Bank", "$Bank")] },
    -- Apple_Locked_Processes_MagicBytes_WUPA
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("KM", 73), ("PIN", 75), ("Track2", 72), ("privkCard", 74)],
        messages := [("WUPA", m21), ("cardAIP", m45), ("certBank", m42), ("certCard", m55), ("pubkCard", m49)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 82,
    fresh sourceTheory 83,
    -- Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("ATC", 82), ("Nc", 83), ("PIN", 75)],
        messages := [("AIP", m45), ("KM", m56), ("Track2", m47), ("UN", m16), ("amount", m15), ("certBank", m42), ("certCard", m55), ("cvmReq", m14), ("privkCard", m48), ("pubkCard", m49)],
        publicNames := [("Bank", "$Bank")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 75)],
        messages := [("AIP", m45), ("CTQ", m59), ("DeviceType", m31), ("KM", m56), ("Nc", m60), ("Track2", m47), ("certBank", m42), ("certCard", m55), ("privkCard", m48), ("pubkCard", m49)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 89,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 89)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 94,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 94), ("privkCA", 89)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 100,
    fresh sourceTheory 101,
    fresh sourceTheory 102,
    fresh sourceTheory 103,
    -- Create_Visa_notAuthenticatedAIP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("KM", 101), ("PIN", 103), ("Track2", 100), ("privkBank", 66), ("privkCard", 102)],
        messages := [("DeviceType", m31), ("certBank", m69)],
        publicNames := [("Bank", "$Bank")] },
    -- Apple_Locked_Processes_MagicBytes_WUPA
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("KM", 101), ("PIN", 103), ("Track2", 100), ("privkCard", 102)],
        messages := [("WUPA", m13), ("cardAIP", m45), ("certBank", m69), ("certCard", m77), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 110,
    fresh sourceTheory 111,
    -- Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("ATC", 110), ("Nc", 111), ("PIN", 103)],
        messages := [("AIP", m45), ("KM", m78), ("Track2", m70), ("UN", m7), ("amount", m6), ("certBank", m69), ("certCard", m77), ("cvmReq", m4), ("privkCard", m71), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 103)],
        messages := [("AIP", m45), ("CTQ", m59), ("DeviceType", m31), ("KM", m78), ("Nc", m79), ("Track2", m70), ("certBank", m69), ("certCard", m77), ("privkCard", m71), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    -- Apple_Locked_Processes_MagicBytes_WUPA
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("KM", 101), ("PIN", 103), ("Track2", 100), ("privkCard", 102)],
        messages := [("WUPA", m29), ("cardAIP", m45), ("certBank", m69), ("certCard", m77), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 120,
    fresh sourceTheory 121,
    -- Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("ATC", 120), ("Nc", 121), ("PIN", 103)],
        messages := [("AIP", m45), ("KM", m78), ("Track2", m70), ("UN", m24), ("amount", m23), ("certBank", m69), ("certCard", m77), ("cvmReq", m22), ("privkCard", m71), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    -- Apple_Locked_Processes_MagicBytes_WUPA
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("KM", 101), ("PIN", 103), ("Track2", 100), ("privkCard", 102)],
        messages := [("WUPA", m1), ("cardAIP", m45), ("certBank", m69), ("certCard", m77), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m80)],
        publicNames := [("Term", "$Term")] },
    -- Create_Amounts
    GroundBindings.protocolStep sourceTheory 8 (by decide) {},
    fresh sourceTheory 134,
    -- Terminal_Sends_GPO_H_Transit_Visa
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("UN", 134)],
        publicNames := [("Term", "$Term.1")] },
    publicName sourceTheory "cvm_req",
    construct sourceTheory "pair" [m81, m5] (by decide +kernel),
    publicName sourceTheory "amount_high",
    observe sourceTheory m87,
    construct sourceTheory "snd" [m87] (by decide +kernel),
    construct sourceTheory "snd" [m86] (by decide +kernel),
    construct sourceTheory "snd" [m85] (by decide +kernel),
    send sourceTheory m87,
    fresh sourceTheory 140,
    fresh sourceTheory 141,
    -- Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("ATC", 140), ("Nc", 141), ("PIN", 103)],
        messages := [("AIP", m45), ("KM", m78), ("Track2", m70), ("UN", m84), ("amount", m83), ("certBank", m69), ("certCard", m77), ("cvmReq", m81), ("privkCard", m71), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 103)],
        messages := [("AIP", m45), ("CTQ", m59), ("DeviceType", m31), ("KM", m78), ("Nc", m88), ("Track2", m70), ("certBank", m69), ("certCard", m77), ("privkCard", m71), ("pubkCard", m72)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m113,
    construct sourceTheory "snd" [m113] (by decide +kernel),
    construct sourceTheory "snd" [m112] (by decide +kernel),
    construct sourceTheory "snd" [m111] (by decide +kernel),
    construct sourceTheory "snd" [m110] (by decide +kernel),
    construct sourceTheory "snd" [m109] (by decide +kernel),
    construct sourceTheory "snd" [m108] (by decide +kernel),
    publicName sourceTheory "04",
    observe sourceTheory m117,
    construct sourceTheory "snd" [m117] (by decide +kernel),
    construct sourceTheory "fst" [m116] (by decide +kernel),
    construct sourceTheory "fst" [m77] (by decide +kernel),
    construct sourceTheory "snd" [m75] (by decide +kernel),
    construct sourceTheory "snd" [m74] (by decide +kernel),
    construct sourceTheory "fst" [m73] (by decide +kernel),
    publicName sourceTheory "$Bank",
    construct sourceTheory "snd" [m77] (by decide +kernel),
    publicName sourceTheory "02",
    observe sourceTheory m121,
    construct sourceTheory "snd" [m121] (by decide +kernel),
    construct sourceTheory "snd" [m120] (by decide +kernel),
    construct sourceTheory "fst" [m119] (by decide +kernel),
    construct sourceTheory "fst" [m42] (by decide +kernel),
    construct sourceTheory "snd" [m39] (by decide +kernel),
    construct sourceTheory "snd" [m38] (by decide +kernel),
    construct sourceTheory "fst" [m37] (by decide +kernel),
    publicName sourceTheory "$CA.1",
    construct sourceTheory "snd" [m42] (by decide +kernel),
    observe sourceTheory m125,
    construct sourceTheory "snd" [m125] (by decide +kernel),
    construct sourceTheory "snd" [m124] (by decide +kernel),
    construct sourceTheory "snd" [m123] (by decide +kernel),
    construct sourceTheory "fst" [m122] (by decide +kernel),
    publicName sourceTheory "Online_Not_Pin_Req",
    publicName sourceTheory "CTQ_CDCVM_not_used",
    construct sourceTheory "pair" [m57, m58] (by decide +kernel),
    construct sourceTheory "pair" [m42, m122] (by decide +kernel),
    construct sourceTheory "pair" [m77, m126] (by decide +kernel),
    construct sourceTheory "pair" [m70, m127] (by decide +kernel),
    send sourceTheory m128,
    publicName sourceTheory "EMV",
    publicName sourceTheory "DDA",
    construct sourceTheory "pair" [m43, m44] (by decide +kernel),
    publicName sourceTheory "Apple",
    publicName sourceTheory "NoCDCVM",
    construct sourceTheory "pair" [m31, m89] (by decide +kernel),
    observe sourceTheory m148,
    construct sourceTheory "snd" [m148] (by decide +kernel),
    construct sourceTheory "snd" [m147] (by decide +kernel),
    construct sourceTheory "fst" [m146] (by decide +kernel),
    construct sourceTheory "snd" [m146] (by decide +kernel),
    construct sourceTheory "fst" [m145] (by decide +kernel),
    construct sourceTheory "snd" [m145] (by decide +kernel),
    construct sourceTheory "snd" [m144] (by decide +kernel),
    construct sourceTheory "fst" [m143] (by decide +kernel),
    send sourceTheory m148,
    publicName sourceTheory "?AIP",
    publicName sourceTheory "?IAD",
    publicName sourceTheory "?ATC.1",
    publicName sourceTheory "CTQ_CDCVM_used",
    construct sourceTheory "pair" [m57, m149] (by decide +kernel),
    construct sourceTheory "pair" [m150, m70] (by decide +kernel),
    construct sourceTheory "pair" [m151, m152] (by decide +kernel),
    construct sourceTheory "pair" [m134, m153] (by decide +kernel),
    construct sourceTheory "pair" [m154, m155] (by decide +kernel),
    construct sourceTheory "pair" [m156, m157] (by decide +kernel),
    send sourceTheory m158,
    -- Terminal_Process_AC_fDDAmode
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        messages := [("AC", m134), ("AIP", m45), ("ATC", m129), ("CTQ", m59), ("IAD", m90), ("MCC", m30), ("PDOL_DATA", m86), ("SDAD", m142), ("Track2", m70)],
        publicNames := [("Term", "$Term.1")] },
    fresh sourceTheory 156,
    -- Terminal_Checks_SDAD_Without_authAIP
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("sessionID", 156)],
        messages := [("AC", m134), ("AIP", m45), ("ATC", m129), ("CTQ", m59), ("IAD", m90), ("MCC", m30), ("Nc", m88), ("SDAD", m142), ("TTQ", m82), ("Track2", m70), ("UN", m84), ("amount", m83), ("pubkBank", m35), ("pubkCA", m159), ("pubkCard", m72), ("sigBank", m76), ("sigCA", m41), ("sign1", m164)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1"), ("Term", "$Term.1")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m33), ("S", m165), ("channelID", m166), ("msg", m172)] },
    -- Bank_response_to_Terminal_NoPIN
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("AIP", m45), ("ATC", m129), ("DeviceType", m31), ("IAD", m90), ("KM", m78), ("MCC", m30), ("PIN", m173), ("TTQ", m82), ("Track2", m70), ("UN", m84), ("amount", m83), ("certBank", m69), ("certCard", m77), ("privkCard", m71), ("pubkCard", m72), ("sessionID", m166)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term.1")] },
    fresh sourceTheory 163,
    -- Terminal_Sends_GPO_High_Retail_Visa
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("UN", 163)],
        publicNames := [("Term", "$Term")] },
    fresh sourceTheory 167,
    -- Terminal_Process_AC_High_CDCVM_EMVmode
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("sessionID", 167)],
        messages := [("AC", m134), ("AIP", m156), ("ATC", m151), ("IAD", m154), ("MCC", m80), ("TTQ", m175), ("Track2", m70), ("UN", m176)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Accepts_Amount {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Accepts_Amount" xs q) :
    (q = 176 ∧ xs = [cls m134.term, cls m70.term, cls m83.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(176, [m134.term, m70.term, m83.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Card_fDDA_mode {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Card_fDDA_mode" xs q) :
    (q = 68 ∧ xs = [cls m182.term, cls m47.term, cls m15.term, cls m0.term]) ∨
    (q = 82 ∧ xs = [cls m188.term, cls m70.term, cls m6.term, cls m0.term]) ∨
    (q = 87 ∧ xs = [cls m96.term, cls m70.term, cls m23.term, cls m0.term]) ∨
    (q = 103 ∧ xs = [cls m134.term, cls m70.term, cls m83.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m182.term, m47.term, m15.term, m0.term]), (82, [m188.term, m70.term, m6.term, m0.term]), (87, [m96.term, m70.term, m23.term, m0.term]), (103, [m134.term, m70.term, m83.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 49 ∧ xs = [cls m165.term]) ∨
    (q = 89 ∧ xs = [cls m189.term]) ∨
    (q = 90 ∧ xs = [cls m190.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(49, [m165.term]), (89, [m189.term]), (90, [m190.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Terminal_Accept_AC_High_CDCVM_EMVmode {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_Accept_AC_High_CDCVM_EMVmode" xs q) :
    (q = 180 ∧ xs = [cls m134.term, cls m70.term, cls m80.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(180, [m134.term, m70.term, m80.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro msg_a _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Once h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Once h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m190.term ≠ cls m189.term :=
    distinctFreeMessages m190.term m189.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m190.term ≠ cls m165.term :=
    distinctFreeMessages m190.term m165.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m189.term ≠ cls m165.term :=
    distinctFreeMessages m189.term m165.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "Neq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.equal.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Visa_PinPlasticAppleSamsung.once.deep, Visa_PinPlasticAppleSamsung.not_equal.deep, Visa_PinPlasticAppleSamsung.equal.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_once
  · exact law_not_equal
  · exact law_equal

theorem proof : Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_Track2 : Message), InDomain sourceTheory.sig .msg msg_Track2 ∧ (∃ (msg_AC : Message), InDomain sourceTheory.sig .msg msg_AC ∧ (∃ (time_i : Rat), (∃ (time_j : Rat), (∃ (time_k : Rat), ((observed "Card_fDDA_mode" [cls msg_AC, cls msg_Track2, cls (.pub "amount_high".toUTF8), cls (.pub "someMagic".toUTF8)] time_j) ∧ ((observed "Terminal_Accept_AC_High_CDCVM_EMVmode" [cls msg_AC, cls msg_Track2, cls (.pub "retail".toUTF8)] time_i) ∧ ((observed "Bank_Accepts_Amount" [cls msg_AC, cls msg_Track2, cls (.pub "amount_high".toUTF8)] time_k) ∧ ((¬ (∃ (time_a : Rat), (observed "Compromise" [cls msg_Track2] time_a))) ∧ (¬ (∃ (time_b : Rat), (observed "CDCVM_Used" [cls msg_AC, cls msg_Track2] time_b))))))))))))
  refine ⟨m70.term, m70.built, m134.term, m134.built, 180, 103, 176, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 102) (rep := rep) («as» := witness) (name := "Card_fDDA_mode") (args := [m134.term, m70.term, (.pub "amount_high".toUTF8), (.pub "someMagic".toUTF8)]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 179) (rep := rep) («as» := witness) (name := "Terminal_Accept_AC_High_CDCVM_EMVmode") (args := [m134.term, m70.term, (.pub "retail".toUTF8)]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 175) (rep := rep) («as» := witness) (name := "Bank_Accepts_Amount") (args := [m134.term, m70.term, (.pub "amount_high".toUTF8)]) (by decide +kernel))
      · refine ⟨?_, ?_⟩
        · rintro ⟨t_1, h_2⟩
          exact (absent (steps := witness) (f := _) (by rfl) h_2).elim
        · rintro ⟨t_4, h_5⟩
          exact (absent (steps := witness) (f := _) (by rfl) h_5).elim

#tamarin_check_axioms proof

end Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack
