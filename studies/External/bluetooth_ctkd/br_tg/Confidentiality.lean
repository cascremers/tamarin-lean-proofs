import External.bluetooth_ctkd.br_tg.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.PairingModel

namespace br.Confidentiality
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private abbrev T := br.deep

private theorem signatureOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
    (TamarinDyLean.parts_of_report Replay.fragment).1

private def addrA : Value T.sig := .pub "DeviceA"
private def addrB : Value T.sig := .pub "DeviceB"
private def display : Value T.sig := .pub "DisplayYesNo"
private def numericComparison : Value T.sig := .pub "Numeric_Comparison"
private def capabilitiesA : Value T.sig := .app "pair" [addrA, display] (by rfl)
private def capabilitiesB : Value T.sig := .app "pair" [addrB, display] (by rfl)
private def generator : Value T.sig := .pub "DH_Generator"
private def secretA (base : Nat) : Value T.sig := .fresh (base + 3)
private def shareA (base : Nat) : Value T.sig := .app "exp" [generator, (secretA base)] (by rfl)
private def secretB (base : Nat) : Value T.sig := .fresh (base + 4)
private def shareB (base : Nat) : Value T.sig := .app "exp" [generator, (secretB base)] (by rfl)
private def exponents (base : Nat) : Value T.sig := .app "mult" [(secretA base), (secretB base)] (by rfl)
private def dhKey (base : Nat) : Value T.sig := .app "exp" [generator, (exponents base)] (by rfl)
private def nonceB (base : Nat) : Value T.sig := .fresh (base + 6)
private def zero : Value T.sig := .pub "0"
private def commitmentTail (base : Nat) : Value T.sig := .app "pair" [(shareA base), zero] (by rfl)
private def commitmentShares (base : Nat) : Value T.sig := .app "pair" [(shareB base), (commitmentTail base)] (by rfl)
private def commitmentInput (base : Nat) : Value T.sig := .app "pair" [(nonceB base), (commitmentShares base)] (by rfl)
private def commitmentHash (base : Nat) : Value T.sig := .app "SHA256_18" [(commitmentInput base)] (by rfl)
private def commitment (base : Nat) : Value T.sig := .app "first_128bit_27" [(commitmentHash base)] (by rfl)
private def nonceA (base : Nat) : Value T.sig := .fresh (base + 5)
private def nonces (base : Nat) : Value T.sig := .app "pair" [(nonceA base), (nonceB base)] (by rfl)
private def comparisonTail (base : Nat) : Value T.sig := .app "pair" [(shareB base), (nonces base)] (by rfl)
private def comparisonInput (base : Nat) : Value T.sig := .app "pair" [(shareA base), (comparisonTail base)] (by rfl)
private def comparisonHash (base : Nat) : Value T.sig := .app "SHA256_18" [(comparisonInput base)] (by rfl)
private def comparison (base : Nat) : Value T.sig := .app "last_6digit_26" [(comparisonHash base)] (by rfl)
private def addresses : Value T.sig := .app "pair" [addrA, addrB] (by rfl)
private def capabilityAB : Value T.sig := .app "pair" [display, addresses] (by rfl)
private def zeroAB : Value T.sig := .app "pair" [zero, capabilityAB] (by rfl)
private def nonceBCheckA (base : Nat) : Value T.sig := .app "pair" [(nonceB base), zeroAB] (by rfl)
private def noncesCheckA (base : Nat) : Value T.sig := .app "pair" [(nonceA base), (nonceBCheckA base)] (by rfl)
private def checkInputA (base : Nat) : Value T.sig := .app "pair" [(dhKey base), (noncesCheckA base)] (by rfl)
private def checkHashA (base : Nat) : Value T.sig := .app "SHA256_18" [(checkInputA base)] (by rfl)
private def checkA (base : Nat) : Value T.sig := .app "first_128bit_27" [(checkHashA base)] (by rfl)
private def reversedAddresses : Value T.sig := .app "pair" [addrB, addrA] (by rfl)
private def capabilityBA : Value T.sig := .app "pair" [display, reversedAddresses] (by rfl)
private def zeroBA : Value T.sig := .app "pair" [zero, capabilityBA] (by rfl)
private def nonceACheckB (base : Nat) : Value T.sig := .app "pair" [(nonceA base), zeroBA] (by rfl)
private def noncesCheckB (base : Nat) : Value T.sig := .app "pair" [(nonceB base), (nonceACheckB base)] (by rfl)
private def checkInputB (base : Nat) : Value T.sig := .app "pair" [(dhKey base), (noncesCheckB base)] (by rfl)
private def checkHashB (base : Nat) : Value T.sig := .app "SHA256_18" [(checkInputB base)] (by rfl)
private def checkB (base : Nat) : Value T.sig := .app "first_128bit_27" [(checkHashB base)] (by rfl)
private def linkLabel : Value T.sig := .pub "btlk"
private def linkContext : Value T.sig := .app "pair" [linkLabel, addresses] (by rfl)
private def nonceBContext (base : Nat) : Value T.sig := .app "pair" [(nonceB base), linkContext] (by rfl)
private def nonceContext (base : Nat) : Value T.sig := .app "pair" [(nonceA base), (nonceBContext base)] (by rfl)
private def keyInput (base : Nat) : Value T.sig := .app "pair" [(dhKey base), (nonceContext base)] (by rfl)
private def keyHash (base : Nat) : Value T.sig := .app "SHA256_18" [(keyInput base)] (by rfl)
private def linkKey (base : Nat) : Value T.sig := .app "first_128bit_27" [(keyHash base)] (by rfl)
private def tmpLabel : Value T.sig := .pub "tmp2"
private def intermediate (base : Nat) : Value T.sig := .app "AES128_19" [tmpLabel, (linkKey base)] (by rfl)
private def truncated (base : Nat) : Value T.sig := .app "first_128bit_27" [(intermediate base)] (by rfl)
private def brle : Value T.sig := .pub "brle"
private def longTermKey (base : Nat) : Value T.sig := .app "AES128_19" [(truncated base), brle] (by rfl)

private def rep : Representatives T.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

/-- One complete Numeric Comparison pairing, using seven fresh names from the given base. -/
private def session (base : Nat) : List (Application T) :=
  [ fresh T (base + 0),
    -- numeric_comparison_178_160to161
    GroundBindings.protocolStep T 160 (by decide) {
      fresh := [("pid", base + 0)] },
    -- numeric_comparison_178_manyto161to162
    GroundBindings.protocolStep T 161 (by decide) {
      fresh := [("pid", base + 0)],
      publicNames := [("A", "DeviceA"), ("B", "DeviceB")] },
    -- numeric_comparison_178_manyto162tomany
    GroundBindings.protocolStep T 162 (by decide) {
      fresh := [("pid", base + 0)],
      messages := [("tgc_addr_a_0", addrA), ("tgc_addr_b_0", addrB), ("tgc_iocap_a_0", display),
        ("tgc_iocap_b_0", display)] },
    -- numeric_comparison_178_162to168tomany
    GroundBindings.protocolStep T 168 (by decide) {
      fresh := [("pid", base + 0)],
      messages := [("tgc_iocap_a_0", display)] },
    -- numeric_comparison_178_168to170to183
    GroundBindings.protocolStep T 170 (by decide) {
      fresh := [("pid", base + 0)] },
    -- numeric_comparison_178_183to184tomany
    GroundBindings.protocolStep T 183 (by decide) {
      fresh := [("pid", base + 0)],
      messages := [("tgc_Stage1_Protocol_0", numericComparison)] },
    -- numeric_comparison_178_184to185to186
    GroundBindings.protocolStep T 184 (by decide) {
      fresh := [("pid", base + 0)] },
    fresh T (base + 1),
    -- Initiator_170_0to1
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("pid", base + 1)] },
    fresh T (base + 2),
    -- Responder_177_88to89
    GroundBindings.protocolStep T 88 (by decide) {
      fresh := [("pid", base + 2)] },
    -- Initiator_170_manyto1to2
    GroundBindings.protocolStep T 1 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("addr_165", addrA), ("iocap_164", display)] },
    -- Responder_177_manyto89to90
    GroundBindings.protocolStep T 89 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("addr_172", addrB), ("iocap_171", display)] },
    observe T capabilitiesA,
    send T capabilitiesA,
    -- Responder_177_manyto90tomany
    GroundBindings.protocolStep T 90 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("addr_174", addrA), ("iocap_173", display), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapB_0", display)] },
    -- The peer address and advertised I/O capability are public.
    publicName T "DeviceB",
    publicName T "DisplayYesNo",
    construct T "pair" [addrB, display] (by decide +kernel),
    send T capabilitiesB,
    -- Initiator_170_manyto2tomany
    GroundBindings.protocolStep T 2 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("addr_167", addrB), ("iocap_166", display), ("tgc_BTaddrA_0", addrA), ("tgc_IOcapA_0", display)] },
    -- Initiator_170_2to8tomany
    GroundBindings.protocolStep T 8 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapA_0", display)] },
    -- Initiator_170_8to10to23
    GroundBindings.protocolStep T 10 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapB_0", display)] },
    -- Responder_177_90to96tomany
    GroundBindings.protocolStep T 96 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapA_0", display)] },
    -- Responder_177_96to98to111
    GroundBindings.protocolStep T 98 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapB_0", display)] },
    fresh T (base + 3),
    -- Initiator_170_manyto23to24
    GroundBindings.protocolStep T 23 (by decide) {
      fresh := [("pid", base + 1), ("ska_168", base + 3)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapA_0", display),
        ("tgc_IOcapB_0", display), ("tgc_Stage1_Protocol_0", numericComparison)] },
    fresh T (base + 4),
    -- Responder_177_manyto111to112
    GroundBindings.protocolStep T 111 (by decide) {
      fresh := [("pid", base + 2), ("skb_175", base + 4)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_IOcapA_0", display),
        ("tgc_IOcapB_0", display), ("tgc_Stage1_Protocol_0", numericComparison)] },
    observe T (shareA base),
    send T (shareA base),
    -- Responder_177_manyto112tomany
    GroundBindings.protocolStep T 112 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("pka_176", (shareA base)), ("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKb_0", (shareB base)),
        ("tgc_SKb_0", (secretB base)), ("tgc_Stage1_Protocol_0", numericComparison)] },
    observe T (shareB base),
    send T (shareB base),
    -- Initiator_170_manyto24tomany
    GroundBindings.protocolStep T 24 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("pkb_169", (shareB base)), ("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKa_0", (shareA base)),
        ("tgc_SKa_0", (secretA base)), ("tgc_Stage1_Protocol_0", numericComparison)] },
    -- Initiator_170_24to38to39
    GroundBindings.protocolStep T 38 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKa_0", (shareA base)),
        ("tgc_PKb_0", (shareB base))] },
    -- Responder_177_112to120to121
    GroundBindings.protocolStep T 120 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKa_0", (shareA base)),
        ("tgc_PKb_0", (shareB base))] },
    fresh T (base + 5),
    -- Initiator_170_manyto39to40
    GroundBindings.protocolStep T 39 (by decide) {
      fresh := [("na_69", base + 5), ("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKa_0", (shareA base)),
        ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison)] },
    fresh T (base + 6),
    -- Responder_177_manyto121to122
    GroundBindings.protocolStep T 121 (by decide) {
      fresh := [("nb_76", base + 6), ("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_PKa_0", (shareA base)),
        ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison)] },
    observe T (commitment base),
    send T (commitment base),
    -- Initiator_170_manyto40to41
    GroundBindings.protocolStep T 40 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("cb_70", (commitment base)), ("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB),
        ("tgc_DHKey_0", (dhKey base)), ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display),
        ("tgc_Na_0", (nonceA base)), ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)),
        ("tgc_Stage1_Protocol_0", numericComparison), ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    observe T (nonceA base),
    send T (nonceA base),
    -- Responder_177_manyto122tomany
    GroundBindings.protocolStep T 122 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("na_77", (nonceA base)), ("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB),
        ("tgc_DHKey_0", (dhKey base)), ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display),
        ("tgc_Nb_0", (nonceB base)), ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)),
        ("tgc_Stage1_Protocol_0", numericComparison), ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    observe T (nonceB base),
    send T (nonceB base),
    -- Initiator_170_manyto41tomany
    GroundBindings.protocolStep T 41 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("nb_71", (nonceB base)), ("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB),
        ("tgc_Cb_0", (commitment base)), ("tgc_DHKey_0", (dhKey base)), ("tgc_IOcapA_0", display),
        ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_PKa_0", (shareA base)),
        ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison), ("tgc_ra_0", zero),
        ("tgc_rb_0", zero)] },
    -- Initiator_170_41to42to44
    GroundBindings.protocolStep T 42 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison),
        ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    -- Initiator_170_manyto44to46
    GroundBindings.protocolStep T 44 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison),
        ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    -- Initiator_170_manyto46tomany
    GroundBindings.protocolStep T 45 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)), ("tgc_Stage1_Protocol_0", numericComparison),
        ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    -- Initiator_170_46to47to84
    GroundBindings.protocolStep T 47 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)), ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    -- Responder_177_122to123to157
    GroundBindings.protocolStep T 123 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_PKa_0", (shareA base)), ("tgc_PKb_0", (shareB base)), ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    -- numeric_comparison_178_manyto186
    GroundBindings.protocolStep T 192 (by decide) {
      fresh := [("pid", base + 0)],
      messages := [("addr_a_137", addrA), ("addr_b_136", addrB), ("confirm_val_135", (comparison base))] },
    -- Initiator_170_manyto84to85
    GroundBindings.protocolStep T 84 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    observe T (checkA base),
    send T (checkA base),
    -- Responder_177_manyto157to158
    GroundBindings.protocolStep T 157 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapA_0", display), ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)),
        ("tgc_ra_0", zero), ("tgc_rb_0", zero)] },
    observe T (checkB base),
    send T (checkB base),
    -- Initiator_170_manyto85to86
    GroundBindings.protocolStep T 85 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_IOcapB_0", display), ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base)), ("tgc_ra_0", zero)] },
    -- Responder_177_manyto158to159
    GroundBindings.protocolStep T 158 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base))] },
    -- Initiator_170_manyto86to87
    GroundBindings.protocolStep T 86 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_DHKey_0", (dhKey base)),
        ("tgc_Na_0", (nonceA base)), ("tgc_Nb_0", (nonceB base))] },
    -- Responder_177_manyto159
    GroundBindings.protocolStep T 159 (by decide) {
      fresh := [("pid", base + 2)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_LK_0", (linkKey base))] },
    -- Initiator_170_manyto87
    GroundBindings.protocolStep T 87 (by decide) {
      fresh := [("pid", base + 1)],
      messages := [("tgc_BTaddrA_0", addrA), ("tgc_BTaddrB_0", addrB), ("tgc_LK_0", (linkKey base))] } ]

/-- Pair the same two public addresses twice, with disjoint sets of fresh names. -/
private def witness : List (Application T) := session 0 ++ session 7

private theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness)
    (by decide +kernel) (by decide +kernel) (TamarinDyLean.fresh_cls_inj signatureOK), ?_⟩
  intro r hr
  change r ∈ [br.tg_cell_neq_restriction.deep] at hr
  obtain rfl := List.mem_singleton.mp hr
  intro θ _
  rintro ⟨x, _, t, seen⟩
  exact absent (steps := witness) (by rfl) seen

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

/-- Equality of the two derived keys would identify their distinct initiator nonces. -/
private theorem distinctKeys : cls (longTermKey 0).term ≠ cls (longTermKey 7).term := by
  intro same
  have truncatedEq := TamarinDyLean.free_application_argument signatureOK (f := "AES128_19")
    (xs := [(truncated 0).term, brle.term]) (ys := [(truncated 7).term, brle.term])
    (by decide) (by decide) (by decide) same 0 rfl rfl (truncated 0).built (truncated 7).built
  have intermediateEq := TamarinDyLean.free_application_argument signatureOK (f := "first_128bit_27")
    (xs := [(intermediate 0).term]) (ys := [(intermediate 7).term])
    (by decide) (by decide) (by decide) truncatedEq 0 rfl rfl (intermediate 0).built (intermediate 7).built
  have linkKeyEq := TamarinDyLean.free_application_argument signatureOK (f := "AES128_19")
    (xs := [tmpLabel.term, (linkKey 0).term]) (ys := [tmpLabel.term, (linkKey 7).term])
    (by decide) (by decide) (by decide) intermediateEq 1 rfl rfl (linkKey 0).built (linkKey 7).built
  have keyHashEq := TamarinDyLean.free_application_argument signatureOK (f := "first_128bit_27")
    (xs := [(keyHash 0).term]) (ys := [(keyHash 7).term])
    (by decide) (by decide) (by decide) linkKeyEq 0 rfl rfl (keyHash 0).built (keyHash 7).built
  have keyInputEq := TamarinDyLean.free_application_argument signatureOK (f := "SHA256_18")
    (xs := [(keyInput 0).term]) (ys := [(keyInput 7).term])
    (by decide) (by decide) (by decide) keyHashEq 0 rfl rfl (keyInput 0).built (keyInput 7).built
  have contexts := (pairClassParts (by decide) (by decide) keyInputEq).2
  have noncesEq := (pairClassParts (by decide) (by decide) contexts).1
  have impossible : 5 = 12 := TamarinDyLean.fresh_cls_inj signatureOK noncesEq
  contradiction

-- The responder in the first pairing and the initiator in the second agree with
-- their partners. The source quantifiers also compare events across the two pairings.
example : hasAction rep witness 66 "LTK_Resp_129" [addrA.term, addrB.term, (longTermKey 0).term] &&
    hasAction rep witness 135 "LTK_Init_128" [addrA.term, addrB.term, (longTermKey 7).term] := by
  decide +kernel

theorem refutation : ¬ br.Confidentiality := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have asserted := claim (actionsTrace witness) admissible θ b.sorted
    addrA.term addrA.built addrB.term addrB.built
    (longTermKey 0).term (longTermKey 0).built (longTermKey 7).term (longTermKey 7).built
    68 135 ⟨hasAction_sound (i := 67) (rep := rep) («as» := witness) (name := "LTK_Init_128")
      (args := [addrA.term, addrB.term, (longTermKey 0).term]) (by decide +kernel),
      hasAction_sound (i := 134) (rep := rep) («as» := witness) (name := "LTK_Resp_129")
      (args := [addrA.term, addrB.term, (longTermKey 7).term]) (by decide +kernel)⟩
  exact distinctKeys (Msg.cls_eq_iff.mpr asserted.1)

#tamarin_check_axioms refutation
end br.Confidentiality
