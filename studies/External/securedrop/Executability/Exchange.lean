import External.securedrop.Executability.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace SecureDrop.Exchange
open Tamarin.Semantics GroundExecution
open SecureDrop

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := SecureDrop.deep

private def m0 : Value sourceTheory.sig := .fresh 2
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .pub "g"
private def m3 : Value sourceTheory.sig := .fresh 3
def m4 : Value sourceTheory.sig := .app "exp" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 4
def m6 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "nr-sig"
private def m8 : Value sourceTheory.sig := .app "pair" [m7, m1] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 0
private def m10 : Value sourceTheory.sig := .app "sign" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "j-sig-ltk"
private def m12 : Value sourceTheory.sig := .app "pair" [m4, m6] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "sign" [m13, m0] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m10, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m6, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m4, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m1, m17] (by decide)
private def m19 : Value sourceTheory.sig := .fresh 5
private def m20 : Value sourceTheory.sig := .app "pk" [m19] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 6
def m22 : Value sourceTheory.sig := .app "pk" [m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "j-sig-eph"
private def m24 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "sign" [m25, m0] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m22, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m20, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m14, m26] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m10, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m22, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m20, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m6, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m4, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m1, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m37 : Value sourceTheory.sig := .pub "apke"
private def m38 : Value sourceTheory.sig := .fresh 1
private def m39 : Value sourceTheory.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "kdf" [m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "fetch"
private def m42 : Value sourceTheory.sig := .app "pair" [m41, m38] (by decide)
private def m43 : Value sourceTheory.sig := .app "kdf" [m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "pke"
private def m45 : Value sourceTheory.sig := .app "pair" [m44, m38] (by decide)
private def m46 : Value sourceTheory.sig := .app "kdf" [m45] (by decide)
private def m47 : Value sourceTheory.sig := .pub "request"
private def m48 : Value sourceTheory.sig := .pub "submission"
def m49 : Value sourceTheory.sig := .app "exp" [m2, m43] (by decide)
private def m50 : Value sourceTheory.sig := .app "pk" [m46] (by decide)
def m51 : Value sourceTheory.sig := .fresh 9
private def m52 : Value sourceTheory.sig := .app "pair" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m49, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m48, m53] (by decide)
def m55 : Value sourceTheory.sig := .pub "NR"
private def m56 : Value sourceTheory.sig := .app "APKE_Enc" [m40, m22, m54, m55, m4] (by decide)
private def m57 : Value sourceTheory.sig := .pub "pk"
def m58 : Value sourceTheory.sig := .app "pk" [m40] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "PKE_Enc" [m20, m59] (by decide)
private def m61 : Value sourceTheory.sig := .fresh 8
private def m62 : Value sourceTheory.sig := .app "mult" [m3, m61] (by decide)
private def m63 : Value sourceTheory.sig := .fresh 12
private def m64 : Value sourceTheory.sig := .app "mult" [m63, m61] (by decide)
private def m65 : Value sourceTheory.sig := .app "exp" [m2, m64] (by decide)
private def m66 : Value sourceTheory.sig := .fresh 13
private def m67 : Value sourceTheory.sig := .app "mult" [m63, m62] (by decide)
private def m68 : Value sourceTheory.sig := .app "exp" [m2, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m55, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "kdf" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "senc" [m66, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m65, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m56, m60] (by decide)
def m74 : Value sourceTheory.sig := .fresh 15
private def m75 : Value sourceTheory.sig := .app "pair" [m48, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "APKE_Enc" [m5, m58, m75, m55, m49] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m57, m6] (by decide)
private def m78 : Value sourceTheory.sig := .app "PKE_Enc" [m50, m77] (by decide)
private def m79 : Value sourceTheory.sig := .fresh 16
private def m80 : Value sourceTheory.sig := .app "mult" [m43, m79] (by decide)
private def m81 : Value sourceTheory.sig := .fresh 19
private def m82 : Value sourceTheory.sig := .app "mult" [m79, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "exp" [m2, m82] (by decide)
private def m84 : Value sourceTheory.sig := .fresh 20
private def m85 : Value sourceTheory.sig := .app "mult" [m43, m82] (by decide)
private def m86 : Value sourceTheory.sig := .app "exp" [m2, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m55, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "kdf" [m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "senc" [m84, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m83, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m76, m78] (by decide)

def m92 : Value sourceTheory.sig := .fresh 7
def m93 : Value sourceTheory.sig := .fresh 18
def m94 : Value sourceTheory.sig := .fresh 11
def m95 : Value sourceTheory.sig := .fresh 14
private def m96 : Value sourceTheory.sig := .pub "J"
def m97 : Value sourceTheory.sig := .fresh 10
def m98 : Value sourceTheory.sig := .fresh 17

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

/-- A source submits, a journalist fetches and replies, and the source fetches the reply. -/
def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_Newsroom_Key
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
      fresh := [("ltk", 0)],
      publicNames := [("NR", "NR")] },
    fresh sourceTheory 1,
    -- Register_Source_Passphrase
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      fresh := [("passphrase", 1)] },
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    -- Journalist_Enrollment
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("j_apke_sk", 4), ("j_fetching_sk", 3), ("j_sig_sk", 2), ("nr_sk", 0)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    -- Journalist_Register_Ephemeral_Key
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
      fresh := [("j_eapke_sk", 6), ("j_epke_sk", 5), ("j_sig_sk", 2)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    observe sourceTheory m18,
    construct sourceTheory "fst" [m18] (by decide +kernel),
    construct sourceTheory "snd" [m18] (by decide +kernel),
    construct sourceTheory "fst" [m17] (by decide +kernel),
    construct sourceTheory "snd" [m17] (by decide +kernel),
    construct sourceTheory "fst" [m16] (by decide +kernel),
    observe sourceTheory m28,
    construct sourceTheory "fst" [m28] (by decide +kernel),
    construct sourceTheory "snd" [m28] (by decide +kernel),
    construct sourceTheory "fst" [m27] (by decide +kernel),
    construct sourceTheory "snd" [m16] (by decide +kernel),
    construct sourceTheory "fst" [m15] (by decide +kernel),
    construct sourceTheory "snd" [m15] (by decide +kernel),
    construct sourceTheory "snd" [m27] (by decide +kernel),
    construct sourceTheory "pair" [m14, m26] (by decide +kernel),
    construct sourceTheory "pair" [m10, m29] (by decide +kernel),
    construct sourceTheory "pair" [m22, m30] (by decide +kernel),
    construct sourceTheory "pair" [m20, m31] (by decide +kernel),
    construct sourceTheory "pair" [m6, m32] (by decide +kernel),
    construct sourceTheory "pair" [m4, m33] (by decide +kernel),
    construct sourceTheory "pair" [m1, m34] (by decide +kernel),
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    send sourceTheory m35,
    -- Source_Send
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
      fresh := [("id", 10), ("msg", 9), ("sess", 7), ("x", 8)],
      messages := [("j_apke_pk", m6), ("j_eapke_pk", m22), ("j_epke_pk", m20), ("j_sig_pk", m1), ("k", m3), ("nr_pk", m36), ("s_apke_sk", m40), ("s_fetching_sk", m43), ("s_pke_sk", m46), ("sig_j_eph", m26), ("sig_j_ltk", m14), ("sig_j_sig_pk", m10)],
      publicNames := [("NR", "NR")] },
    fresh sourceTheory 11,
    -- Journalist_Query
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
      fresh := [("sess", 11)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    -- ClientOut
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m47)],
      publicNames := [("Server", "NR")] },
    -- ClientToServer
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m47)],
      publicNames := [("Server", "NR")] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    -- ServerChallenge
    GroundBindings.protocolStep sourceTheory 37 (by decide) {
      fresh := [("chall", 13), ("id", 10), ("r", 12), ("sess", 11)],
      messages := [("ct1", m56), ("ct2", m60), ("k1", m61), ("k2", m62)],
      publicNames := [("NR", "NR")] },
    -- ServerOut
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m72)],
      publicNames := [("Server", "NR")] },
    -- ServerToClient
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m72)],
      publicNames := [("Server", "NR")] },
    -- Journalist_ChallengeResponse
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
      fresh := [("j_fetching_sk", 3), ("sess", 11)],
      messages := [("id", m66), ("k", m64)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    -- ClientOut
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m66)],
      publicNames := [("Server", "NR")] },
    -- ClientToServer
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m66)],
      publicNames := [("Server", "NR")] },
    -- ServerChallengeSuccess
    GroundBindings.protocolStep sourceTheory 38 (by decide) {
      fresh := [("chall", 13), ("id", 10), ("sess", 11)],
      messages := [("ct1", m56), ("ct2", m60)],
      publicNames := [("NR", "NR")] },
    -- ServerOut
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m73)],
      publicNames := [("Server", "NR")] },
    -- ServerToClient
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("sess", 11)],
      messages := [("msg", m73)],
      publicNames := [("Server", "NR")] },
    -- Journalist_Recv
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
      fresh := [("j_eapke_sk", 6), ("j_epke_sk", 5), ("j_fetching_sk", 3), ("j_sig_sk", 2), ("sess", 11)],
      messages := [("ct1", m56), ("ct2", m60), ("k", m43), ("m", m51), ("s_apke_pk", m58), ("s_pke_pk", m50)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- Journalist_Send
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
      fresh := [("id", 17), ("j_apke_sk", 4), ("j_fetching_sk", 3), ("j_sig_sk", 2), ("msg", 15), ("sess", 14), ("x", 16)],
      messages := [("j_eapke_pk", m22), ("s_apke_pk", m58), ("s_fetching_pk", m49), ("s_pke_pk", m50)],
      publicNames := [("J", "J"), ("NR", "NR")] },
    fresh sourceTheory 18,
    -- Source_Query
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
      fresh := [("sess", 18)],
      messages := [("nr_pk", m36), ("s_apke_sk", m40), ("s_fetching_sk", m43), ("s_pke_sk", m46)],
      publicNames := [("NR", "NR"), ("S", "S")] },
    -- ClientOut
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m47)],
      publicNames := [("Server", "NR")] },
    -- ClientToServer
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m47)],
      publicNames := [("Server", "NR")] },
    fresh sourceTheory 19,
    fresh sourceTheory 20,
    -- ServerChallenge
    GroundBindings.protocolStep sourceTheory 37 (by decide) {
      fresh := [("chall", 20), ("id", 17), ("r", 19), ("sess", 18)],
      messages := [("ct1", m76), ("ct2", m78), ("k1", m79), ("k2", m80)],
      publicNames := [("NR", "NR")] },
    -- ServerOut
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m90)],
      publicNames := [("Server", "NR")] },
    -- ServerToClient
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m90)],
      publicNames := [("Server", "NR")] },
    -- Source_ChallengeResponse
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("sess", 18)],
      messages := [("id", m84), ("k", m82), ("s_fetching_sk", m43)],
      publicNames := [("NR", "NR"), ("S", "S")] },
    -- ClientOut
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m84)],
      publicNames := [("Server", "NR")] },
    -- ClientToServer
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m84)],
      publicNames := [("Server", "NR")] },
    -- ServerChallengeSuccess
    GroundBindings.protocolStep sourceTheory 38 (by decide) {
      fresh := [("chall", 20), ("id", 17), ("sess", 18)],
      messages := [("ct1", m76), ("ct2", m78)],
      publicNames := [("NR", "NR")] },
    -- ServerOut
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m91)],
      publicNames := [("Server", "NR")] },
    -- ServerToClient
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("sess", 18)],
      messages := [("msg", m91)],
      publicNames := [("Server", "NR")] },
    send sourceTheory m18,
    -- Source_Recv
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
      fresh := [("sess", 18)],
      messages := [("ct1", m76), ("ct2", m78), ("j_apke_pk", m6), ("j_fetching_pk", m4), ("j_sig_pk", m1), ("m", m74), ("nr_pk", m36), ("s_apke_sk", m40), ("s_fetching_sk", m43), ("s_pke_sk", m46), ("sig_j_ltk", m14), ("sig_j_sig_pk", m10)],
      publicNames := [("NR", "NR"), ("S", "S")] } ]


private abbrev E := sourceTheory.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev Q := MsgE FV PV E
private abbrev M := Message
private abbrev pk (k : M) : M := .app "pk" [k]
private abbrev apke (s k m ad info : M) : M := .app "APKE_Enc" [s,pk k,m,ad,info]
private abbrev pke (k m : M) : M := .app "PKE_Enc" [pk k,m]
private def observed (name : String) (xs : List Q) (t : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name,false,xs⟩ t

private theorem ok : TamarinDyLean.SigOK sourceTheory.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem apkePlain {s k m a i s' k' m' a' i' : M} (hm : m.Built sourceTheory.sig)
    (hm' : m'.Built sourceTheory.sig) (same : cls (apke s k m a i) = cls (apke s' k' m' a' i')) : cls m = cls m' :=
  TamarinDyLean.free_application_argument ok (f := "APKE_Enc") (xs := [s,pk k,m,a,i]) (ys := [s',pk k',m',a',i'])
    (by decide) (by decide : sourceTheory.sig.hasSym "APKE_Enc" 5 = true) (by decide : sourceTheory.sig.hasSym "APKE_Enc" 5 = true) same 2 rfl rfl hm hm'

private theorem pkePlain {k m k' m' : M} (hm : m.Built sourceTheory.sig) (hm' : m'.Built sourceTheory.sig)
    (same : cls (pke k m) = cls (pke k' m')) : cls m = cls m' :=
  TamarinDyLean.free_application_argument ok (f := "PKE_Enc") (xs := [pk k,m]) (ys := [pk k',m'])
    (by decide) (by decide : sourceTheory.sig.hasSym "PKE_Enc" 2 = true) (by decide : sourceTheory.sig.hasSym "PKE_Enc" 2 = true) same 1 rfl rfl hm hm'

private theorem pkInj {x y : M} (hx : x.Built sourceTheory.sig) (hy : y.Built sourceTheory.sig)
    (same : cls (pk x) = cls (pk y)) : cls x = cls y :=
  TamarinDyLean.free_application_argument ok (f := "pk") (xs := [x]) (ys := [y])
    (by decide) (by decide : sourceTheory.sig.hasSym "pk" 1 = true) (by decide : sourceTheory.sig.hasSym "pk" 1 = true) same 0 rfl rfl hx hy

private theorem possibilities_APKE_Dec {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "APKE_Dec" xs q) :
    (q = 54 ∧ xs = [cls m56.term, cls m58.term, cls m21.term, cls m55.term, cls m4.term, cls m54.term]) ∨
    (q = 76 ∧ xs = [cls m76.term, cls m6.term, cls m40.term, cls m55.term, cls m49.term, cls m75.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(54, [m56.term, m58.term, m21.term, m55.term, m4.term, m54.term]), (76, [m76.term, m6.term, m40.term, m55.term, m49.term, m75.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_PKE_Dec {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "PKE_Dec" xs q) :
    (q = 54 ∧ xs = [cls m60.term, cls m19.term, cls m59.term]) ∨
    (q = 76 ∧ xs = [cls m78.term, cls m46.term, cls m77.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(54, [m60.term, m19.term, m59.term]), (76, [m78.term, m46.term, m77.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_SourceSession {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SourceSession" xs q) :
    (q = 38 ∧ xs = [cls m92.term]) ∨
    (q = 61 ∧ xs = [cls m93.term]) ∨
    (q = 69 ∧ xs = [cls m93.term]) ∨
    (q = 76 ∧ xs = [cls m93.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m92.term]), (61, [m93.term]), (69, [m93.term]), (76, [m93.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

theorem possibilities_JournalistSession {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "JournalistSession" xs q) :
    (q = 40 ∧ xs = [cls m94.term]) ∨
    (q = 48 ∧ xs = [cls m94.term]) ∨
    (q = 54 ∧ xs = [cls m94.term]) ∨
    (q = 59 ∧ xs = [cls m95.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [m94.term]), (48, [m94.term]), (54, [m94.term]), (59, [m95.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 2 ∧ xs = [cls m55.term]) ∨
    (q = 8 ∧ xs = [cls m96.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m55.term]), (8, [m96.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem authenticated {ct a k ad info m : M} {t : Rat}
    (seen : observed "APKE_Dec" [cls ct, cls a, cls k, cls ad, cls info, cls m] t) :
    ∃ s : Value sourceTheory.sig, cls a = cls (pk s.term) ∧ cls ct = cls (apke s.term k m ad info) := by
  have cases := possibilities_APKE_Dec seen
  simp only [List.cons.injEq,and_true] at cases
  rcases cases with first | second
  · obtain ⟨_, ect, ea, ek, ead, einfo, em⟩ := first
    refine ⟨m40,ea,?_⟩
    apply ect.trans
    change cls (apke m40.term m21.term m54.term m55.term m4.term) = _
    simp only [apke,pk,Msg.cls_app,List.map_cons,List.map_nil]
    simp only [cls] at ek em ead einfo
    rw [ek,em,ead,einfo]
  · obtain ⟨_, ect, ea, ek, ead, einfo, em⟩ := second
    refine ⟨m5,ea,?_⟩
    apply ect.trans
    change cls (apke m5.term m40.term m75.term m55.term m49.term) = _
    simp only [apke,pk,Msg.cls_app,List.map_cons,List.map_nil]
    simp only [cls] at ek em ead einfo
    rw [ek,em,ead,einfo]

private theorem encrypted {ct k m : M} {t : Rat}
    (seen : observed "PKE_Dec" [cls ct, cls k, cls m] t) :
    cls ct = cls (pke k m) := by
  have cases := possibilities_PKE_Dec seen
  simp only [List.cons.injEq,and_true] at cases
  rcases cases with first | second
  · obtain ⟨_, ect, ek, em⟩ := first
    apply ect.trans
    change cls (pke m19.term m59.term) = _
    simp only [pke,pk,Msg.cls_app,List.map_cons,List.map_nil]
    simp only [cls] at ek em
    rw [ek,em]
  · obtain ⟨_, ect, ek, em⟩ := second
    apply ect.trans
    change cls (pke m46.term m77.term) = _
    simp only [pke,pk,Msg.cls_app,List.map_cons,List.map_nil]
    simp only [cls] at ek em
    rw [ek,em]

private theorem law_APKE_Consistency : Models sourceTheory.sig (actionsTrace witness) SecureDrop.APKE_Consistency.deep := by
  intro θ _ ct _ a _ k _ ad _ info _ m hm n hn i j h
  obtain ⟨s,_,x⟩ := authenticated h.1
  obtain ⟨s',_,y⟩ := authenticated h.2
  exact Msg.cls_eq_iff.mp (apkePlain hm hn (x.symm.trans y))

private theorem law_APKE_Correctness : Models sourceTheory.sig (actionsTrace witness) SecureDrop.APKE_Correctness.deep := by
  intro θ _ pt hp s _ k _ ad _ info _ m hm i j l h
  obtain ⟨_,_,eq⟩ := authenticated h.1.1
  exact Msg.cls_eq_iff.mp (apkePlain hp hm eq).symm

private theorem law_APKE_OutsiderAuth2 : Models sourceTheory.sig (actionsTrace witness) SecureDrop.APKE_OutsiderAuth2.deep := by
  intro θ _ ct _ s hs k _ ad _ info _ m _ i j l h
  obtain ⟨s',pubEq,cipherEq⟩ := authenticated h.1.1.1
  have authEq := pkInj hs s'.built pubEq
  apply Msg.cls_eq_iff.mp
  apply cipherEq.trans
  change cls (apke s'.term k m ad info) = cls (apke s k m ad info)
  simp only [apke,Msg.cls_app,List.map_cons,List.map_nil]
  simp only [cls] at authEq
  rw [authEq]

private theorem law_PKE_Consistency : Models sourceTheory.sig (actionsTrace witness) SecureDrop.PKE_Consistency.deep := by
  intro θ _ ct _ k _ m hm n hn i j h
  exact Msg.cls_eq_iff.mp (pkePlain hm hn ((encrypted h.1).symm.trans (encrypted h.2)))

private theorem law_PKE_Correctness : Models sourceTheory.sig (actionsTrace witness) SecureDrop.PKE_Correctness.deep := by
  intro θ _ pt hp k _ m hm i j h
  exact Msg.cls_eq_iff.mp (pkePlain hp hm (encrypted h.1)).symm

private theorem law_PQAttacker : Models sourceTheory.sig (actionsTrace witness) SecureDrop.PQAttacker.deep := by
  intro θ _
  change (∀ (time_compr : Rat), (∀ (time_t : Rat), (((observed "PQAttack" [] time_compr) ∧ (observed "PrePQAttack" [] time_t)) → (time_t < time_compr))))
  intro time_compr time_t
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_SubmissionAccessTime : Models sourceTheory.sig (actionsTrace witness) SecureDrop.SubmissionAccessTime.deep := by
  intro θ _
  change (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_t1 : Rat), (∀ (time_t2 : Rat), (((observed "DBRead" [cls msg_id] time_t1) ∧ (observed "Fetched" [cls msg_id] time_t2)) → (time_t1 < time_t2)))))
  intro msg_id _ time_t1 time_t2
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_Eq : Models sourceTheory.sig (actionsTrace witness) SecureDrop.Eq.deep := by
  intro θ _ x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) SecureDrop.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m96.term ≠ cls m55.term :=
    fun eq => (by decide : m96.term ≠ m55.term) (TamarinDyLean.freeMessage_injective ok rfl (by decide) (by decide) eq)
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (TamarinDyLean.fresh_cls_inj ok), ?_⟩
  intro r hr
  change r ∈ [SecureDrop.APKE_Consistency.deep, SecureDrop.APKE_Correctness.deep, SecureDrop.APKE_OutsiderAuth2.deep, SecureDrop.PKE_Consistency.deep, SecureDrop.PKE_Correctness.deep, SecureDrop.PQAttacker.deep, SecureDrop.SubmissionAccessTime.deep, SecureDrop.Eq.deep, SecureDrop.OnlyOnce.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_APKE_Consistency
  · exact law_APKE_Correctness
  · exact law_APKE_OutsiderAuth2
  · exact law_PKE_Consistency
  · exact law_PKE_Correctness
  · exact law_PQAttacker
  · exact law_SubmissionAccessTime
  · exact law_Eq
  · exact law_OnlyOnce

end SecureDrop.Exchange
