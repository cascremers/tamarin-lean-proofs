import External.imessage_pq3.model.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundNaturals
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundInequality
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace iMessagePQ3.RatchetRun
open Tamarin.Semantics GroundExecution
open iMessagePQ3

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := iMessagePQ3.deep

private def m0 : Value sourceTheory.sig := .app "DH_neutral" [] (by decide)
private def m1 : Value sourceTheory.sig := .fresh 3
private def m2 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m3 : Value sourceTheory.sig := .fresh 5
private def m4 : Value sourceTheory.sig := .app "pqpk" [m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "nf_reg"
private def m6 : Value sourceTheory.sig := .pub "g"
private def m7 : Value sourceTheory.sig := .fresh 4
private def m8 : Value sourceTheory.sig := .app "exp" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m4, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m5, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "sign" [m10, m1] (by decide)
private def m12 : Value sourceTheory.sig := .fresh 0
private def m13 : Value sourceTheory.sig := .app "pk" [m12] (by decide)
private def m14 : Value sourceTheory.sig := .fresh 2
private def m15 : Value sourceTheory.sig := .app "pqpk" [m14] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 1
private def m17 : Value sourceTheory.sig := .app "exp" [m6, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m15, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m5, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "sign" [m19, m12] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 7
private def m22 : Value sourceTheory.sig := .fresh 8
private def m23 : Value sourceTheory.sig := .app "mult" [m7, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "exp" [m6, m23] (by decide)
private def m25 : Value sourceTheory.sig := .pub "0"
private def m26 : Value sourceTheory.sig := .app "hkdf" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .fresh 9
private def m28 : Value sourceTheory.sig := .app "hkdf" [m26, m27] (by decide)
def m29 : Value sourceTheory.sig := .pub "Alice"
def m30 : Value sourceTheory.sig := .pub "Bob"
private def m31 : Value sourceTheory.sig := .app "pair" [m30, m2] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m13, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m29, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "hkdf" [m28, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "suffix" [m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "msg_key"
private def m37 : Value sourceTheory.sig := .app "hkdf" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "senc" [m21, m37] (by decide)
def m39 : Value sourceTheory.sig := .pub "AD"
private def m40 : Value sourceTheory.sig := .pub "msg_sig"
private def m41 : Value sourceTheory.sig := .pub "msg_key_ind"
private def m42 : Value sourceTheory.sig := .app "hkdf" [m37, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "exp" [m6, m22] (by decide)
private def m44 : Value sourceTheory.sig := .natural rfl 0
private def m45 : Value sourceTheory.sig := .app "None" [] (by decide)
private def m46 : Value sourceTheory.sig := .app "encap" [m27, m4] (by decide)
private def m47 : Value sourceTheory.sig := .app "Just" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m4, m11] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m8, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "h" [m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "Just" [m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m47, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m45, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m33, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m44, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m43, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m42, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m39, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m38, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m40, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "sign" [m60, m12] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m42, m53] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m44, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m43, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m61, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m39, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m38, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "chain_key"
private def m69 : Value sourceTheory.sig := .app "hkdf" [m35, m68] (by decide)
private def m70 : Value sourceTheory.sig := .fresh 11
def m71 : Value sourceTheory.sig := .app "pqpk" [m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "Just" [m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "Just" [m70] (by decide)
private def m74 : Value sourceTheory.sig := .app "prefix" [m34] (by decide)
def m75 : Value sourceTheory.sig := .fresh 13
private def m76 : Value sourceTheory.sig := .fresh 12
private def m77 : Value sourceTheory.sig := .app "mult" [m76, m22] (by decide)
private def m78 : Value sourceTheory.sig := .app "exp" [m6, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "hkdf" [m78, m74] (by decide)
private def m80 : Value sourceTheory.sig := .app "hkdf" [m79, m25] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m29, m13] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m2, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m30, m82] (by decide)
def m84 : Value sourceTheory.sig := .app "hkdf" [m80, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "suffix" [m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "hkdf" [m85, m36] (by decide)
private def m87 : Value sourceTheory.sig := .app "senc" [m75, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "hkdf" [m86, m41] (by decide)
private def m89 : Value sourceTheory.sig := .app "exp" [m6, m76] (by decide)
def m90 : Value sourceTheory.sig := .natural rfl 1
private def m91 : Value sourceTheory.sig := .app "pair" [m45, m45] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m72, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m83, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m90, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m89, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m88, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m39, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m87, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m40, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "sign" [m99, m1] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m88, m92] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m90, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m89, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m100, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m39, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m87, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "Just" [m4] (by decide)
private def m108 : Value sourceTheory.sig := .app "hkdf" [m85, m68] (by decide)
private def m109 : Value sourceTheory.sig := .app "prefix" [m84] (by decide)
def m110 : Value sourceTheory.sig := .fresh 16
private def m111 : Value sourceTheory.sig := .fresh 14
private def m112 : Value sourceTheory.sig := .app "mult" [m76, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "exp" [m6, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "hkdf" [m113, m109] (by decide)
def m115 : Value sourceTheory.sig := .fresh 15
private def m116 : Value sourceTheory.sig := .app "hkdf" [m114, m115] (by decide)
def m117 : Value sourceTheory.sig := .app "hkdf" [m116, m33] (by decide)
private def m118 : Value sourceTheory.sig := .app "suffix" [m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "hkdf" [m118, m36] (by decide)
private def m120 : Value sourceTheory.sig := .app "senc" [m110, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "hkdf" [m119, m41] (by decide)
private def m122 : Value sourceTheory.sig := .app "exp" [m6, m111] (by decide)
def m123 : Value sourceTheory.sig := .natural rfl 2
private def m124 : Value sourceTheory.sig := .app "encap" [m115, m71] (by decide)
private def m125 : Value sourceTheory.sig := .app "Just" [m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m125, m45] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m45, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m33, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m123, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m122, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m121, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m39, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m120, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m40, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "sign" [m134, m12] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m121, m127] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m123, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m122, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m135, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m39, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m120, m140] (by decide)
private def m142 : Value sourceTheory.sig := .pub "setup"
private def m143 : Value sourceTheory.sig := .app "pair" [m142, m29] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m142, m30] (by decide)
def m145 : Value sourceTheory.sig := .fresh 10
def m146 : Value sourceTheory.sig := .fresh 6

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)) "%+" (by decide +kernel) (by decide +kernel) 8 GroundAC.ordered)
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    fresh sourceTheory 2,
    -- UserKeyGen
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("idKey", 0), ("kemPreKey", 2), ("preKey", 1)],
      messages := [("DH_neutral", m0)],
      publicNames := [("A", "Alice")] },
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- UserKeyGen
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("idKey", 3), ("kemPreKey", 5), ("preKey", 4)],
      messages := [("DH_neutral", m0)],
      publicNames := [("A", "Bob")] },
    -- QueryIDS
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
      messages := [("DH_neutral", m0), ("idPk", m2), ("kemPrePk", m4), ("preKeySig", m11), ("prePk", m8)],
      publicNames := [("A", "Bob")] },
    -- QueryIDS
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
      messages := [("DH_neutral", m0), ("idPk", m13), ("kemPrePk", m15), ("preKeySig", m20), ("prePk", m17)],
      publicNames := [("A", "Alice")] },
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    -- SessionStartAsASender
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
      fresh := [("ecdhSk", 8), ("id", 6), ("idKey", 0), ("kemSS", 9), ("kemSk", 2), ("msg", 7)],
      messages := [("DH_neutral", m0), ("preKeySig", m11), ("theirEcdhPk", m8), ("theirIdPk", m2), ("theirKemPk", m4)],
      publicNames := [("AD", "AD"), ("Me", "Alice"), ("Them", "Bob")] },
    fresh sourceTheory 10,
    observe sourceTheory m67,
    send sourceTheory m67,
    -- ReceiverStart
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
      fresh := [("ecdhSk", 4), ("id", 10), ("idKey", 3), ("kemSk", 5)],
      messages := [("DH_neutral", m0), ("ciphertext", m38), ("kemEncap", m46), ("msgKeyIndicator", m42), ("preKeyHash", m50), ("preKeySig", m20), ("signature", m61), ("skemPrePk", m15), ("sprePk", m17), ("theirEcdhPk", m43), ("theirIdPk", m13)],
      publicNames := [("AD", "AD"), ("Me", "Bob"), ("Them", "Alice")] },
    fresh sourceTheory 11,
    -- SomeFreshKemSk
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
      fresh := [("newKemSk", 11)],
      messages := [("DH_neutral", m0)],
      publicNames := [("Me", "Bob"), ("Them", "Alice")] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    -- PublicKeyRatchetNewSenderNoNewKemSS
    GroundBindings.naturalStep sourceTheory 19 (by decide) [("i", 0)] {
      fresh := [("ecdhSk", 12), ("id", 10), ("idKey", 3), ("msg", 13), ("oldKemSk", 5)],
      messages := [("DH_neutral", m0), ("discard0", m7), ("discard1", m69), ("encapPk", m4), ("kemSS", m27), ("maybeMyNewKemPk", m72), ("maybeNewKemSk", m73), ("maybeTheirKemPk", m45), ("rootKey", m74), ("theirEcdhPk", m43), ("theirIdPk", m13)],
      publicNames := [("AD", "AD"), ("Me", "Bob"), ("Them", "Alice")] },
    observe sourceTheory m106,
    send sourceTheory m106,
    -- PublicKeyRatchetNewReceiverNoNewKemSS
    GroundBindings.naturalStep sourceTheory 20 (by decide) [("i", 0)] {
      fresh := [("ecdhSk", 8), ("id", 6), ("idKey", 0), ("kemSk", 2)],
      messages := [("DH_neutral", m0), ("ciphertext", m87), ("discard1", m8), ("discard2", m69), ("encapPk", m4), ("kemSS", m27), ("maybeTheirKemPk", m107), ("maybeTheirNewKemPk", m72), ("msgKeyIndicator", m88), ("rootKey", m74), ("signature", m100), ("theirEcdhPk", m89), ("theirIdPk", m2)],
      publicNames := [("AD", "AD"), ("Me", "Alice"), ("Them", "Bob")] },
    -- NoFreshKemSk
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      messages := [("DH_neutral", m0)],
      publicNames := [("Me", "Alice"), ("Them", "Bob")] },
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    -- PublicKeyRatchetNewSenderSomeNewKemSS
    GroundBindings.naturalStep sourceTheory 18 (by decide) [("i", 1)] {
      fresh := [("ecdhSk", 14), ("id", 6), ("idKey", 0), ("kemSS", 15), ("msg", 16), ("oldKemSk", 2)],
      messages := [("DH_neutral", m0), ("discard0", m22), ("discard1", m107), ("discard2", m27), ("discard3", m4), ("discard4", m108), ("maybeMyNewKemPk", m45), ("maybeNewKemSk", m45), ("rootKey", m109), ("theirEcdhPk", m89), ("theirIdPk", m2), ("theirKemPk", m71)],
      publicNames := [("AD", "AD"), ("Me", "Alice"), ("Them", "Bob")] },
    observe sourceTheory m141,
    send sourceTheory m141,
    -- PublicKeyRatchetNewReceiverWithSomeNewKemSS
    GroundBindings.naturalStep sourceTheory 21 (by decide) [("i", 1)] {
      fresh := [("ecdhSk", 12), ("id", 10), ("idKey", 3), ("kemSk", 11)],
      messages := [("DH_neutral", m0), ("ciphertext", m120), ("discard1", m43), ("discard2", m27), ("discard3", m4), ("discard4", m108), ("kemEncap", m124), ("maybeTheirKemPk", m45), ("maybeTheirNewKemPk", m45), ("msgKeyIndicator", m121), ("rootKey", m109), ("signature", m135), ("theirEcdhPk", m122), ("theirIdPk", m13)],
      publicNames := [("AD", "AD"), ("Me", "Bob"), ("Them", "Alice")] } ]

private theorem sigOK : TamarinDyLean.SigOK sourceTheory.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem executableRun : executableWith rep [] witness = true := by decide +kernel
private theorem freshRun : freshCheck witness := by decide +kernel
private theorem equalRun : (rows witness "Eq").all (equalArguments rep) = true := by decide +kernel

open TamarinDyLean Tamarin
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private theorem powerValue (p : PV) (i : Nat) :
    vl sourceTheory.sig id (.app "exp" [.pub p,.fresh i]) =
    node "exp" [pv (encLit p),fv i] := by
  rw [vl_app sigOK.natsyms (by decide : sourceTheory.sig.hasSym "exp" 2 = true)]
  simp only [List.map_cons,List.map_nil,vl_pub,vl_fresh,id_eq,pvOf_of_nat (rfl : sourceTheory.sig.nat = true)]
  rw [app_exp (rfl : sourceTheory.sig.dh = true)]
  exact mkExp_atom (sigOK.bytes.embedding.pv_app _) (ne_one_of_view (sigOK.bytes.embedding.fv_app _))

private theorem power_ne_neutral (p : PV) (i : Nat) :
    cls (.app "exp" [.pub p,.fresh i]) ≠ cls (.app "DH_neutral" []) := by
  intro eq
  have v := sigOK.respects inj_id eq
  rw [powerValue,vl_app sigOK.natsyms (by decide : sourceTheory.sig.hasSym "DH_neutral" 0 = true),
    app_dh_all (rfl : sourceTheory.sig.dh = true) (by decide : ("DH_neutral" : String) ∈ Signature.dhSyms)] at v
  exact (by decide : ("exp" : String) ≠ "DH_neutral") (node_inj v).1

private theorem power_ne_public (p q : PV) (i : Nat) :
    cls (.app "exp" [.pub p,.fresh i]) ≠ cls (.pub q) := by
  intro eq
  have v := sigOK.respects inj_id eq
  rw [powerValue,vl_pub,pvOf_of_nat (rfl : sourceTheory.sig.nat = true)] at v
  have views := congrArg (fun b : DY.Bytes => b.view? AppF) v
  rw [view_node,sigOK.bytes.embedding.pv_app] at views
  contradiction

private theorem fresh_ne_public (i : Nat) (p : PV) : cls (.fresh i) ≠ cls (.pub p) := by
  intro eq
  have v := sigOK.respects inj_id eq
  rw [vl_fresh,vl_pub,pvOf_of_nat (rfl : sourceTheory.sig.nat = true)] at v
  exact sigOK.bytes.embedding.fv_pv _ _ v

private theorem setup_ne (p q : PV) (different : p ≠ q) :
    cls (.app "pair" [.pub "setup".toUTF8,.pub p]) ≠ cls (.app "pair" [.pub "setup".toUTF8,.pub q]) := by
  intro eq
  have same := free_arg_value sigOK (f := "pair") (xs := [.pub "setup".toUTF8,.pub p]) (ys := [.pub "setup".toUTF8,.pub q]) (by decide) (by decide : sourceTheory.sig.hasSym "pair" 2 = true) (by decide : sourceTheory.sig.hasSym "pair" 2 = true)
    (sigOK.respects inj_id eq) 1 rfl rfl
  change vl sourceTheory.sig id (.pub p) = vl sourceTheory.sig id (.pub q) at same
  rw [vl_pub,vl_pub] at same
  exact different (pvOf_inj same)

private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name,false,xs⟩ q

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 4 ∧ xs = [cls m143.term]) ∨
    (q = 8 ∧ xs = [cls m144.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m143.term]), (8, [m144.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh executableRun freshRun (fun eq => fresh_cls_inj sigOK eq),?_⟩
  intro r hr
  change r ∈ [iMessagePQ3.Eq.deep, iMessagePQ3.Neq.deep, iMessagePQ3.OnlyOnce.deep, iMessagePQ3.PQAttacker.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep witness "Eq" equalRun x y t seen
  · intro θ _ x _ y _ t seen
    apply inequality_of_rows rep witness "Neq" [(m43.term,m0.term), (m43.term,m6.term), (m27.term,m25.term), (m89.term,m0.term), (m89.term,m6.term), (m122.term,m0.term), (m122.term,m6.term), (m115.term,m25.term)] (by decide +kernel) _ seen
    intro u v mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact power_ne_neutral _ _ | exact power_ne_public _ _ _ | exact fresh_ne_public _ _
  · intro θ _ event _ t u ⟨first,second⟩
    change observed "OnlyOnce" [cls event] t at first
    change observed "OnlyOnce" [cls event] u at second
    have left := possibilities_OnlyOnce first
    have right := possibilities_OnlyOnce second
    have apart := setup_ne "Alice".toUTF8 "Bob".toUTF8 (by decide)
    change cls m143.term ≠ cls m144.term at apart
    simp only [List.cons.injEq,and_true] at left right
    change t = u
    rcases left with ⟨ht,hl⟩ | ⟨ht,hl⟩ <;> rcases right with ⟨hu,hr⟩ | ⟨hu,hr⟩
    · exact ht.trans hu.symm
    · exact (apart (hl.symm.trans hr)).elim
    · exact (apart (hr.symm.trans hl)).elim
    · exact ht.trans hu.symm
  · intro θ _ compromised pre ⟨seen,_⟩
    exact (absent (steps := witness) (by rfl) seen).elim

end iMessagePQ3.RatchetRun
