import External.mpinspector_gcp.gcptamarin.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundExclusion
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.ChannelOrigin
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace GCPIOT.HonestRun
open Tamarin.Semantics GroundExecution
open GCPIOT

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev T := GCPIOT.deep

private def m0 : Value T.sig := .fresh 0
private def m1 : Value T.sig := .app "pk" [m0] (by decide)
private def m2 : Value T.sig := .pub "projectId"
private def m3 : Value T.sig := .pub "region"
private def m4 : Value T.sig := .pub "registryId"
def m5 : Value T.sig := .fresh 1
private def m6 : Value T.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value T.sig := .app "pair" [m3, m6] (by decide)
private def m8 : Value T.sig := .app "pair" [m2, m7] (by decide)
private def m9 : Value T.sig := .pub "unused"
private def m10 : Value T.sig := .pub "time"
private def m11 : Value T.sig := .app "pair" [m10, m2] (by decide)
private def m12 : Value T.sig := .fresh 2
private def m13 : Value T.sig := .app "jwt" [m11, m0, m12] (by decide)
private def m14 : Value T.sig := .app "pair" [m9, m13] (by decide)
private def m15 : Value T.sig := .app "pair" [m8, m14] (by decide)
private def m16 : Value T.sig := .fresh 3
private def m17 : Value T.sig := .app "senc" [m15, m16] (by decide)
private def m18 : Value T.sig := .pub "0"
def m19 : Value T.sig := .app "senc" [m18, m16] (by decide)
private def m20 : Value T.sig := .pub "tp"
private def m21 : Value T.sig := .fresh 6
private def m22 : Value T.sig := .fresh 7
private def m23 : Value T.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value T.sig := .app "pair" [m20, m23] (by decide)
private def m25 : Value T.sig := .app "pair" [m5, m24] (by decide)
private def m26 : Value T.sig := .app "senc" [m25, m16] (by decide)
private def m27 : Value T.sig := .fresh 8
private def m28 : Value T.sig := .fresh 9
private def m29 : Value T.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value T.sig := .app "pair" [m20, m29] (by decide)
private def m31 : Value T.sig := .app "pair" [m5, m30] (by decide)
private def m32 : Value T.sig := .app "senc" [m31, m16] (by decide)
private def m33 : Value T.sig := .pub "discon"
private def m34 : Value T.sig := .app "senc" [m33, m16] (by decide)
private def m35 : Value T.sig := .fresh 10
private def m36 : Value T.sig := .app "senc" [m15, m35] (by decide)
private def m37 : Value T.sig := .app "senc" [m18, m35] (by decide)
private def m38 : Value T.sig := .fresh 13
private def m39 : Value T.sig := .fresh 14
private def m40 : Value T.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value T.sig := .app "pair" [m5, m40] (by decide)
private def m42 : Value T.sig := .app "senc" [m41, m35] (by decide)
private def m43 : Value T.sig := .fresh 15
private def m44 : Value T.sig := .app "pair" [m18, m43] (by decide)
private def m45 : Value T.sig := .app "senc" [m44, m35] (by decide)
def m46 : Value T.sig := .pub "Server"
private def m47 : Value T.sig := .pub "serv"
private def m48 : Value T.sig := .pub "dev"
private def m49 : Value T.sig := .pub "devId"
private def m50 : Value T.sig := .app "pair" [m49, m5] (by decide)
private def m51 : Value T.sig := .app "pair" [m48, m50] (by decide)
def m52 : Value T.sig := .app "pair" [m47, m51] (by decide)
private def m53 : Value T.sig := .pub "connack"
private def m54 : Value T.sig := .app "pair" [m53, m19] (by decide)
private def m55 : Value T.sig := .app "pair" [m47, m54] (by decide)
def m56 : Value T.sig := .app "pair" [m48, m55] (by decide)
def m57 : Value T.sig := .pub "dicon"
private def m58 : Value T.sig := .app "pair" [m33, m57] (by decide)
private def m59 : Value T.sig := .app "pair" [m48, m58] (by decide)
def m60 : Value T.sig := .app "pair" [m47, m59] (by decide)
private def m61 : Value T.sig := .pub "puback"
private def m62 : Value T.sig := .app "pair" [m61, m19] (by decide)
private def m63 : Value T.sig := .app "pair" [m47, m62] (by decide)
def m64 : Value T.sig := .app "pair" [m48, m63] (by decide)

def rep : Representatives T.sig.equations :=
  (RootReducer.sourceRules T.sig.rules (by decide +kernel)).representatives

def witness : List (Application T) :=
  [ -- init_server
    GroundBindings.protocolStep T 2 (by decide) {
      publicNames := [("Server", "Server")] },
    fresh T 0,
    fresh T 1,
    fresh T 2,
    -- init_dev
    GroundBindings.protocolStep T 3 (by decide) {
      fresh := [("deviceId", 1), ("keyFmt", 2), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    -- register_dev_in_serv
    GroundBindings.protocolStep T 4 (by decide) {
      fresh := [("deviceId", 1)],
      messages := [("pkDev", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 3,
    -- magical_process_of_key_negotiation
    GroundBindings.protocolStep T 5 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("skDev", 0)],
      messages := [("pkDevInServer", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 4,
    -- dev_send_connect
    GroundBindings.protocolStep T 6 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 5,
    observe T m17,
    send T m17,
    -- serv_send_connack
    GroundBindings.protocolStep T 7 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("session", 5)],
      messages := [("password", m13), ("pkDev", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m19,
    send T m19,
    -- dev_recv_connack
    GroundBindings.protocolStep T 8 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 6,
    fresh T 7,
    -- dev_send_publish
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("payload", 6), ("qos", 7), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m26,
    send T m26,
    -- serv_send_puback
    GroundBindings.protocolStep T 18 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("session", 5)],
      messages := [("payload", m21), ("pkDev", m1), ("qos", m22)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    send T m19,
    -- dev_recv_puback
    GroundBindings.protocolStep T 19 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("payload", 6), ("qos", 7), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 8,
    fresh T 9,
    -- dev_send_publish
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("payload", 8), ("qos", 9), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m32,
    send T m32,
    -- serv_send_puback
    GroundBindings.protocolStep T 18 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("session", 5)],
      messages := [("payload", m27), ("pkDev", m1), ("qos", m28)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    send T m19,
    -- dev_recv_puback
    GroundBindings.protocolStep T 19 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("payload", 8), ("qos", 9), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    -- dev_send_disconnect
    GroundBindings.protocolStep T 9 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("keyFmt", 2), ("session", 4), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m34,
    send T m34,
    -- server_recv_disconnect
    GroundBindings.protocolStep T 10 (by decide) {
      fresh := [("deviceId", 1), ("key", 3), ("session", 5)],
      messages := [("pkDev", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 10,
    -- magical_process_of_key_negotiation
    GroundBindings.protocolStep T 5 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("keyFmt", 2), ("skDev", 0)],
      messages := [("pkDevInServer", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 11,
    -- dev_send_connect
    GroundBindings.protocolStep T 6 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("keyFmt", 2), ("session", 11), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 12,
    observe T m36,
    send T m36,
    -- serv_send_connack
    GroundBindings.protocolStep T 7 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("session", 12)],
      messages := [("password", m13), ("pkDev", m1)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m37,
    send T m37,
    -- dev_recv_connack
    GroundBindings.protocolStep T 8 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("keyFmt", 2), ("session", 11), ("skDev", 0)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 13,
    fresh T 14,
    -- dev_send_subscribe
    GroundBindings.protocolStep T 11 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("keyFmt", 2), ("qos", 14), ("session", 11), ("skDev", 0), ("topic", 13)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    fresh T 15,
    observe T m42,
    send T m42,
    -- serv_send_suback
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("serverQos", 15), ("session", 12)],
      messages := [("pkDev", m1), ("qos", m39), ("topic", m38)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] },
    observe T m45,
    send T m45,
    -- dev_recv_suback
    GroundBindings.protocolStep T 13 (by decide) {
      fresh := [("deviceId", 1), ("key", 10), ("keyFmt", 2), ("session", 11), ("skDev", 0), ("topic", 13)],
      messages := [("desiredQos", m39), ("qos", m43)],
      publicNames := [("Server", "Server"), ("projectId", "projectId"), ("region", "region"), ("registryId", "registryId")] } ]

theorem signatureOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) (by decide +kernel) (by decide +kernel)
    (TamarinDyLean.fresh_cls_inj signatureOK),?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep,GCPIOT.Inequality.deep] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen
  · obtain rfl := List.mem_singleton.mp hr
    intro θ _ x _ t seen
    exact absent (steps := witness) (by rfl) seen

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
private abbrev pair (x y : Message) : Message := .app "pair" [x,y]
private abbrev lit (s : String) : Message := .pub s.toUTF8

/-- No Running action in the source uses both the device role and the
connection-acknowledgment tag in these fields. -/
theorem noConnackRunning (a b payload : Message) (t : Rat) :
    ¬ (actionsTrace witness).actionOccursAt ⟨"Running",false,
       [cls a,cls b,cls (pair (lit "dev") (pair (lit "serv") (pair (lit "connack") payload)))]⟩ t := by
  intro seen
  let tags : TagSignature FV PV T.sig.equations := ⟨by decide +kernel,by decide +kernel,by
    intro x y same
    exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective signatureOK rfl rfl rfl same))⟩
  obtain ⟨ep,impossible,_⟩ := T.taggedEmission admissible.1 tags seen
    [⟨2,[.left],"dev"⟩,⟨2,[.right,.right,.left],"connack"⟩] (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (MsgE.applySym "fst" [cls (pair _ _)]) = _
        rw [TupleTags.left_pair tags.fstEq]
        rfl
      · change some (MsgE.applySym "fst" [MsgE.applySym "snd" [MsgE.applySym "snd" [cls (pair _ _)]]]) = _
        rw [TupleTags.right_pair tags.sndEq,TupleTags.right_pair tags.sndEq,TupleTags.left_pair tags.fstEq]
        rfl)
  change ep ∈ [] at impossible
  contradiction

end GCPIOT.HonestRun
