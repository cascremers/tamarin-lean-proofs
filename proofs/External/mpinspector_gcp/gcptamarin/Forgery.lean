import External.mpinspector_gcp.gcptamarin.HonestRun
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.GroundPattern

/-!
Two traces in which the adversary forges protection-layer messages after the
source's `reveal_tls_key` rule discloses the negotiated channel key. That rule
records only `Src_Tls_Keyout`; no `Reveal` action occurs in either trace.

In `deviceWitness` the server registers the device but never acts again. The
device connects, subscribes, unsubscribes and publishes, and the adversary
answers each request with an acknowledgement encrypted under the disclosed key.

In `serverWitness` the device connects honestly and the server accepts the
connection. The adversary decrypts the connection request to learn the device
identifier and sends the server a publish that the device never made.
-/

namespace GCPIOT.Forgery
open Tamarin.Semantics GroundExecution
open HonestRun (T rep)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev V := Value T.sig
private def pair (a b : V) : V := .app "pair" [a,b] (by simp only [List.length_cons, List.length_nil]; decide)
private def enc (m k : V) : V := .app "senc" [m,k] (by simp only [List.length_cons, List.length_nil]; decide)

private def skDev : V := .fresh 0
private def pkDev : V := .app "pk" [skDev] (by decide)
def device : V := .fresh 1
private def keyFmt : V := .fresh 2
def key : V := .fresh 3
def server : V := .pub "Server"
private def zero : V := .pub "0"

/-- The acknowledgement the adversary forges for CONNACK, UNSUBACK and PUBACK. -/
def ack : V := enc zero key
private def subackMsg := pair zero zero
private def suback := enc subackMsg key

private def clientTail := pair (.pub "region") (pair (.pub "registryId") device)
private def clientId := pair (.pub "projectId") clientTail
private def password : V :=
  .app "jwt" [pair (.pub "time") (.pub "projectId"),skDev,keyFmt] (by decide)
private def connectArgs := pair clientId (pair (.pub "unused") password)
private def conn := enc connectArgs key

/-- The forged publish arguments, with payload and quality of service `'0'`. -/
def publishArgs : V := pair device (pair (.pub "tp") (pair zero zero))
private def publish := enc publishArgs key

private def names : List (String × String) :=
  [("Server","Server"),("projectId","projectId"),("region","region"),("registryId","registryId")]

/-- Initialization, key negotiation, its disclosure and the device's connection request. -/
private def setup : List (Application T) := [
  -- init_server
  GroundBindings.protocolStep T 2 (by decide) { publicNames := [("Server","Server")] },
  fresh T 0, fresh T 1, fresh T 2,
  -- init_dev
  GroundBindings.protocolStep T 3 (by decide) {
    fresh := [("deviceId",1),("keyFmt",2),("skDev",0)], publicNames := names },
  -- register_dev_in_serv
  GroundBindings.protocolStep T 4 (by decide) {
    fresh := [("deviceId",1)], messages := [("pkDev",pkDev)], publicNames := names },
  fresh T 3,
  -- magical_process_of_key_negotiation
  GroundBindings.protocolStep T 5 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("skDev",0)],
    messages := [("pkDevInServer",pkDev)], publicNames := names },
  -- reveal_tls_key
  GroundBindings.protocolStep T 1 (by decide) {
    fresh := [("deviceId",1),("key",3)], publicNames := [("Server","Server")] },
  observe T key,
  fresh T 4,
  -- dev_send_connect
  GroundBindings.protocolStep T 6 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("session",4),("skDev",0)], publicNames := names } ]

/-- The device commits to the forged UNSUBACK at step 25 and to the forged
PUBACK at step 30. -/
def deviceWitness : List (Application T) := setup ++ [
  publicName T "0",
  construct T "senc" [zero,key] (by decide),
  send T ack,
  -- dev_recv_connack
  GroundBindings.protocolStep T 8 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("session",4),("skDev",0)], publicNames := names },
  fresh T 5, fresh T 6,
  -- dev_send_subscribe
  GroundBindings.protocolStep T 11 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("qos",6),("session",4),("skDev",0),("topic",5)],
    publicNames := names },
  construct T "pair" [zero,zero] (by decide),
  construct T "senc" [subackMsg,key] (by decide),
  send T suback,
  -- dev_recv_suback
  GroundBindings.protocolStep T 13 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("session",4),("skDev",0),("topic",5)],
    messages := [("desiredQos",.fresh 6),("qos",zero)], publicNames := names },
  -- dev_send_unsubcribe
  GroundBindings.protocolStep T 14 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("session",4),("skDev",0),("topic",5)],
    messages := [("qos",zero)], publicNames := names },
  send T ack,
  -- dev_recv_unsuback
  GroundBindings.protocolStep T 16 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("session",4),("skDev",0),("topic",5)],
    messages := [("qos",zero)], publicNames := names },
  fresh T 7, fresh T 8,
  -- dev_send_publish
  GroundBindings.protocolStep T 17 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("payload",7),("qos",8),("session",4),("skDev",0)],
    publicNames := names },
  send T ack,
  -- dev_recv_puback
  GroundBindings.protocolStep T 19 (by decide) {
    fresh := [("deviceId",1),("key",3),("keyFmt",2),("payload",7),("qos",8),("session",4),("skDev",0)],
    publicNames := names } ]

/-- The server commits to the forged publish at step 28. -/
def serverWitness : List (Application T) := setup ++ [
  observe T conn,
  send T conn,
  fresh T 5,
  -- serv_send_connack
  GroundBindings.protocolStep T 7 (by decide) {
    fresh := [("deviceId",1),("key",3),("session",5)],
    messages := [("password",password),("pkDev",pkDev)], publicNames := names },
  construct T "sdec" [conn,key] (by decide),
  construct T "fst" [connectArgs] (by decide),
  construct T "snd" [clientId] (by decide),
  construct T "snd" [clientTail] (by decide),
  construct T "snd" [pair (.pub "registryId") device] (by decide),
  publicName T "tp",
  publicName T "0",
  construct T "pair" [zero,zero] (by decide),
  construct T "pair" [.pub "tp",pair zero zero] (by decide),
  construct T "pair" [device,pair (.pub "tp") (pair zero zero)] (by decide),
  construct T "senc" [publishArgs,key] (by decide),
  send T publish,
  -- serv_send_puback
  GroundBindings.protocolStep T 18 (by decide) {
    fresh := [("deviceId",1),("key",3),("session",5)],
    messages := [("payload",zero),("pkDev",pkDev),("qos",zero)], publicNames := names } ]

theorem deviceAdmissible : T.IsAdmissibleTrace (actionsTrace deviceWitness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) (by decide +kernel) (by decide +kernel)
    (TamarinDyLean.fresh_cls_inj HonestRun.signatureOK), ?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep, GCPIOT.Inequality.deep] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep deviceWitness "Eq" (by decide +kernel) x y t seen
  · obtain rfl := List.mem_singleton.mp hr
    intro θ _ x _ t seen
    exact absent (steps := deviceWitness) (by rfl) seen

theorem serverAdmissible : T.IsAdmissibleTrace (actionsTrace serverWitness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) (by decide +kernel) (by decide +kernel)
    (TamarinDyLean.fresh_cls_inj HonestRun.signatureOK), ?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep, GCPIOT.Inequality.deep] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep serverWitness "Eq" (by decide +kernel) x y t seen
  · obtain rfl := List.mem_singleton.mp hr
    intro θ _ x _ t seen
    exact absent (steps := serverWitness) (by rfl) seen

/-- A pair satisfies a pair pattern when both components satisfy theirs. -/
theorem matchedPair {l r : GroundPattern} {a b : Message}
    (hl : l.Holds (Msg.cls T.sig.equations a)) (hr : r.Holds (Msg.cls T.sig.equations b)) :
    (l.pair r).Holds (Msg.cls T.sig.equations (.app "pair" [a, b])) := by
  change l.Holds _ ∧ r.Holds _
  rw [TupleTags.left_pair (by decide +kernel), TupleTags.right_pair (by decide +kernel)]
  exact ⟨hl, hr⟩

end GCPIOT.Forgery
