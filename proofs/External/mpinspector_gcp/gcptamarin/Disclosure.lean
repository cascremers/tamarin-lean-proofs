import External.mpinspector_gcp.gcptamarin.HonestRun

namespace GCPIOT.Disclosure
open Tamarin.Semantics GroundExecution
open HonestRun (T rep)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev V := Value T.sig
private def pair (a b : V) : V := .app "pair" [a,b] (by simp only [List.length_cons, List.length_nil]; decide)
private def enc (m k : V) : V := .app "senc" [m,k] (by simp only [List.length_cons, List.length_nil]; decide)
private def left (p : V) := construct T "fst" [p] (by simp only [List.length_cons, List.length_nil]; decide)
private def right (p : V) := construct T "snd" [p] (by simp only [List.length_cons, List.length_nil]; decide)
private def firstKey : V := .fresh 3
private def secondKey : V := .fresh 10
def device : V := .fresh 1
def server : V := .pub "Server"
def payload : V := .fresh 6
def topic : V := .fresh 13
private def publishValues := pair payload (.fresh 7)
private def publishBody := pair (.pub "tp") publishValues
def publication := pair device publishBody
private def subscriptionBody := pair topic (.fresh 14)
private def subscription := pair device subscriptionBody

/-- The source has a distinct rule for disclosure of a negotiated channel key. -/
private def disclose (key : Nat) : Application T :=
  GroundBindings.protocolStep T 1 (by decide) {
    publicNames := [("Server","Server")], fresh := [("deviceId",1),("key",key)] }

private def openRecord (record key : V) : Application T :=
  construct T "sdec" [enc record key,key] (by simp only [List.length_cons, List.length_nil]; decide)

/-- Extend the existing honest trace by the device's ordinary unsubscribe and
the explicit channel-key disclosures. The recorded publications and subscription
are those already exchanged by the participants. -/
def witness : List (Application T) := HonestRun.witness ++ [
  GroundBindings.protocolStep T 14 (by decide) {
    publicNames := [("Server","Server"),("projectId","projectId"),("region","region"),("registryId","registryId")],
    fresh := [("deviceId",1),("key",10),("keyFmt",2),("session",11),("skDev",0),("topic",13)],
    messages := [("qos",.fresh 15)] },
  disclose 3, observe T firstKey, openRecord publication firstKey,
  send T publication, left publication, send T device, right publication,
  right publishBody, left publishValues, send T payload,
  disclose 10, observe T secondKey, openRecord subscription secondKey,
  right subscription, left subscriptionBody, send T topic ]

theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) (by decide +kernel) (by decide +kernel)
    (TamarinDyLean.fresh_cls_inj HonestRun.signatureOK), ?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep, GCPIOT.Inequality.deep] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen
  · obtain rfl := List.mem_singleton.mp hr
    intro θ _ x _ t seen
    exact absent (steps := witness) (by rfl) seen

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

/-- A secret label and a knowledge event on this trace rule out either branch of
the source secrecy formula. Its exception tests the action named Reveal. -/
theorem incompatible {role : String} {who : V} {label : String} {value : V} {i j : Nat}
    (secret : hasAction rep witness i "Secret" [(pair (.pub role) who).term,(Value.pub label : V).term,value.term] = true)
    (known : hasAction rep witness j "K" [value.term] = true)
    (claim : ∀ tr, T.IsAdmissibleTrace tr → ∀ (θ : Valuation FV PV), θ.RespectsSorts T.sig →
      ∀ a : Message, a.Built T.sig → ∀ m : Message, m.Built T.sig → ∀ t : Rat,
        tr.actionOccursAt ⟨"Secret",false,[cls (.app "pair" [.pub role.toUTF8,a]),cls (.pub label.toUTF8),cls m]⟩ t →
        (¬ ∃ u, tr.actionOccursAt ⟨"K",false,[cls m]⟩ u) ∨
          ∃ x : Message, x.Built T.sig ∧ ∃ data : Message, data.Built T.sig ∧ ∃ u,
            tr.actionOccursAt ⟨"Reveal",false,[cls x,cls data]⟩ u ∧ tr.actionOccursAt ⟨"Honest",false,[cls x]⟩ t) : False := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  rcases claim _ admissible θ b.sorted who.term who.built value.term value.built _
    (hasAction_sound secret) with hidden | ⟨_,_,_,_,_,leak,_⟩
  · exact hidden ⟨_,hasAction_sound known⟩
  · exact absent (steps := witness) (by rfl) leak

end GCPIOT.Disclosure
