import External.mpinspector_gcp.gcptamarin.Disclosure

namespace GCPIOT.secrecy_serv_UnsubscribeTopic
open Tamarin.Semantics GroundExecution
open HonestRun (T rep)
open Disclosure (V device server topic)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def unsubscribeArgs : V :=
  .app "pair" [device,topic] (by simp only [List.length_cons, List.length_nil]; decide)

/-- The server's unsubscribe rule reads the device identifier and the topic in
the clear. After the disclosures, the adversary knows both and can send the
pair, so the server labels the subscribed topic as secret after it is known. -/
def witness : List (Application T) := Disclosure.witness ++ [
  construct T "pair" [device,topic] (by simp only [List.length_cons, List.length_nil]; decide),
  send T unsubscribeArgs,
  GroundBindings.protocolStep T 15 (by decide) {
    publicNames := [("Server","Server"),("projectId","projectId"),("region","region"),("registryId","registryId")],
    fresh := [("deviceId",1),("key",10),("serverQos",15),("session",12)],
    messages := [("pkDev",.app "pk" [.fresh 0] (by decide)),("topic",topic)] } ]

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

theorem refutation : ¬ GCPIOT.secrecy_serv_UnsubscribeTopic := by
  intro claim
  have secret : hasAction rep witness 77 "Secret"
      [(Value.app "pair" [.pub "serv",server] (by decide) : V).term,
       (Value.pub "unsubTopic" : V).term,topic.term] = true := by decide +kernel
  have known : hasAction rep witness 74 "K" [topic.term] = true := by decide +kernel
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  rcases claim _ admissible θ b.sorted server.term server.built topic.term topic.built _
    (hasAction_sound secret) with hidden | ⟨_,_,_,_,_,leak,_⟩
  · exact hidden ⟨_,hasAction_sound known⟩
  · exact absent (steps := witness) (by rfl) leak

#tamarin_check_axioms refutation
end GCPIOT.secrecy_serv_UnsubscribeTopic
