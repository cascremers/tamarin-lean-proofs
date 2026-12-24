import External.mpinspector_gcp.gcptamarin.Forgery

namespace GCPIOT.aliveness_serv_dev_PUBLISH
open Tamarin.Semantics GroundExecution Forgery
open HonestRun (rep)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private abbrev sourceTheory := GCPIOT.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace serverWitness).actionOccursAt ⟨name, false, xs⟩ q

theorem refutation : ¬ GCPIOT.aliveness_serv_dev_PUBLISH := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace serverWitness) serverAdmissible θ b.sorted
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_a, cls msg_b, cls (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "pubTopic".toUTF8), msg_t])])])] time_i) → ((∃ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id ∧ (∃ (time_j : Rat), (observed "Create" [cls (.pub "pub".toUTF8), cls (.pub "dev".toUTF8), cls msg_id] time_j))) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_data : Message), InDomain sourceTheory.sig .msg msg_data ∧ (∃ (time_r : Rat), ((observed "Reveal" [cls msg_C, cls msg_data] time_r) ∧ (observed "Honest" [cls msg_C] time_i))))))))))) at claimed
  rcases claimed server.term server.built device.term device.built publishArgs.term publishArgs.built _
      (hasAction_sound (i := 28) (rep := rep) («as» := serverWitness) (name := "Commit")
        (args := [server.term, device.term, (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "pubTopic".toUTF8), publishArgs.term])])])]) (by decide +kernel))
    with ⟨_, _, _, seen⟩ | ⟨_, _, _, _, _, leak, _⟩
  · refine (GroundPattern.absent HonestRun.signatureOK rfl (by decide +kernel) (by decide +kernel) serverWitness "Create"
      [.fixed (.pub "pub".toUTF8), .fixed (.pub "dev".toUTF8), .any]
      (by decide +kernel) ?_ seen).elim
    exact ⟨rfl, rfl, True.intro, True.intro⟩
  · exact (absent (steps := serverWitness) (f := _) (by rfl) leak).elim

#tamarin_check_axioms refutation

end GCPIOT.aliveness_serv_dev_PUBLISH
