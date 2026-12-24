import Distribution.examples.features.noise.Shared.NoiseIKTranscriptKeys
import Distribution.examples.features.noise.Shared.NoiseIKRevealPrefix

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev chosenShare (d : Bool) (ephemeral longTerm : C) := if d then ephemeral else longTerm

theorem peerProtection {ex d e s} (h : Protected ex d (chosenShare d e s)) : peerSafe ex e s := by
  cases d
  · exact .inr h
  · exact .inl h

theorem ownInPrefix {ex n e s} (valid : Valid ex) (own : ownSafe ex e s) : ownSafe (ex.take n) e s := by
  rcases own with h|h
  · exact .inl fun ⟨t,ev⟩ => h ⟨t,(observedPrefix valid ev).choose_spec.2.2⟩
  · exact .inr fun ⟨t,ev⟩ => h ⟨t,(observedPrefix valid ev).choose_spec.2.2⟩

private theorem authenticatedPeer {ex i σ n} (valid : Valid ex) (f : Fire ex i R[2] σ) (lt : i < n)
    (key : hidden (ex.take n) (initiatorKey σ)) :
    Seen ex "HonestEk" (cls (share (V σ "re0"))) ∧ Seen ex "HonestPk" (cls (share (V σ "rs"))) := by
  let small := ex.take n
  have ok := ex.valid_take valid n
  obtain ⟨packet,_,_,ad⟩ := receivedTranscript ok (inPrefix f lt) key
  have g : Fire ex packet.index R[6] packet.subst := fromPrefix packet.send
  have eqE := congrArg lastHashField ad
  simp only [lastPair] at eqE
  have eqS := congrArg (fun q => staticField (previousHash q)) ad
  simp only [previousPair,responderStaticField valid g,initiatorStaticField valid f] at eqS
  have eph := fromEphemeral valid g R[6].premises[2] (List.getElem_mem ..) (F packet.subst "e0") (.inl rfl) rfl
  have stat := responderStaticIssued valid g
  exact ⟨eqE ▸ (shareClass _).symm ▸ eph.honest valid,
    eqS ▸ (shareClass _).symm ▸ stat.honest valid⟩

/-- A peer key kept secret through acceptance authenticates the responder
and both of its shares. The other peer key can then protect the payload after
the first one is disclosed. -/
theorem initiatorForward {ex : Exe} (valid : Valid ex) {e me re peer msg : C} {t : Rat}
    (claim : ex.trace.actionOccursAt (row "Secret_IK_2_Initiator" [e,me,re,peer,msg]) t)
    (own : ownSafe ex e me) (d : Bool)
    (honest : Seen ex (honesty d) (chosenShare d re peer))
    (early : ¬ SeenBefore ex (disclosure d) (chosenShare d re peer) t)
    (late : ¬ Seen ex (disclosure (!d)) (chosenShare (!d) re peer)) : ¬ Seen ex "K" msg := by
  by_cases leak : Seen ex (disclosure d) (chosenShare d re peer)
  · obtain ⟨ep,found,σ,i,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid claim
    change ep ∈ [(R[2],R[2].actions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := (show
      cls (share (F σ "e")) = e ∧ cls (share (F σ "s")) = me ∧ cls (share (V σ "re0")) = re ∧
      cls (share (V σ "rs")) = peer ∧ cls (V σ "payload") = msg ∧ True from
      ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1),Option.some.inj (col eq 2),
       Option.some.inj (col eq 3),Option.some.inj (col eq 4),trivial⟩)
    obtain ⟨n,lt,quiet⟩ := beforeDisclosure valid f (by cases d <;> decide +kernel) early leak
    have guarded := initiatorKeyHidden (ex.valid_take valid n) (inPrefix f lt)
      (ownInPrefix valid own) (peerProtection quiet)
    have both := authenticatedPeer valid f lt guarded
    apply initiatorSecret valid claim own
    cases d
    · exact .inl ⟨both.1,late⟩
    · exact .inr ⟨both.2,late⟩
  · exact initiatorSecret valid claim own (peerProtection ⟨honest,leak⟩)

end secrecy_2_IK.Security
