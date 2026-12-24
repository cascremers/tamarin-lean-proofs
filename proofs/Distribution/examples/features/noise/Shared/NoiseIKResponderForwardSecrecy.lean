import Distribution.examples.features.noise.Shared.NoiseIKPrefixWeights
import Distribution.examples.features.noise.Shared.NoiseIKResponderSecrecy

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem authenticatedFirstFlight {ex i σ n} (valid : Valid ex) (recv : Fire ex i R[5] σ) (lt : i < n)
    (key : hidden (ex.take n) (firstReceiveKey σ)) :
    Seen ex "HonestEk" (cls (share (V σ "re0"))) ∧ Seen ex "HonestPk" (cls (share (V σ "rs4"))) := by
  obtain ⟨j,τ,send,ad⟩ := receivedFirstTranscript (ex.valid_take valid n) (inPrefix recv lt) key
  have g : Fire ex j R[1] τ := fromPrefix send
  have ephEq := congrArg (fun q => lastHashField (previousHash q)) ad
  simp only [previousPair,lastPair] at ephEq
  have boxEq := congrArg lastHashField ad
  simp only [lastPair] at boxEq
  have staticEq := sameStaticShare boxEq
  have ek := fromEphemeral valid g R[1].premises[2] (List.getElem_mem ..) (F τ "e0") (.inl rfl) rfl
  have sk := initiatorStaticIssued valid g
  exact ⟨ephEq ▸ (shareClass _).symm ▸ ek.honest valid,staticEq ▸ (shareClass _).symm ▸ sk.honest valid⟩

/-- An authenticated first flight registers both initiator shares. The
undisclosed one then protects the response throughout the execution. -/
theorem responderThroughAcceptance {ex : Exe} (valid : Valid ex) {e me re peer msg : C} {t : Rat}
    (claim : ex.trace.actionOccursAt (row "Secret_IK_2_Responder" [e,me,re,peer,msg]) t)
    (own : ownSafe ex e me) (d : Bool) (quiet : ¬ SeenBefore ex "RevealLtk" me t)
    (honest : Seen ex (honesty d) (chosenShare d re peer))
    (early : ¬ SeenBefore ex (disclosure d) (chosenShare d re peer) t)
    (late : ¬ Seen ex (disclosure (!d)) (chosenShare (!d) re peer)) : ¬ Seen ex "K" msg := by
  obtain ⟨ep,found,σ,i,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid claim
  change ep ∈ [(R[6],R[6].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := (show
    cls (share (F σ "e0")) = e ∧ cls (share (F σ "s")) = me ∧ cls (share (V σ "re")) = re ∧
    cls (share (V σ "rs")) = peer ∧ cls (V σ "payload") = msg ∧ True from
    ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1),Option.some.inj (col eq 2),
     Option.some.inj (col eq 3),Option.some.inj (col eq 4),trivial⟩)
  obtain ⟨ep,found,τ,j,earlier,recv,state⟩ := f.origin valid R[6].premises[0] (.head _)
  change ep ∈ [(R[5],R[5].conclusions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  have ephEq : cls (share (V τ "re0")) = cls (share (V σ "re")) := Option.some.inj (col state 4)
  have peerEq : cls (share (V τ "rs4")) = cls (share (V σ "rs")) := Option.some.inj (col state 6)
  have ownEq : cls (F τ "s") = cls (F σ "s") := Option.some.inj (col state 5)
  have shareEq := (shareClass _).trans ((congrArg publicShare ownEq).trans (shareClass _).symm)
  have non := noDisclosureInPrefix valid quiet
  have remoteQuiet := noDisclosureInPrefix valid early
  have guarded : weight (ex.take i) (V τ "re0") = 1 ∨ weight (ex.take i) (V τ "rs4") = 1 := by
    cases d
    · exact .inr (prefixWeight (d := false) valid _ (peerEq ▸ honest) (peerEq ▸ remoteQuiet))
    · exact .inl (prefixWeight (d := true) valid _ (ephEq ▸ honest) (ephEq ▸ remoteQuiet))
  have small := firstReceiveHiddenOfWeight (ex.valid_take valid i) (inPrefix recv earlier) (shareEq ▸ non) guarded
  have both := authenticatedFirstFlight valid recv earlier small
  apply responderSecret valid claim own
  cases d
  · exact .inl ⟨ephEq ▸ both.1,late⟩
  · exact .inr ⟨peerEq ▸ both.2,late⟩

theorem responderForward {ex : Exe} (valid : Valid ex) {e me re peer msg : C} {t : Rat}
    (claim : ex.trace.actionOccursAt (row "Secret_IK_2_Responder" [e,me,re,peer,msg]) t)
    (d : Bool) (quiet : ¬ Seen ex "RevealLtk" me)
    (honest : Seen ex (honesty d) (chosenShare d re peer))
    (early : ¬ SeenBefore ex (disclosure d) (chosenShare d re peer) t)
    (late : ¬ Seen ex (disclosure (!d)) (chosenShare (!d) re peer)) : ¬ Seen ex "K" msg :=
  responderThroughAcceptance valid claim (.inr quiet) d (fun ⟨u,h,_⟩ => quiet ⟨u,h⟩) honest early late

end secrecy_2_IK.Security
