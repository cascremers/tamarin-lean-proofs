import Distribution.examples.features.noise.Shared.NoiseIKCiphertextOrigins

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem initiatorSecret {ex : Exe} (valid : Valid ex) {e me re peer msg : C} {t : Rat}
    (claim : ex.trace.actionOccursAt (row "Secret_IK_2_Initiator" [e,me,re,peer,msg]) t)
    (own : ownSafe ex e me) (remote : peerSafe ex re peer) : ¬ Seen ex "K" msg := by
  obtain ⟨ep,mem,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid claim
  change ep ∈ [(R[2],R[2].actions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := (show
    cls (share (F σ "e")) = e ∧ cls (share (F σ "s")) = me ∧ cls (share (V σ "re0")) = re ∧
    cls (share (V σ "rs")) = peer ∧ cls (V σ "payload") = msg ∧ True from
    ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1),Option.some.inj (col eq 2),
     Option.some.inj (col eq 3),Option.some.inj (col eq 4),trivial⟩)
  have key := initiatorKeyHidden valid fire own remote
  obtain ⟨packet,sameKey,payload⟩ := receivedPacket valid fire key
  rw [← payload]
  apply payloadSecret valid packet
  change DHObservation.marked (view ex (cls (responderKey packet.subst))) = true
  rw [sameKey]; exact key

end secrecy_2_IK.Security
