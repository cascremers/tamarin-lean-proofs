import Distribution.examples.features.noise.Shared.NoiseIKNetworkKeys

namespace secrecy_2_IK.Security
open Tamarin.Semantics DHObservation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def creationNames := ["Init_Handshake_Initiator","Init_Handshake_Responder","HandshakeState_Initiator_0","HandshakeState_Responder_0"]
private def staticState (ex : Exe) (p : GFact FV PV E) := p.name ∈ creationNames →
  let input := p.name == "Init_Handshake_Initiator" || p.name == "Init_Handshake_Responder"
  Issued ex false (p.args.getD (if input then 2 else 3) (cls (pub "")))

private theorem staticStep {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (member : r ∈ allRules)
    (pre : ∀ p ∈ r.premises, staticState ex (p.inst E σ))
    (p : Fact TheoryTerm) (mem : p ∈ r.conclusions ++ r.actions) : staticState ex (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ T.namedOutputs creationNames := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[0],R[0].conclusions[0]),(R[4],R[4].conclusions[0]),(R[19],R[19].conclusions[1]),(R[24],R[24].conclusions[1])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact pre R[0].premises[0] (.head _) (by change "Init_Handshake_Initiator" ∈ creationNames; decide +kernel)
  · exact pre R[4].premises[0] (.head _) (by change "Init_Handshake_Responder" ∈ creationNames; decide +kernel)
  · exact fromStatic valid fire R[19].premises[1] (List.getElem_mem ..) (F σ "ltk") rfl rfl
  · exact fromStatic valid fire R[24].premises[1] (List.getElem_mem ..) (F σ "ltk") rfl rfl

theorem responderStaticIssued {ex i σ} (valid : Valid ex) (send : Fire ex i R[6] σ) :
    Issued ex false (cls (F σ "s")) := by
  obtain ⟨ep,found,τ,_,_,first,eq⟩ := send.origin valid R[6].premises[0] (.head _)
  change ep ∈ [(R[5],R[5].conclusions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  have key := Execution.Fired.premise_invariant valid (staticState ex) (fun f => staticStep valid f)
    first R[5].premises[0] (.head _) (by change "HandshakeState_Responder_0" ∈ creationNames; decide +kernel)
  exact (show cls (F τ "s") = cls (F σ "s") from Option.some.inj (col eq 5)) ▸ key

abbrev keyRound (name : String) (ck a b : M) : M := .app name [tuple (.app "kdf1" [tuple ck a]) b]
abbrev responderKey (σ : GS) := keyRound "kdf2" (V σ "ck") (dh (share (V σ "re")) (F σ "e0")) (dh (share (V σ "rs")) (F σ "e0"))
abbrev initiatorKey (σ : GS) := keyRound "kdf2" (V σ "ck") (dh (share (V σ "re0")) (F σ "e")) (dh (share (V σ "re0")) (F σ "s"))
abbrev ownSafe (ex : Exe) (e s : C) := (¬ Seen ex "RevealEk" e) ∨ (¬ Seen ex "RevealLtk" s)
abbrev peerSafe (ex : Exe) (e s : C) := Protected ex true e ∨ Protected ex false s

private theorem roundHidden {ex} (name : String) (choice : name = "kdf1" ∨ name = "kdf2") (ck a b : M)
    (someSecret : hidden ex ck ∨ hidden ex a ∨ hidden ex b) : hidden ex (keyRound name ck a b) := by
  rcases someSecret with chain | left | right
  · exact deriveLeft name choice _ _ (deriveLeft _ (Or.inl rfl) _ _ chain)
  · exact deriveLeft name choice _ _ (deriveRight _ (Or.inl rfl) _ _ left)
  · exact deriveRight name choice _ _ right

private theorem ownWeight {ex e} (valid : Valid ex) (x : M) (reg : Issued ex e (cls x))
    (quiet : ¬ Seen ex (disclosure e) (cls (share x))) : weight ex x = 1 :=
  protectedWeight valid x ⟨(shareClass x).symm ▸ reg.honest valid,quiet⟩

private theorem sameHidden {ex a b} (eq : cls a = cls b) (h : hidden ex a) : hidden ex b := by
  change marked (view ex (cls a)) = true at h
  change marked (view ex (cls b)) = true
  rw [← eq]; exact h

theorem responderKeyHidden {ex i σ} (valid : Valid ex) (send : Fire ex i R[6] σ)
    (own : ownSafe ex (cls (share (F σ "e0"))) (cls (share (F σ "s"))))
    (peer : peerSafe ex (cls (share (V σ "re"))) (cls (share (V σ "rs")))) : hidden ex (responderKey σ) := by
  rcases own with eph | static
  · have key := fromEphemeral valid send R[6].premises[2] (List.getElem_mem ..) (F σ "e0") (Or.inl rfl) rfl
    have w := ownWeight valid _ key eph
    apply roundHidden _ (Or.inr rfl)
    rcases peer with remote | remote
    · exact Or.inr (Or.inl (sharedHidden (protectedWeight valid _ remote) w))
    · exact Or.inr (Or.inr (sharedHidden (protectedWeight valid _ remote) w))
  · obtain ⟨ep,he,τ,_,_,first,eq⟩ := send.origin valid R[6].premises[0] (.head _)
    change ep ∈ [(R[5],R[5].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (F τ "s") = cls (F σ "s") := Option.some.inj (col eq 5)
    have pubEq : cls (share (F τ "s")) = cls (share (F σ "s")) := (shareClass _).trans ((congrArg publicShare same).trans (shareClass _).symm)
    have reg := Execution.Fired.premise_invariant valid (staticState ex) (fun f => staticStep valid f) first R[5].premises[0] (.head _)
      (by change "HandshakeState_Responder_0" ∈ creationNames; decide +kernel)
    have w := ownWeight valid (F τ "s") reg (pubEq ▸ static)
    apply roundHidden _ (Or.inr rfl) _ _ _ (Or.inl ?_)
    apply sameHidden (Option.some.inj (col eq 2))
    apply roundHidden "kdf1" (Or.inl rfl)
    rcases peer with h | h
    · have re : cls (share (V τ "re0")) = cls (share (V σ "re")) := Option.some.inj (col eq 4)
      exact Or.inr (Or.inl (sharedHidden (protectedWeight valid _ (re ▸ h)) w))
    · have rs : cls (share (V τ "rs4")) = cls (share (V σ "rs")) := Option.some.inj (col eq 6)
      exact Or.inr (Or.inr (sharedHidden (protectedWeight valid _ (rs ▸ h)) w))

theorem initiatorKeyHidden {ex i σ} (valid : Valid ex) (receive : Fire ex i R[2] σ)
    (own : ownSafe ex (cls (share (F σ "e"))) (cls (share (F σ "s"))))
    (peer : peerSafe ex (cls (share (V σ "re0"))) (cls (share (V σ "rs")))) : hidden ex (initiatorKey σ) := by
  obtain ⟨ep,he,τ,_,_,first,eq⟩ := receive.origin valid R[2].premises[0] (.head _)
  change ep ∈ [(R[1],R[1].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have s : cls (F τ "s") = cls (F σ "s") := Option.some.inj (col eq 5)
  have e : cls (F τ "e0") = cls (F σ "e") := Option.some.inj (col eq 4)
  have eKey := fromEphemeral valid first R[1].premises[2] (List.getElem_mem ..) (F τ "e0") (Or.inl rfl) rfl
  have sKey : Issued ex false (cls (F τ "s")) := by
    have state := Execution.Fired.premise_invariant valid (staticState ex) (fun f => staticStep valid f) first R[1].premises[0] (.head _)
      (by change "HandshakeState_Initiator_0" ∈ creationNames; decide +kernel)
    exact state
  rcases peer with remote | remote
  · have w := protectedWeight valid _ remote
    apply roundHidden _ (Or.inr rfl)
    rcases own with safe | safe
    · exact Or.inr (Or.inl (sharedHidden w (ownWeight (e := true) valid _ (e ▸ eKey) safe)))
    · exact Or.inr (Or.inr (sharedHidden w (ownWeight (e := false) valid _ (s ▸ sKey) safe)))
  · have rs : cls (share (V τ "rs")) = cls (share (V σ "rs")) := Option.some.inj (col eq 6)
    have w := protectedWeight valid (V τ "rs") (rs ▸ remote)
    apply roundHidden _ (Or.inr rfl) _ _ _ (Or.inl ?_)
    apply sameHidden (Option.some.inj (col eq 2))
    apply roundHidden "kdf1" (Or.inl rfl)
    rcases own with safe | safe
    · have h := (shareClass _).trans ((congrArg publicShare e).trans (shareClass _).symm)
      exact Or.inr (Or.inl (sharedHidden w (ownWeight valid _ eKey (h ▸ safe))))
    · have h := (shareClass _).trans ((congrArg publicShare s).trans (shareClass _).symm)
      exact Or.inr (Or.inr (sharedHidden w (ownWeight valid _ sKey (h ▸ safe))))


abbrev firstReceiveKey (σ : GS) :=
  keyRound "kdf2" (V σ "ck") (dh (share (V σ "re0")) (F σ "s")) (dh (share (V σ "rs4")) (F σ "s"))

theorem initiatorStaticIssued {ex i σ} (valid : Valid ex) (send : Fire ex i R[1] σ) :
    Issued ex false (cls (F σ "s")) :=
  Execution.Fired.premise_invariant valid (staticState ex) (fun f => staticStep valid f)
    send R[1].premises[0] (.head _) (by change "HandshakeState_Initiator_0" ∈ creationNames; decide +kernel)

theorem firstReceiveHiddenOfWeight {ex i σ} (valid : Valid ex) (recv : Fire ex i R[5] σ)
    (quiet : ¬ Seen ex "RevealLtk" (cls (share (F σ "s"))))
    (peer : weight ex (V σ "re0") = 1 ∨ weight ex (V σ "rs4") = 1) : hidden ex (firstReceiveKey σ) := by
  have reg := Execution.Fired.premise_invariant valid (staticState ex) (fun f => staticStep valid f) recv R[5].premises[0] (.head _)
    (by change "HandshakeState_Responder_0" ∈ creationNames; decide +kernel)
  have w := ownWeight (e := false) valid (F σ "s") reg quiet
  apply roundHidden _ (Or.inr rfl)
  rcases peer with remote | remote
  · exact Or.inr (Or.inl (sharedHidden remote w))
  · exact Or.inr (Or.inr (sharedHidden remote w))

theorem firstReceiveHidden {ex i σ} (valid : Valid ex) (recv : Fire ex i R[5] σ)
    (quiet : ¬ Seen ex "RevealLtk" (cls (share (F σ "s"))))
    (peer : peerSafe ex (cls (share (V σ "re0"))) (cls (share (V σ "rs4")))) : hidden ex (firstReceiveKey σ) := by
  apply firstReceiveHiddenOfWeight valid recv quiet
  exact peer.imp (protectedWeight valid _) (protectedWeight valid _)

end secrecy_2_IK.Security
