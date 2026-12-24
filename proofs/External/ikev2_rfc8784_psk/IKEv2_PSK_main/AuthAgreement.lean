import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthOrigin

namespace IKEv2PSK_main.AuthAgreement
open Tamarin.Semantics PresharedKeys AuthPayload AuthRegistration AuthOrigin

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem binary (f : String) (hf : f ∈ symbols) {a b c d : M}
    (eq : cls (.app f [a,b]) = cls (.app f [c,d])) : cls a = cls c ∧ cls b = cls d := by
  have data := ConstructorOccurrence.application_fields f [a,b] [c,d] (constructorOK f hf _) eq
  exact ⟨(List.cons.inj data).1,(List.cons.inj (List.cons.inj data).2).1⟩

private theorem hashParts {a b : M} (h : cls (hash a) = cls (hash b)) : cls a = cls b :=
  (List.cons.inj (ConstructorOccurrence.application_fields "h" [a] [b] (ok _) h)).1

structure BodyMatch (a b c d x y z w : M) : Prop where
  key : cls a = cls x
  msg : cls b = cls y
  nonce : cls c = cls z
  mac : cls d = cls w

private theorem bodyParts {a b c d x y z w : M} (h : cls (body a b c d) = cls (body x y z w)) :
    BodyMatch a b c d x y z w := by
  have outer := parts h
  have signed := parts outer.2
  have nonce := parts signed.2
  exact ⟨(parts (hashParts outer.1)).1,signed.1,nonce.1,nonce.2⟩

structure KeyMatch (p generated : M) (l : String) (q generated' : M) (l' : String) : Prop where
  ppk : cls p = cls q
  material : cls generated = cls generated'
  direction : l = l'

theorem keyParts {p q generated generated' : M} {l l' : String}
    (h : cls (authKey p generated l) = cls (authKey q generated' l')) :
    KeyMatch p generated l q generated' l' := by
  have outer := binary "prf" (by decide) h
  have key := binary "select" (by decide) (hashParts (parts outer.2).1)
  exact ⟨outer.1,key.1,literals key.2⟩

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) :
    a.args[i]? = b.args[i]? := congrArg (fun f : GFact FV PV E => f.args[i]?) eq

/-- The locally retained responder-authentication key uses the responder
selector in the original initiator computation. -/
theorem continued {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[8] σ) :
    ∃ κ j, j < i ∧ Execution.Fired T ex j R[6] κ ∧
      cls (authKey (v κ "ppk") (materialI κ) "pr") = cls (v σ "SK_pr") ∧
      cls (materialI κ) = cls (v σ "generatedKey") ∧
      cls (authKey (v κ "ppk") (materialI κ) "d") = cls (v σ "SK_d") := by
  obtain ⟨ep,he,κ,j,lt,made,eq⟩ := fire.origin valid R[8].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have keys := Option.some.inj (col eq 4)
  have last := (parts (parts (parts (parts (parts (parts keys).2).2).2).2).2).2
  exact ⟨κ,j,lt,made,last,Option.some.inj (col eq 3),(parts keys).1⟩

structure Agreement (σ τ : GSubst FV PV) (generated peerGenerated : M) : Prop where
  init : cls (pub σ "I") = cls (pub τ "I")
  resp : cls (pub σ "R") = cls (pub τ "R")
  material : cls generated = cls peerGenerated

theorem responderPeer {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[7] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[6] τ ∧ Agreement σ τ (materialR σ) (materialI τ) ∧
      cls (v τ "ppk") = cls (v σ "ppk") := by
  rcases atResponder valid fire with ⟨τ,j,lt,peer,same⟩ | ⟨τ,_,_,_,wrong⟩
  · have link := bodyParts same
    have keys := keyParts (binary "hmac" (by decide) link.mac).2
    obtain ⟨ρ,k,enr,reg⟩ := responder valid fire
    obtain ⟨κ,l,enr',reg'⟩ := initiator valid peer R[6].premises[3] (List.getElem_mem ..) rfl rfl rfl rfl
    have ids := actors valid enr enr' reg reg' link.key.symm
    exact ⟨τ,j,lt,peer,⟨ids.1,ids.2,keys.material.symm⟩,keys.ppk⟩
  · have impossible := (keyParts (binary "hmac" (by decide) (bodyParts wrong).mac).2).direction
    exact (by decide : "pr" ≠ "pi") impossible |>.elim

theorem initiatorPeer {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[8] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[7] τ ∧ Agreement σ τ (v σ "generatedKey") (materialR τ) ∧
      ∃ κ l, Execution.Fired T ex l R[6] κ ∧ cls (materialI κ) = cls (materialR τ) ∧ cls (v κ "ppk") = cls (v τ "ppk") ∧
        cls (authKey (v κ "ppk") (materialI κ) "d") = cls (v σ "SK_d") := by
  obtain ⟨κ,l,_,prev,localKey,localMat,localD⟩ := continued valid fire
  rcases atInitiator valid fire with ⟨τ,_,_,_,wrong⟩ | ⟨τ,j,lt,peer,same⟩
  · have keys := (binary "hmac" (by decide) (bodyParts wrong).mac).2
    have impossible := (keyParts (keys.trans localKey.symm)).direction
    exact (by decide : "pi" ≠ "pr") impossible |>.elim
  · have link := bodyParts same
    have keys := keyParts ((binary "hmac" (by decide) link.mac).2.trans localKey.symm)
    obtain ⟨ρ,k,enr,reg⟩ := initiator valid fire R[8].premises[3] (List.getElem_mem ..) rfl rfl rfl rfl
    obtain ⟨δ,w,enr',reg'⟩ := responder valid peer
    have ids := actors valid enr enr' reg reg' link.key.symm
    exact ⟨τ,j,lt,peer,⟨ids.1,ids.2,localMat.symm.trans keys.material.symm⟩,
      κ,l,prev,keys.material.symm,keys.ppk.symm,localD⟩

end IKEv2PSK_main.AuthAgreement
