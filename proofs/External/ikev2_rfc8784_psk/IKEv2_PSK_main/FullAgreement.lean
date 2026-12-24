import External.ikev2_rfc8784_psk.IKEv2_PSK_main.ChildKeys

namespace IKEv2PSK_main.FullAgreement
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement SessionParameters

abbrev schedule (p mat : M) := pair (authKey p mat "d") (pair (selectKey mat "ai")
  (pair (selectKey mat "ar") (pair (selectKey mat "ei") (pair (selectKey mat "er")
    (pair (authKey p mat "pi") (authKey p mat "pr"))))))

abbrev retained (σ : GSubst FV PV) := pair (v σ "SK_d") (pair (v σ "SK_ai")
  (pair (v σ "SK_ar") (pair (v σ "SK_ei") (pair (v σ "SK_er")
    (pair (v σ "SK_pi") (v σ "SK_pr"))))))

private theorem congruent {p q mat mat' : M} (key : cls p = cls q) (material : cls mat = cls mat') :
    cls (schedule p mat) = cls (schedule q mat') := by
  simp only [cls,schedule,authKey,prf,selectKey,AuthPayload.hash,pair,Msg.cls_app,List.map_cons,List.map_nil] at *
  rw [key,material]

theorem peer {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[8] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[7] τ ∧ Agreement σ τ (v σ "generatedKey") (materialR τ) ∧
      Matching σ τ ∧ cls (retained σ) = cls (schedule (v τ "ppk") (materialR τ)) := by
  obtain ⟨τ,j,lt,made,ag,κ,_,_,mat,ppk,d⟩ := initiatorPeer valid fire
  obtain ⟨seed,localMat⟩ := SessionParameters.initiator valid fire
  have pm := matching ((parts (localMat.symm.trans ag.material)).2.trans (SessionParameters.responder valid made))
  obtain ⟨ep,he,δ,l,_,_,eq⟩ := fire.origin valid R[8].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have keys : cls (schedule (v δ "ppk") (materialI δ)) = cls (retained σ) := Option.some.inj (col eq 4)
  have link := keyParts ((parts keys).1.trans d.symm)
  exact ⟨τ,j,lt,made,ag,pm,keys.symm.trans (congruent (link.ppk.trans ppk) (link.material.trans mat))⟩

end IKEv2PSK_main.FullAgreement
