import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthAgreement

namespace IKEv2PSK_main.SessionParameters
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement

abbrev params (σ : GSubst FV PV) :=
  pair (v σ "n_init") (pair (v σ "n_resp") (pair (v σ "SPI_init") (v σ "SPI_resp")))

theorem responder {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[7] σ) : cls (v σ "S") = cls (params σ) := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid R[7].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := (parts (Option.some.inj (col eq 6))).2
  exact data.symm.trans (pairClassCong (Option.some.inj (col eq 4))
    (pairClassCong (Option.some.inj (col eq 5))
      (pairClassCong (Option.some.inj (col eq 2)) (Option.some.inj (col eq 3)))))

theorem initiator {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[8] σ) :
    ∃ seed, cls (v σ "generatedKey") = cls (pair seed (params σ)) := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid R[8].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,κ,k,_,_,eq'⟩ := fire.origin valid R[8].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have localMat : cls (materialI τ) = cls (v σ "generatedKey") := Option.some.inj (col eq 3)
  have otherMat : cls (materialI κ) = cls (v σ "generatedKey") := Option.some.inj (col eq' 6)
  have spis := (parts (parts (parts (localMat.trans otherMat.symm)).2).2).2
  refine ⟨_,localMat.symm.trans (pairClassCong rfl (pairClassCong (Option.some.inj (col eq 8))
    (pairClassCong (Option.some.inj (col eq 9)) ?_)))⟩
  exact spis.trans (pairClassCong (Option.some.inj (col eq' 4)) (Option.some.inj (col eq' 5)))

structure Matching (σ τ : GSubst FV PV) : Prop where
  nonceI : cls (v σ "n_init") = cls (v τ "n_init")
  nonceR : cls (v σ "n_resp") = cls (v τ "n_resp")
  spiI : cls (v σ "SPI_init") = cls (v τ "SPI_init")
  spiR : cls (v σ "SPI_resp") = cls (v τ "SPI_resp")

theorem matching {σ τ} (h : cls (params σ) = cls (params τ)) : Matching σ τ :=
  ⟨(parts h).1,(parts (parts h).2).1,(parts (parts (parts h).2).2).1,(parts (parts (parts h).2).2).2⟩

end IKEv2PSK_main.SessionParameters
