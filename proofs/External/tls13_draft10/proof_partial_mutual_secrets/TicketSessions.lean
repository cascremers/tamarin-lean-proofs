import External.tls13_draft10.proof_partial_mutual_secrets.TicketTranscripts

namespace TLS_13_secrets.TicketSessions
open Tamarin.Semantics GroundExecution ServerCredentials CachedConfig TicketOrigin TicketTranscripts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem cached {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "F_St_C_1_init_KC") :
    Group (field (p.inst E σ) 6) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    rw [name] at he
    change ep ∈ [(R[30],R[30].conclusions[0]),(R[33],R[33].conclusions[0])] at he
    rw [← eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · rfl
    · exact ih j lt made R[33].premises[0] (List.getElem_mem ..) rfl

private theorem selected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ side}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = if side then "L_ClientPSK" else "ServerPSK") :
    Use ex side i (field (p.inst E σ) (party side)) (field (p.inst E σ) 3) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
  rw [name] at he
  rw [← eq]
  cases side
  · change ep ∈ [(R[24],R[24].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨τ,j,lt,made,rfl,rfl⟩
  · change ep ∈ [(R[23],R[23].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨τ,j,lt,made,rfl,rfl⟩

private theorem startClient {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "F_St_C_1_init_PSK") :
    Use ex true i (field (p.inst E σ) 4) (field (p.inst E σ) 6) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[25],R[25].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,l,before,used,owner,secret⟩ := selected valid made R[25].premises[3] (List.getElem_mem ..) (side := true) rfl
  rw [← eq]
  exact ⟨ρ,l,Nat.lt_trans before lt,used,owner,secret⟩

abbrev stages (client : Bool) := if client then ["St_C_2a_init","St_C_2_init"] else
  ["St_S_1a_init","F_St_S_1a_init_PSK","St_S_1_init","St_S_2_init"]
abbrev transcriptIndex (name : String) := if name = "F_St_S_1a_init_PSK" then 10 else 9
abbrev State (ex : Exe) (client : Bool) (bound : Nat) (f : GFact FV PV E) :=
  Session ex client bound (field f 4) (field f 7) (field f (transcriptIndex f.name))

theorem state {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ side}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name ∈ stages side) :
    State ex side i (p.inst E σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    have candidates : ep ∈ (stages side).flatMap T.producers := List.mem_flatMap.mpr ⟨p.name,name,he⟩
    rw [← eq]
    cases side
    · change ep ∈ [(R[8],R[8].conclusions[0]),(R[31],R[31].conclusions[0]),(R[34],R[34].conclusions[0]),(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),(R[9],R[9].conclusions[0]),(R[10],R[10].conclusions[0]),(R[35],R[35].conclusions[0]),(R[36],R[36].conclusions[0]),(R[13],R[13].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0])] at candidates
      simp only [List.mem_cons,List.not_mem_nil,or_false] at candidates
      rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨ρ,l,enrolled,owner,key⟩ := privateKey valid made R[8].premises[1] (List.getElem_mem ..) rfl
          (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
        exact Or.inl ⟨rfl,Record.base enrolled owner key _ _ _ _ _⟩
      · obtain ⟨ρ,l,enrolled,owner,key⟩ := privateKey valid made R[31].premises[2] (List.getElem_mem ..) rfl
          (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
        exact Or.inl ⟨rfl,Record.base enrolled owner key _ _ _ _ _⟩
      · obtain ⟨ρ,l,enrolled,owner,key⟩ := privateKey valid made R[34].premises[3] (List.getElem_mem ..) rfl
          (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
        exact Or.inl ⟨rfl,Record.base enrolled owner key _ _ _ _ _⟩
      · obtain ⟨ρ,k,h,use,owner,key⟩ := selected valid made R[26].premises[2] (List.getElem_mem ..) (side := false) rfl
        exact Or.inr ⟨ρ,k,Nat.lt_trans h lt,use,owner,key⟩
      · obtain ⟨ρ,k,h,use,owner,key⟩ := selected valid made R[27].premises[2] (List.getElem_mem ..) (side := false) rfl
        exact Or.inr ⟨ρ,k,Nat.lt_trans h lt,use,owner,key⟩
      · have old := ih j lt made R[9].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[10].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[35].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[36].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[13].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[38].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (TicketTranscripts.wrap _ _ old)
      · have old := ih j lt made R[39].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
    · change ep ∈ [(R[11],R[11].conclusions[0]),(R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[32],R[32].conclusions[0]),(R[12],R[12].conclusions[0]),(R[37],R[37].conclusions[0])] at candidates
      simp only [List.mem_cons,List.not_mem_nil,or_false] at candidates
      rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨ρ,l,enrolled,owner,key⟩ := publicRegistration valid made R[11].premises[1] (List.getElem_mem ..) rfl
          (owner := cls (pub τ "S")) (sk := fresh τ "ltkS") rfl rfl
        exact Or.inl ⟨rfl,Record.base enrolled owner key _ _ _ _ _⟩
      · obtain ⟨ρ,k,h,use,owner,key⟩ := startClient valid made R[28].premises[0] (List.getElem_mem ..) rfl
        exact Or.inr ⟨ρ,k,Nat.lt_trans h lt,use,owner,key⟩
      · obtain ⟨ρ,k,h,use,owner,key⟩ := startClient valid made R[29].premises[0] (List.getElem_mem ..) rfl
        exact Or.inr ⟨ρ,k,Nat.lt_trans h lt,use,owner,key⟩
      · obtain ⟨ρ,l,enrolled,owner,key⟩ := publicRegistration valid made R[32].premises[1] (List.getElem_mem ..) rfl
          (owner := cls (pub τ "S")) (sk := fresh τ "ltkS") rfl rfl
        exact Or.inl ⟨cached valid made R[32].premises[0] (List.getElem_mem ..) rfl,Record.base enrolled owner key _ _ _ _ _⟩
      · have old := ih j lt made R[12].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (old)
      · have old := ih j lt made R[37].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact later lt (TicketTranscripts.wrap _ _ old)

end TLS_13_secrets.TicketSessions
