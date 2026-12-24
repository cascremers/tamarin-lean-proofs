import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyHostCommit

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev keyMessage (v : List C) := view (v.getD 2 (Q (lit "missing")))
abbrev returnsKey (x : M) (v : List C) := endTag (keyMessage v) = "returnDAAKey".toUTF8 ∧ lhs (lhs (keyMessage v)) = x
abbrev stateKey (x : M) (v : List C) := fourKey (view (v.getD 3 (Q (lit "missing")))) = x

theorem singleReturn {H : Run} (x : M) : LinearStages.Single (T := deep) H.ex "Out_S" (returnsKey x) := by
  apply LinearStages.fromUniqueOutput H.valid _ _ (by decide +kernel)
  have source (ep : Rule × Fact TheoryTerm) (mem : ep ∈ deep.producers "Out_S") {i σ}
      (made : Fire H.ex i ep.1 σ) (hit : returnsKey x (ep.2.inst E σ).args) :
      ⟨"Fr",false,[Q x]⟩ ∈ (H.ex.seq[i]'made.within).1.premises := by
    change ep ∈ [(R[7],R[7].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[11],R[11].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0]), (R[22],R[22].conclusions[0]), (R[25],R[25].conclusions[0]), (R[26],R[26].conclusions[0]), (R[29],R[29].conclusions[0]), (R[31],R[31].conclusions[0]), (R[35],R[35].conclusions[0]), (R[36],R[36].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd (show "createPrimary".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "returnEK".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "createDAAKey".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · have eq : F σ "f" = x := hit.2
      rw [made.same,← eq,classNorm]
      exact .tail _ (.tail _ (.head _))
    · exact absurd (show "TPM2_ActivateCredentials".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_ActivateCredentials".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_Commit".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "retTPM2_commit".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_Hash".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_Hash".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_Sign".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_Sign".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_ActivateCredentials_2".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_ActivateCredentials_2".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_Commit_rand".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_Commit_rand".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "TPM2_Certify".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
    · exact absurd (show "ret_TPM2_Certify".toUTF8 = "returnDAAKey".toUTF8 from hit.1) (by decide)
  intro ep he eq hq i j σ τ a b y z
  exact H.ex.fresh_consumers_unique H.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q x) a.within b.within (source ep he a y) (source eq hq b z)

theorem oneHostJoin {H : Run} {i j σ τ} (a : Fire H.ex i R[27] σ) (b : Fire H.ex j R[27] τ)
    (key : F σ "f" = F τ "f") : i = j := by
  let x := F σ "f"
  have oneSec : LinearStages.Single (T := deep) H.ex "Sec" (returnsKey x) := by
    apply LinearStages.transfer H.valid (singleReturn (H := H) x)
    intro ep he k ρ _ eq
    change ep ∈ [(R[0],R[0].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[0].premises[0],List.getElem_mem ..,rfl,rfl,eq⟩
  have oneIn_S : LinearStages.Single (T := deep) H.ex "In_S" (returnsKey x) := by
    apply LinearStages.transfer H.valid oneSec
    intro ep he k ρ _ eq
    change ep ∈ [(R[1],R[1].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[1].premises[0],List.getElem_mem ..,rfl,rfl,eq⟩
  have oneHost_State_02 : LinearStages.Single (T := deep) H.ex "Host_State_02" (stateKey x) := by
    apply LinearStages.transfer H.valid oneIn_S
    intro ep he k ρ _ eq
    change ep ∈ [(R[13],R[13].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[13].premises[0],List.getElem_mem ..,rfl,rfl,⟨rfl,eq⟩⟩
  have oneHost_State_03 : LinearStages.Single (T := deep) H.ex "Host_State_03" (stateKey x) := by
    apply LinearStages.transfer H.valid oneHost_State_02
    intro ep he k ρ _ eq
    change ep ∈ [(R[15],R[15].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[15].premises[1],List.getElem_mem ..,rfl,rfl,eq⟩
  have oneHost_State_04 : LinearStages.Single (T := deep) H.ex "Host_State_04" (stateKey x) := by
    apply LinearStages.transfer H.valid oneHost_State_03
    intro ep he k ρ _ eq
    change ep ∈ [(R[17],R[17].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[17].premises[2],List.getElem_mem ..,rfl,rfl,eq⟩
  have oneHost_State_05 : LinearStages.Single (T := deep) H.ex "Host_State_05" (stateKey x) := by
    apply LinearStages.transfer H.valid oneHost_State_04
    intro ep he k ρ _ eq
    change ep ∈ [(R[19],R[19].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[19].premises[1],List.getElem_mem ..,rfl,rfl,eq⟩
  have oneHost_State_06 : LinearStages.Single (T := deep) H.ex "Host_State_06" (stateKey x) := by
    apply LinearStages.transfer H.valid oneHost_State_05
    intro ep he k ρ _ eq
    change ep ∈ [(R[25],R[25].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[25].premises[1],List.getElem_mem ..,rfl,rfl,eq⟩
  exact LinearStages.unique oneHost_State_06 a b (p := R[27].premises[2]) (q := R[27].premises[2])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl rfl key.symm

theorem credentialScalar {σ τ : GS} (same : credential (issuedA σ) (issuedB σ) (issuedC σ) (issuedD σ) =
    credential (issuedA τ) (issuedB τ) (issuedC τ) (issuedD τ)) : X σ "f" = X τ "f" :=
  congrArg (fun m => lhs (rhs (rhs (rhs (rhs m))))) same

theorem sameJoin {H : Run} {i j σ τ} (a : Fire H.ex i R[27] σ) (b : Fire H.ex j R[27] τ)
    (same : item σ = item τ) (hidden : ∀ t, ¬ Act H.ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t) : i = j := by
  obtain ⟨_,_,_,_,x,c⟩ := originalCredentials ⟨{ H with deadline := i },hidden⟩ a (Nat.le_refl i)
  obtain ⟨_,_,_,_,y,d⟩ := originalCredentials ⟨{ H with deadline := j },hidden⟩ b (Nat.le_refl j)
  exact oneHostJoin (H := H) a b (x.symm.trans ((credentialScalar (c.trans (same.trans d.symm))).trans y))

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
