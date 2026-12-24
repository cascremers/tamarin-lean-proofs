import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandlePolicy

namespace SAML_signed_norelaystate_weakid.Handles
open Tamarin.Semantics GroundExecution Envelope TLS Identity
open AssertionChannel (rules)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

abbrev contents (term : TheoryTerm) (σ : GSubst FV PV) : Q := match term with
  | .app _ [_,body] | .app _ [_,_,body] => cls (body.inst σ)
  | _ => cls (lit "")

private theorem checkedSite {r : Rule} {policy : GuardedEnvelope.Policy} {term : TheoryTerm}
    (mem : term ∈ GuardedEnvelope.chosen true r policy) : policy term = true :=
  (List.mem_filter.mp mem).2

theorem permissible (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ} (src : FiringAt T tr i R[22] ρ)
    {u τ} (sender : FiringAt T tr u R[26] τ) (clientHonest : ¬ Comp (tr := tr) (cls (τ ⟨"C",.pub⟩)))
    (sp : cls (τ ⟨"SP",.pub⟩) = service ρ) (spHonest : ¬ Comp (tr := tr) (service ρ))
    (tls : cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩) = session ρ) (idpHonest : ¬ Comp (tr := tr) (issuer ρ))
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) :
    GuardedEnvelope.check true cols extra r (GuardedEnvelope.chosen true r (GuardedEnvelope.actual true (guard ρ) σ)) = true := by
  apply GuardedEnvelope.checked_of_exceptions true member
  intro failed
  let policy := GuardedEnvelope.actual true (guard ρ) σ
  change (r,GuardedEnvelope.chosen true r policy) ∈
    [(R[14],[R[14].premises[1].args[0]]),
     (R[15],[R[15].premises[0].args[0]]),
     (R[19],[R[19].premises[5].args[0]]),
     (R[21],[R[21].premises[5].args[0]]),
     (R[21],[R[21].premises[5].args[0],(GuardedEnvelope.contexts true R[21])[1]]),
     (R[25],[R[25].premises[2].args[0]]),
     (R[26],[R[26].premises[3].args[0]]),
     (R[27],[R[27].premises[1].args[0]])] at failed
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at failed
  rcases failed with ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩
  · have hit := checkedSite (term := R[14].premises[1].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"tls_session_id",.fresh⟩)) (contents R[14].premises[1].args[0] σ) = true at hit
    have same := responsePeer (isSession fire _) hit
    obtain ⟨a,b,corrupt,started⟩ := AssertionChannel.corruptClient fire
    have genuine := client sender R[26].premises[4] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"C",.pub⟩)) _ (cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩)) at genuine
    rw [same] at started
    rw [tls] at genuine
    exact clientHonest ((endpoints valid started genuine).1 ▸ corrupt)
  · have hit := checkedSite (term := R[15].premises[0].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"Agent",.pub⟩)) (contents R[15].premises[0].args[0] σ) = true at hit
    have corrupt := compromised fire R[15].premises[1] (List.getElem_mem ..) rfl rfl
    rcases requestPeer (isPublic fire _) hit with same | same
    · exact spHonest (same ▸ corrupt)
    · exact idpHonest (same ▸ corrupt)
  · have hit := checkedSite (term := R[19].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"SP",.pub⟩)) (contents R[19].premises[5].args[0] σ) = true at hit
    have parts := (artifact (ρ := ρ) (idp := σ ⟨"IdP",.pub⟩) (body := contents R[19].premises[5].args[0] σ) rfl).mp hit
    simp only [isPublic fire "SP",Bool.false_eq_true,ite_false,ite_true] at parts
    have selected : policy R[19].conclusions[1].args[0] = true := by
      change guard ρ (cls (σ ⟨"IdP",.pub⟩)) (contents R[19].conclusions[1].args[0] σ) = true
      exact (resolution (rid := σ ⟨"id_artifactresolve",.fresh⟩) rfl (isPublic fire _)).mpr ⟨parts.1,resolveDistinct src fire⟩
    have mem : R[19].conclusions[1].args[0] ∈ GuardedEnvelope.chosen true R[19] policy := List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    rw [mask] at mem
    exact (by decide +kernel : R[19].conclusions[1].args[0] ∉ [R[19].premises[5].args[0]]) mem
  · have hit := checkedSite (term := R[21].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"IdP",.pub⟩)) (contents R[21].premises[5].args[0] σ) = true at hit
    have shape : classify (normal (contents R[21].premises[5].args[0] σ)) = .other := by
      obtain ⟨n,value⟩ := fire.sorted ⟨"IdP",.pub⟩
      change σ ⟨"IdP",.pub⟩ = .pub n at value
      change classify (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = .other
      rw [value]
      rfl
    rw [other shape] at hit
    contradiction
  · have hit := checkedSite (term := R[21].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"IdP",.pub⟩)) (contents R[21].premises[5].args[0] σ) = true at hit
    have shape : classify (normal (contents R[21].premises[5].args[0] σ)) = .other := by
      obtain ⟨n,value⟩ := fire.sorted ⟨"IdP",.pub⟩
      change σ ⟨"IdP",.pub⟩ = .pub n at value
      change classify (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = .other
      rw [value]
      rfl
    rw [other shape] at hit
    contradiction
  · have hit := checkedSite (term := R[25].premises[2].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)) (contents R[25].premises[2].args[0] σ) = true at hit
    have shape : classify (normal (contents R[25].premises[2].args[0] σ)) = .other := by
      obtain ⟨n,value⟩ := fire.sorted ⟨"IdP",.pub⟩
      change σ ⟨"IdP",.pub⟩ = .pub n at value
      change classify (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = .other
      rw [value]
      rfl
    rw [other shape] at hit
    contradiction
  · have hit := checkedSite (term := R[26].premises[3].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)) (contents R[26].premises[3].args[0] σ) = true at hit
    rw [other (body := contents R[26].premises[3].args[0] σ) rfl] at hit
    contradiction
  · have hit := checkedSite (term := R[27].premises[1].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard ρ (cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)) (contents R[27].premises[1].args[0] σ) = true at hit
    have parts := (artifact (ρ := ρ) (idp := σ ⟨"Agent",.pub⟩) (body := contents R[27].premises[1].args[0] σ) rfl).mp hit
    simp only [isSession fire "tls_session_id_C_IdP",Bool.false_eq_true,ite_false,ite_true] at parts
    have parties := Credentials.redirectParticipantsOnSession valid fire sender (parts.2.trans tls.symm)
    have selected : policy R[27].conclusions[1].args[0] = true := by
      change guard ρ (cls (σ ⟨"SP",.pub⟩)) (contents R[27].conclusions[1].args[0] σ) = true
      apply (artifact (idp := σ ⟨"Agent",.pub⟩) rfl).mpr
      simpa only [isPublic fire "SP",Bool.false_eq_true,ite_false] using And.intro parts.1 (parties.2.1.trans sp)
    have mem : R[27].conclusions[1].args[0] ∈ GuardedEnvelope.chosen true R[27] policy := List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    rw [mask] at mem
    exact (by decide +kernel : R[27].conclusions[1].args[0] ∉ [R[27].premises[1].args[0]]) mem

end SAML_signed_norelaystate_weakid.Handles
