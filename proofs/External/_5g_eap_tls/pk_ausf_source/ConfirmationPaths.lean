import External._5g_eap_tls.pk_ausf_source.SessionKeyMatch

namespace «5G_EAP_TLS».ConfirmationPaths
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
open «5G_EAP_TLS».SessionKeyMatch (derived)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev stored (σ : GSubst FV PV) := v σ "Kseaf"

/-- Parties and the network key carried by one local state or authenticated
network message. The handset's local success step only produces a derived key. -/
structure Link (σ τ : GSubst FV PV) (k l : M) : Prop where
  au : cls (v σ "idAUSF") = cls (v τ "idAUSF")
  sub : cls (v σ "supi") = cls (v τ "supi")
  sn : cls (v σ "idSN") = cls (v τ "idSN")
  key : cls k = cls l

theorem Link.trans {σ τ ρ k l m} (a : Link σ τ k l) (b : Link τ ρ l m) : Link σ ρ k m :=
  ⟨a.au.trans b.au,a.sub.trans b.sub,a.sn.trans b.sn,a.key.trans b.key⟩

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem handset {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[30] τ ∧ Link τ σ0 (derived τ) (stored σ0) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 3),Option.some.inj (col a1 6),Option.some.inj (col a1 16),Option.some.inj (col a1 17)⟩

include valid in
theorem network {i0 σ0} (f0 : Execution.Fired T ex i0 R[31] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[29] τ ∧ Link τ σ0 (stored τ) (stored σ0) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[29],R[29].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 4),Option.some.inj (col a1 11),Option.some.inj (col a1 1),Option.some.inj (col a1 12)⟩

include valid in
theorem completedNetwork {i0 σ0} (f0 : Execution.Fired T ex i0 R[34] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[31] τ ∧ Link τ σ0 (stored τ) (stored σ0) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 4),Option.some.inj (col a1 11),Option.some.inj (col a1 1),Option.some.inj (col a1 12)⟩

include valid in
theorem server {i0 σ0} (f0 : Execution.Fired T ex i0 R[32] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[28] τ ∧ Link τ σ0 (derived τ) (stored σ0) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 1),Option.some.inj (col a1 9),(parts (parts (Option.some.inj (col a1 7))).2).2,Option.some.inj (col a1 14)⟩

include valid in
theorem grant {i σ} (recv : Execution.Fired T ex i R[29] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[28] τ ∧ Link τ σ (derived τ) (stored σ) := by
  obtain ⟨ep,he,τ,j,lt,send,args⟩ := sessionTransmission valid recv R[29].premises[1] (List.getElem_mem ..) rfl
    [srcTag] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      exact (packet (id := v σ "idUE") (sub := v σ "supi") (key := v σ "Kseaf") rfl).1)
  change ep ∈ [(R[28],R[28].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have payload := parts (parts (parts (parts (Option.some.inj (col args 3))).2).2).2
  exact ⟨j,τ,lt,send,Option.some.inj (col args 1),payload.1,Option.some.inj (col args 2),payload.2⟩

private abbrev digest (m : M) : M := .app "hash" [m]
private abbrev mac (k : M) := digest (digest (pair k (lit "SEAF")))
private abbrev wireTag : Tag := ⟨3,[.left],"seaf_key_confirm"⟩

include valid in
theorem serverAcknowledged {i σ} (finish : Execution.Fired T ex i R[32] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[31] τ ∧ cls (stored τ) = cls (stored σ) := by
  obtain ⟨ep,he,τ,j,lt,send,args⟩ := sessionTransmission valid finish R[32].premises[1] (List.getElem_mem ..) rfl
    [wireTag] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      change some (field [.left] (cls (pair (lit "seaf_key_confirm") (mac (v σ "Kseaf"))))) = some (cls (lit "seaf_key_confirm"))
      simp [field,fstPair])
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have tag : cls (pair (lit "seaf_key_confirm") (mac (stored τ))) = cls (pair (lit "seaf_key_confirm") (mac (stored σ))) :=
    Option.some.inj (col args 3)
  exact ⟨j,τ,lt,send,(parts (HandsetFinished.hashInj (HandsetFinished.hashInj (parts tag).2))).1⟩

end «5G_EAP_TLS».ConfirmationPaths
