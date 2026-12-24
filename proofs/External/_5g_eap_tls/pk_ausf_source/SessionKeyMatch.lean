import External._5g_eap_tls.pk_ausf_source.HandsetPeers

namespace «5G_EAP_TLS».SessionKeyMatch
open Tamarin.Semantics ConstructorOccurrence «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev session (σ : GSubst FV PV) := prf (v σ "Rue1") (v σ "Rprekey") (v σ "Rausf")
abbrev handsetSession (σ : GSubst FV PV) := prf (v σ "Rue1") (fresh σ "Rprekey") (v σ "Rausf")
abbrev derived (σ : GSubst FV PV) := kdf (v σ "Ksession") (v σ "idSN")
abbrev field (σ : GSubst FV PV) (x : String) := cls (v σ x)
abbrev Silent (ex : Exe) (x : M) := ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") x)]) t

theorem silentOf {ex : Exe} {x y : M} (h : cls x = cls y) (silent : Silent ex y) : Silent ex x := by
  intro t seen
  have eq : cls (pair (lit "UE") x) = cls (pair (lit "UE") y) := pairClassCong rfl h
  exact silent t (eq ▸ seen)

theorem keys {a b c d : M} (h : cls (kdf a b) = cls (kdf c d)) : cls a = cls c ∧ cls b = cls d :=
  parts (Option.some.inj (col (application_fields "KDF" [pair a b] [pair c d] (FinishedMessages.sound _ (by decide) _) h) 0))

theorem nonces {a b c x y z : M} (h : cls (prf a b c) = cls (prf x y z)) : cls b = cls y ∧ cls c = cls z := by
  have eq := application_fields "PRF" [a,b,c] [x,y,z] (FinishedMessages.sound _ (by decide) _) h
  exact ⟨Option.some.inj (col eq 1),Option.some.inj (col eq 2)⟩

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem clientState {i0 σ0} (f0 : Execution.Fired T ex i0 R[30] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[26] τ ∧ field τ "Ksession" = field σ0 "Ksession" ∧
      field τ "idAUSF" = field σ0 "idAUSF" ∧ field τ "supi" = field σ0 "supi" := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 14),Option.some.inj (col a1 3),Option.some.inj (col a1 6)⟩

include valid in
theorem issued {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[22] τ ∧ cls (handsetSession τ) = field σ0 "Ksession" ∧
      field τ "idAUSF" = field σ0 "idAUSF" ∧ field τ "supi" = field σ0 "supi" := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 14),Option.some.inj (col a1 3),Option.some.inj (col a1 6)⟩

include valid in
theorem serverState {i0 σ0} (f0 : Execution.Fired T ex i0 R[28] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[24] τ ∧ cls (session τ) = field σ0 "Ksession" ∧
      field τ "idAUSF" = field σ0 "idAUSF" ∧ field τ "supi" = field σ0 "supi" ∧ field τ "idSN" = field σ0 "idSN" := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,Option.some.inj (col a1 13),Option.some.inj (col a1 1),Option.some.inj (col a1 9),
    (parts (parts (Option.some.inj (col a1 7))).2).2⟩

include valid in
theorem sameServer {i j σ τ} (one : Execution.Fired T ex i R[24] σ) (two : Execution.Fired T ex j R[24] τ)
    (same : cls (session σ) = cls (session τ)) : field σ "idAUSF" = field τ "idAUSF" ∧ field σ "supi" = field τ "supi" := by
  obtain ⟨ep,he,π,_,_,h,eq⟩ := one.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a := congrArg (fun f : GFact FV PV E => f.args) eq
  obtain ⟨ep,he,ρ,_,_,g,eq⟩ := two.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have b := congrArg (fun f : GFact FV PV E => f.args) eq
  have nonce : cls (fresh π "Rausf") = cls (fresh ρ "Rausf") :=
    (Option.some.inj (col a 6)).trans ((nonces same).2.trans (Option.some.inj (col b 6)).symm)
  have both := h.sameAllocation g valid (by decide +kernel) nonce
    (List.getElem_mem (n := 1) (by change 1 < 3; decide)) (List.getElem_mem (n := 1) (by change 1 < 3; decide))
  constructor
  · have eq := congrArg (fun f : GroundRuleInstance FV PV E => f.conclusions[0]?.bind fun (p : GFact FV PV E) => p.args[1]?) both
    exact (Option.some.inj (col a 1)).symm.trans ((Option.some.inj eq).trans (Option.some.inj (col b 1)))
  · have eq := congrArg (fun f : GroundRuleInstance FV PV E => f.conclusions[0]?.bind fun (p : GFact FV PV E) => p.args[9]?) both
    exact (Option.some.inj (col a 9)).symm.trans ((Option.some.inj eq).trans (Option.some.inj (col b 9)))

include valid in
theorem sameClient {i j σ τ} (one : Execution.Fired T ex i R[22] σ) (two : Execution.Fired T ex j R[22] τ)
    (same : cls (fresh σ "Rprekey") = cls (fresh τ "Rprekey")) :
    field σ "idAUSF" = field τ "idAUSF" ∧ field σ "supi" = field τ "supi" := by
  have both := one.sameAllocation two valid (by decide +kernel) same
    (List.getElem_mem (n := 1) (by change 1 < 3; decide)) (List.getElem_mem (n := 1) (by change 1 < 3; decide))
  constructor
  · have eq := congrArg (fun f : GroundRuleInstance FV PV E => f.conclusions[0]?.bind fun (p : GFact FV PV E) => p.args[3]?) both
    change some (field σ "idAUSF") = some (field τ "idAUSF") at eq
    exact Option.some.inj eq
  · have eq := congrArg (fun f : GroundRuleInstance FV PV E => f.conclusions[0]?.bind fun (p : GFact FV PV E) => p.args[6]?) both
    change some (field σ "supi") = some (field τ "supi") at eq
    exact Option.some.inj eq

abbrev Parties (σ τ : GSubst FV PV) := field σ "idAUSF" = field τ "idAUSF" ∧ field σ "supi" = field τ "supi"

include valid in
/-- Equal network keys fix both handshake endpoints if the handset's intended
peer is uncompromised. The server nonce identifies its original state. -/
theorem fromClient (adm : T.IsAdmissibleTrace ex.trace) {i j σ τ} (client : Execution.Fired T ex i R[30] σ)
    (server : Execution.Fired T ex j R[28] τ) (key : cls (derived σ) = cls (derived τ))
    (quiet : Silent ex (v σ "idAUSF")) : Parties σ τ := by
  obtain ⟨_,π,_,recv,k1,a1,s1⟩ := clientState valid client
  obtain ⟨_,ρ,_,sent,k2,a2,s2,_⟩ := serverState valid server
  rcases HandsetFinished.source valid adm recv with ⟨_,γ,_,matched,a3,s3,k3⟩ | ⟨_,_,leak⟩
  · obtain ⟨au,sub⟩ := sameServer valid matched sent (k3.trans (k1.trans ((keys key).1.trans k2.symm)))
    exact ⟨a1.symm.trans (a3.symm.trans (au.trans a2)),s1.symm.trans (s3.symm.trans (sub.trans s2))⟩
  · exact (silentOf a1 quiet _ leak).elim

include valid in
/-- In the reverse direction, the subscriber's signature and the fresh handset
prekey identify the endpoint matching the server's copy of the network key. -/
theorem fromServer (adm : T.IsAdmissibleTrace ex.trace) {i j σ τ} (client : Execution.Fired T ex i R[30] σ)
    (server : Execution.Fired T ex j R[28] τ) (key : cls (derived σ) = cls (derived τ))
    (quiet : Silent ex (v τ "supi")) : Parties σ τ := by
  obtain ⟨_,π,_,recv,k1,a1,s1⟩ := clientState valid client
  obtain ⟨_,γ,_,actual,k0,a0,s0⟩ := issued valid recv
  obtain ⟨_,ρ,_,sent,k2,a2,s2,_⟩ := serverState valid server
  rcases AuthenticatedHandset.source valid adm sent with ⟨_,δ,_,sign,h,sub⟩ | ⟨_,_,leak⟩
  · have pre := (nonces (k0.trans (k1.trans ((keys key).1.trans k2.symm)))).1
    obtain ⟨au,supi⟩ := sameClient valid actual sign (pre.trans h.prekey.symm)
    exact ⟨a1.symm.trans (a0.symm.trans (au.trans (h.server.trans a2))),
      s1.symm.trans (s0.symm.trans (supi.trans (sub.trans s2)))⟩
  · exact (silentOf s2 quiet _ leak).elim

end «5G_EAP_TLS».SessionKeyMatch
