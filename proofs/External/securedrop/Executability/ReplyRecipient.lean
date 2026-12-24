import External.securedrop.Executability.FetchAccess
import External.securedrop.Executability.Agreement_Source

namespace SecureDrop.ReplyRecipient
open Tamarin.Semantics GroundExecution CipherFields
open SourceKeys (col)
set_option maxHeartbeats 1500000

abbrev Early (ex : PrivateKeys.Exe) (name : String) (key : C) (i : Nat) :=
  ∃ t, ex.trace.actionOccursAt (row name [key]) t ∧ t < ((i+1 : Nat) : Rat)

/-- The reply inherits its fetching key from the earlier authenticated source
submission when the two APKE keys were unrevealed at the journalist's send. -/
theorem registered {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (send : Execution.Fired T ex i R[36] σ)
    (source : ∃ t, ex.trace.actionOccursAt (row "Source" [cls (msg σ "s_apke_pk")]) t)
    (sourceKey : ¬ Early ex "Reveal_Source_APKE" (cls (msg σ "s_apke_pk")) i)
    (journalistKey : ¬ Early ex "Reveal_Journalist_EAPKE" (cls (msg σ "j_eapke_pk")) i) :
    ∃ ν j, Execution.Fired T ex j R[17] ν ∧
      cls (msg σ "s_fetching_pk") = cls (FetchDH.power (FetchDH.derive "fetch" (fr ν "passphrase"))) := by
  obtain ⟨ep,he,τ,u,lt,received,eq⟩ := send.origin valid R[36].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[35],R[35].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eph : cls (pk (fr τ "j_eapke_sk")) = cls (msg σ "j_eapke_pk") := Option.some.inj (col eq 1)
  have fetch : cls (FetchDH.power (msg τ "k")) = cls (msg σ "s_fetching_pk") := Option.some.inj (col eq 2)
  have apke : cls (msg τ "s_apke_pk") = cls (msg σ "s_apke_pk") := Option.some.inj (col eq 4)
  have receivedAt := (received.firingAt valid).action R[35].actions[2] (List.getElem_mem ..)
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have built (n : Nat) (hn : n < 6) := T.built_term SourceKeys.signature.natsyms received.sorted
    (R[35].actions[2].args[n]'hn) (List.all_eq_true.mp (by decide : R[35].actions[2].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  have agree := Agreement_Source.proof ex.trace ⟨⟨ex,valid,rfl⟩,adm⟩ θ env.sorted _ (built 0 (by decide)) _ (built 1 (by decide))
    _ (built 2 (by decide)) _ (built 3 (by decide)) _ (built 4 (by decide)) _ (built 5 (by decide)) _ receivedAt
  have earlier : ((u+1 : Nat) : Rat) < ((i+1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)
  rcases agree with ((⟨id,_,time,submission,_⟩ | unregistered) | ⟨t,reveal,before⟩) | ⟨t,reveal,before⟩
  · obtain ⟨ep,he,ρ,v,sent,_,args⟩ := Execution.fired_of_action valid
      (f := row "SourceSubmission" [cls id,cls (FetchDH.power (msg τ "k")),cls (msg τ "s_apke_pk"),cls (pk (fr τ "j_eapke_sk")),
        cls (FetchDH.power (fr τ "j_fetching_sk")),cls (pub τ "NR"),cls (msg τ "m")]) submission
    change ep ∈ [(R[29],R[29].actions[3])] at he
    obtain rfl := List.mem_singleton.mp he
    have matching : cls (FetchDH.power (msg ρ "s_fetching_sk")) = cls (FetchDH.power (msg τ "k")) := Option.some.inj (col args 1)
    obtain ⟨ep,he,ν,j,_,registered,keys⟩ := sent.origin valid R[29].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[17],R[17].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have issued : cls (FetchDH.derive "fetch" (fr ν "passphrase")) = cls (msg ρ "s_fetching_sk") := Option.some.inj (col keys 0)
    exact ⟨ν,j,registered,(FetchSecrets.powerCong issued).trans (matching.trans fetch) |>.symm⟩
  · apply False.elim ∘ unregistered
    change ∃ t, ex.trace.actionOccursAt (row "Source" [cls (msg τ "s_apke_pk")]) t
    rw [apke]
    exact source
  · apply False.elim ∘ journalistKey
    change ex.trace.actionOccursAt (row "Reveal_Journalist_EAPKE" [cls (pk (fr τ "j_eapke_sk"))]) t at reveal
    exact ⟨t,eph ▸ reveal,Std.lt_trans before earlier⟩
  · apply False.elim ∘ sourceKey
    change ex.trace.actionOccursAt (row "Reveal_Source_APKE" [cls (msg τ "s_apke_pk")]) t at reveal
    exact ⟨t,apke ▸ reveal,Std.lt_trans before earlier⟩

end SecureDrop.ReplyRecipient
