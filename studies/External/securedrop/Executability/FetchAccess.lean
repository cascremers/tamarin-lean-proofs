import External.securedrop.Executability.FetchSecrets

namespace SecureDrop.FetchAccess
open Tamarin.Semantics GroundExecution CipherFields
open MessageProtection (Kind)
set_option maxHeartbeats 1500000

abbrev Released (ex : PrivateKeys.Exe) (h : Kind) (id key : C) := ∃ x y,
  (ex.trace.actionOccursAt (row "Fetched" [id]) x ∧ ex.trace.actionOccursAt (row (FetchSecrets.Kind.revealEvent h) [key]) y) ∧ y < x

theorem privateFetch {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Kind) {j τ} (send : Execution.Fired T ex j h.rule τ) {v ν} (reg : Execution.Fired T ex v (FetchSecrets.Kind.registration h) ν)
    (peer : cls (FetchOrigin.peer h τ) = cls (FetchDH.power (FetchSecrets.Kind.secret h (ν (FetchSecrets.Kind.field h)))))
    (active : Mailbox.Uncompromised ex (cls (pub τ "NR"))) (noRelease : ¬ Released ex h (cls (fr τ "id")) (cls (FetchOrigin.peer h τ))) :
    Mailbox.PrivateFetch ex (cls (pub τ "NR")) (cls (fr τ "id")) := by
  intro i σ fetch room id known
  obtain ⟨ρ,u,_,start,news,mail,nonce⟩ := FetchOrigin.challenge valid fetch
  have roomEq := news.trans room
  have activeHere : Mailbox.Uncompromised ex (cls (pub ρ "NR")) := roomEq.symm ▸ active
  obtain ⟨w,κ,before,openKey,key⟩ := ChallengeProtection.decryption valid fetch start nonce activeHere known
  obtain ⟨n,value⟩ := (show ∃ n, fr ρ "r" = .fresh n from start.sorted ⟨"r",.fresh⟩)
  have sort : (FetchSecrets.Kind.field h).sort = .fresh := rfl
  obtain ⟨f,sec⟩ := sort ▸ reg.sorted (FetchSecrets.Kind.field h)
  let d : FetchSecrets.Data ex h := ⟨u,ρ,start,n,value,j,τ,send,v,ν,reg,f,sec,sec ▸ peer,FetchOrigin.shares valid start h send (mail.trans id)⟩
  have quiet : FetchSecrets.Quiet d i := by
    intro t prior leak
    apply noRelease
    refine ⟨((i+1 : Nat) : Rat),t,⟨?_,leak⟩,prior⟩
    rw [← id]
    exact (fetch.firingAt valid).action R[38].actions[0] (List.getElem_mem ..)
  have prePQ := (fetch.firingAt valid).action R[38].actions[1] (List.getElem_mem ..)
  have pre := FetchSecrets.safeBefore d adm valid prePQ quiet openKey (Nat.le_of_lt before) rules[61].premises[1] (List.getElem_mem ..)
  have off : d.clear (cls (msg κ "x2")) := pre _ (by cases h <;> exact List.mem_singleton_self _)
  rw [key] at off
  exact d.protectedKey valid off

end SecureDrop.FetchAccess
