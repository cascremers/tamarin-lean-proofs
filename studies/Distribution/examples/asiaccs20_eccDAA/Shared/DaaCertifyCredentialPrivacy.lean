import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCommitUniqueness
import TamarinDyLean.ProtocolProofs.AllocationSlots

namespace TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
open Tamarin.Semantics Unforgeable JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Atoms allocated by the issuer and by the platform that receives this credential. -/
structure Secrets where
  random : FV
  activation : FV
  wrapper : FV
  endorsement : FV

abbrev curly (x : M) : M := .app "curlyK" [x]
abbrev privateEK (x : M) : M := .app "KDF_EK" [x]
abbrev derived (x y z : M) : M := .app "KDF_a" [x,y,z]
def Separate (s : Secrets) (x : M) := x ≠ .fresh s.random ∧ x ≠ .fresh s.activation ∧
  x ≠ .fresh s.wrapper ∧ x ≠ .fresh s.endorsement
def Wrapped (s : Secrets) (k : M) := k = curly (.fresh s.wrapper) ∨
  ∃ domain context, k = derived (.fresh s.activation) domain context

/-- The encrypted credential, its wrapping key and its activation seed each have a
different decryption boundary. Randomized points may occur in public signatures. -/
def Safe (s : Secrets) : M → Prop
  | .fresh n => Separate s (.fresh n)
  | .app "pair" [x,y] => Safe s x ∧ Safe s y
  | .app "senc" [x,k] => Wrapped s k ∨ Safe s x
  | .app "aenc" [x,k] => k = ek (.fresh s.endorsement) ∨ Safe s x
  | .app "KDF_a" [x,_,_] => x ≠ .fresh s.activation
  | .app "curlyK" [x] => x ≠ .fresh s.wrapper
  | .app "KDF_EK" [x] => x ≠ .fresh s.endorsement
  | .app "multp" [x,y] => y = lit "P1" → x ≠ .fresh s.random
  | _ => True

theorem separate {s : Secrets} {x : M} (h : Safe s x) : Separate s x := by
  cases x with
  | fresh n => exact h
  | var v => exact v.elim
  | pub _ | app _ _ => simp [Separate]

theorem notWrapped {s k} (h : Safe s k) : ¬ Wrapped s k := by
  rintro (rfl|⟨d,c,rfl⟩) <;> exact h rfl

theorem firstPart {s : Secrets} {x : M} (h : Safe s x) : Safe s (reduce "fst" [x]) := by
  change Safe s (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := congrArg lhs yes.choose_spec
    rw [e] at h
    exact h.1
  · trivial

theorem lastPart {s : Secrets} {x : M} (h : Safe s x) : Safe s (reduce "snd" [x]) := by
  change Safe s (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := congrArg lhs yes.choose_spec
    rw [e] at h
    exact h.2
  · trivial

theorem asymmetric {s : Secrets} {x y : M} (h : Safe s x) (key : Safe s y) : Safe s (reduce "adec" [x,y]) := by
  change Safe s (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] := congrArg lhs yes.choose_spec
    have k : y = yes.choose 1 := congrArg rhs yes.choose_spec
    rw [e] at h
    rcases h with sealed | cleartext
    · have eq : y = privateEK (.fresh s.endorsement) := k.trans (congrArg lhs sealed)
      rw [eq] at key
      exact (key rfl).elim
    · exact cleartext
  · trivial

theorem symmetric {s : Secrets} {x y : M} (h : Safe s x) (key : Safe s y) : Safe s (reduce "sdec" [x,y]) := by
  change Safe s (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] := congrArg lhs yes.choose_spec
    have k : y = yes.choose 1 := congrArg rhs yes.choose_spec
    rw [e] at h
    exact h.resolve_left (k ▸ notWrapped key)
  · trivial

structure Session extends Run where
  s : Secrets
  joinAt : Nat
  client : GS
  joined : Fire ex joinAt R[27] client
  honest : ¬ Excused ex (tick joinAt)
  issuedAt : Nat
  issuer : GS
  issued : Fire ex issuedAt R[24] issuer
  credentialEq : credential (issuedA issuer) (issuedB issuer) (issuedC issuer) (issuedD issuer) = item client
  peer : ek (X issuer "TPM_EK_Seed") = ek (F client "TPM_EK_Seed")
  deviceAt : Nat
  device : GS
  registered : Fire ex deviceAt R[4] device
  sameDevice : ek (F device "TPM_EK_Seed") = ek (F client "TPM_EK_Seed")
  rAtom : F issuer "r" = .fresh s.random
  sAtom : F issuer "s_2" = .fresh s.activation
  kAtom : F issuer "K_2" = .fresh s.wrapper
  ekAtom : F device "TPM_EK_Seed" = .fresh s.endorsement

theorem Session.seed (H : Session) : X H.issuer "TPM_EK_Seed" = Term.fresh H.s.endorsement :=
  (congrArg (fun m => lhs (lhs m)) (H.peer.trans H.sameDevice.symm)).trans H.ekAtom

theorem Session.hiddenIssuer (H : Session) (t : Rat) : ¬ Act H.ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t := by
  intro reveal
  exact H.honest ⟨_,.pub _,_,.pub _,t,reveal,(H.joined.firingAt H.valid).action R[27].actions[11] (List.getElem_mem ..)⟩

theorem Session.hiddenKey (H : Session) (event : String) (t : Rat) :
    ¬ Act H.ex "KeyReveal" [lit event,ek (.fresh H.s.endorsement)] t := by
  intro reveal
  have eq : ek (.fresh H.s.endorsement) = ek (F H.client "TPM_EK_Seed") := by rw [← H.ekAtom]; exact H.sameDevice
  have honest := normalized (xs := (R[27].actions[10].inst E H.client).args)
    ((H.joined.firingAt H.valid).action R[27].actions[10] (List.getElem_mem ..))
  apply H.honest
  refine ⟨_,.pub _,_,ok1 _ rfl (ok1 _ rfl (.fresh _)),t,reveal,?_⟩
  change Act H.ex "Honest" [ek (.fresh H.s.endorsement)] (tick H.joinAt)
  rw [eq]; exact honest

end
end TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
