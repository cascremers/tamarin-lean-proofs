import External.tls13_draft21.proofs.injective_auth.ClientIdentity

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.ClientHistory
open Tamarin.Semantics Marks Credentials
open Transcript (join)
open Lineage (Session)
open ClientIdentity (Seen opposite)
open Derivation (hs Has)

theorem index {ex t x a b} (ev : Seen ex t x a b) : ∃ n : Nat, t = n := by
  obtain ⟨_,n,h,_⟩ := ev
  exact ⟨n,h⟩

variable {T : Theory} {ex : Exe} (layout : Issuance.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid

theorem externalParty {a b k other id xy}
    (shared : Issuance.Shared T ex a b k)
    (rhs : Has ex.trace id other (lit "server") (hs k xy)) : b = other := by
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete
  obtain ⟨i,σ,made,_,rfl,rfl⟩ := shared
  obtain ⟨n,h⟩ := made.sorted ⟨"res_psk",.fresh⟩
  have key : External.secret σ = cls (.fresh n) := congrArg cls h
  rcases ClientIdentity.server layout valid rhs with zero | ⟨peer,t,entry⟩
  · have eq := TamarinDyLean.freeMessage_injective ok rfl rfl rfl (key.symm.trans zero)
    contradiction
  rcases entry with ⟨bad,_⟩ | ⟨_,_,τ,otherParty,_,rfl,eq⟩ | ⟨s,ticket⟩
  · exact False.elim (opposite bad.symm)
  · exact External.same ctx.handshake.external valid made otherParty eq false
  · obtain ⟨_,_,_,_,_,_,_,form,_⟩ := Completed.previous ctx valid (c := false) ticket
    exact False.elim (Fields.fresh_ne (f := "Expand") rfl n (form.symm.trans key))

include neq

theorem preceding {i a b key status}
    (ticket : Tickets.Prior ex.trace i ⟨a,b,lit "client",key,status⟩) :
    ∃ tid t, t < i ∧ Session ex.trace tid a (lit "client") key ∧ Seen ex t tid a b := by
  let auth := layout.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toAuth
  obtain ⟨tid,h,m,u,seen,lt⟩ := ticket
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨z,rfl⟩ := Quotient.exists_rep key
  obtain ⟨q,rfl⟩ := Quotient.exists_rep status
  obtain ⟨id,rfl⟩ := Quotient.exists_rep tid
  obtain ⟨hk,rfl⟩ := Quotient.exists_rep h
  obtain ⟨msg,rfl⟩ := Quotient.exists_rep m
  have act : ex.trace.actionOccursAt (post id x (.pub "client".toUTF8) hk z y q msg) u := by
    simp only [post,payload,Transcript.make]
    exact seen
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  obtain ⟨j,_,_,rrms,_,fields⟩ := priorRow (T := T) tr auth.reach (tid := id)
    (actor := x) (role := .pub "client".toUTF8) (hs := hk) (rms := z) (peer := y) (status := q) (m := msg) act
  rw [(fields rfl).1,(fields rfl).2] at rrms
  obtain ⟨⟨l,p,hl,_,pairEq⟩,_⟩ := State.postFacts (T := T) tr auth.state
    (tid := id) (actor := x) (role := .pub "client".toUTF8) (hs := hk) (rms := z) (peer := y)
    (status := q) (m := msg) act
  have previous := Identity.witness (T := T) tr neq auth.history
    (tid := id) (actor := x) (role := .pub "client".toUTF8) (hs := hk) (rms := z) (peer := y)
    (status := q) (m := msg) act hl pairEq
  rcases previous with ⟨v,_,k,ev,before⟩ | ⟨_,_,_,_,bad,_⟩
  · refine ⟨cls id,k,Std.lt_trans before lt,⟨cls y,cls msg,j,?_⟩,cls (pair v p),?_⟩
    · simp only [↓reduceIte,Transcript.make] at rrms
      exact rrms
    · rw [Identity.idRow,Transcript.make] at ev
      exact ev
  · exact False.elim (opposite bad)

include accept

/-- A server with the same resumption secret as the client is the peer
of that client. Iterate through tickets until a certificate or an external
PSK determines the two parties. -/
theorem binding {t id a b k id' other}
    (own : Session ex.trace id a (lit "client") k)
    (peer : Session ex.trace id' other (lit "server") k)
    (seen : Seen ex t id a b) (clean : ¬ Revealed ex b t) : b = other := by
  let auth := layout.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toAuth
  obtain ⟨n,rfl⟩ := index seen
  induction n using Nat.strongRecOn generalizing id id' k with
  | ind n ih =>
    rcases ClientIdentity.classify layout valid neq seen with standard | ⟨psk,xy,rhs,source⟩
    · exact Authentication.binding auth valid neq accept own peer opposite standard clean
    obtain ⟨_,_,_,_,_,localKey,registered,_⟩ := Lineage.established auth.toLineage valid own
    obtain ⟨_,_,_,_,_,remoteKey,otherRhs,raw,_⟩ := Lineage.established auth.toLineage valid peer
    have eq := (Lineage.rhsUnique auth.toLineage valid rhs registered).trans
      (Derivation.sameRms (localKey.symm.trans remoteKey)).1
    rcases source with external | ⟨s,ticket⟩
    · rw [← eq] at otherRhs
      exact externalParty layout valid external otherRhs
    rw [← Derivation.sameHs eq] at raw
    obtain ⟨u,i,lt,previous,identity⟩ := preceding layout valid neq ticket
    obtain ⟨v,counterpart⟩ := Authentication.counterpart auth valid neq previous raw
    obtain ⟨m,rfl⟩ := index identity
    exact ih m (Rat.natCast_lt_natCast.mp lt) previous counterpart identity
      (fun ⟨r,rev,before⟩ => clean ⟨r,rev,Std.lt_trans before lt⟩)

#tamarin_check_axioms binding
end TLS13Draft21.ClientHistory
