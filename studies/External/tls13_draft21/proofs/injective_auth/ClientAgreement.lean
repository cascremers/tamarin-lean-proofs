import External.tls13_draft21.proofs.injective_auth.ClientHistory

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.ClientAgreement
open Tamarin.Semantics Marks Credentials
open Transcript (join)
open Lineage (Session)
open ClientIdentity (Seen)
open Derivation (hs Has rms)

variable {T : Theory} {ex : Exe} (layout : Issuance.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid neq accept

private theorem unreleased {id t a b key w}
    (own : Session ex.trace id a (lit "client") key) (seen : Seen ex t id a b)
    (clean : ¬ Revealed ex b t) (safe : Inheritance.Private ex a b w) :
    ¬ Inputs.Released ex w key := by
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete.identity
  rintro ⟨⟨owner,peer,role,k,status⟩,u,lt,post,rfl,disclosed⟩
  obtain ⟨s,session,_⟩ := Authentication.preceding ctx.toAuth valid post neq
  change Session ex.trace s owner role k at session
  apply safe owner k _ _ lt disclosed
  rcases Peer.actualRole ctx.toPeer valid session with rfl | rfl
  · exact .inl (Inheritance.sameSide ctx valid session own)
  · exact .inr (ClientHistory.binding layout valid neq accept own session seen clean).symm

theorem hidden {t id a b h w} (seen : Seen ex t id a b)
    (derived : Has ex.trace id a (lit "client") h)
    (clean : HandshakeSecret.Clean ex a b t) (safe : Inheritance.Private ex a b w) :
    ¬ Knowledge.Uses T ex w h := by
  let cert := layout.agreement.messages.conditions.traffic.secrets
  let ctx := cert.cert.complete
  let line := ctx.identity.toLineage
  obtain ⟨n,rfl⟩ := ClientHistory.index seen
  induction n using Nat.strongRecOn generalizing id h with
  | ind n ih =>
    rcases ClientIdentity.classify layout valid neq seen with standard | ⟨psk,xy,rhs,source⟩
    · exact HandshakeSecret.hidden cert valid neq accept standard derived clean safe
    intro used
    rw [Lineage.rhsUnique line valid derived rhs] at used
    obtain ⟨_,lt,_,es⟩ := Inputs.extract ctx.handshake.inputs valid (.inl used)
    obtain ⟨_,lt',read,_⟩ := Inputs.extract ctx.handshake.inputs valid (.inl es)
    have pskUse := PairSecret.raise (Std.lt_trans lt' lt) read
    rcases source with ⟨i,σ,made,rfl,rfl,rfl⟩ | ⟨s,ticket⟩
    · exact External.hidden ctx.handshake.external valid made safe pskUse
    obtain ⟨old,t,before,sess,identity⟩ := ClientHistory.preceding layout valid neq ticket
    obtain ⟨m,rfl⟩ := ClientHistory.index identity
    have prior := clean.prior (Std.le_of_lt before)
    have never := unreleased layout valid neq accept sess identity prior.ltk safe
    obtain ⟨k,d,msg,_,_,shape,origin,_⟩ := Lineage.established line valid sess
    rw [shape] at pskUse never
    rcases Inputs.expand ctx.handshake.inputs valid (.inl pskUse) with ⟨_,earlier,master⟩ | ⟨leak,_⟩
    · obtain ⟨_,step,_,prev⟩ := Inputs.extract ctx.handshake.inputs valid (.inl master)
      exact ih m (Rat.natCast_lt_natCast.mp before) origin identity prior
        (PairSecret.raise (Std.lt_trans step earlier) prev)
    · exact never leak

/-- Only the sender's existence is needed here. The two nonce observations
in the query identify which server session it is. -/
theorem handshake {id a b status t}
    (seen : ex.trace.actionOccursAt (row "CIdentity" [id,a,lit "client",join b status]) t)
    (clean : HandshakeSecret.Clean ex a b t) (safe : Inheritance.Private ex a b t) :
    ∃ server, Agreement.Mutual T ex t id a (lit "client") server := by
  let ag := layout.agreement
  obtain ⟨c,k,m,mode,nc,ns,role,bound,origin,chain,_,transcript,nonces⟩ :=
    Reception.accepted ag.messages valid accept seen
  obtain rfl := Witness.sideEq (c := true) role
  have rhs : Has ex.trace id a (lit "client") k := by
    obtain ⟨_,_,_,_,h,_⟩ := bound
    exact h
  have secret := hidden layout valid neq accept ⟨_,seen⟩ rhs clean safe
  have sent := FinishedMAC.origin ag.messages valid origin secret
  let ctx := ag.messages.conditions.traffic.secrets.cert.complete
  obtain ⟨j,other,actor,md,nc',ns',lt,posted,peerKey,_,otherChain,u,record,prior⟩ :=
    Delivery.delivered ctx.identity.toLineage valid ctx.handshake sent
  obtain ⟨rfl,rfl⟩ := Transcript.same chain otherChain rfl
  exact ⟨actor,true,k,m,mode,nc,ns,j,other,md,rfl,bound,transcript,nonces,lt,peerKey,posted,u,record,prior⟩

#tamarin_check_axioms hidden
#tamarin_check_axioms handshake
end TLS13Draft21.ClientAgreement
