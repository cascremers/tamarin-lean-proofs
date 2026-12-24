import External.tls13_draft21.Shared.Handshake.Reception

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Agreement
open Tamarin.Semantics Marks Credentials
open Transcript (join Recorded)
open FinishedMAC (complete)
open HandshakeSecret (Clean)
open Derivation (Has)

structure Layout (T : Theory) : Prop where
  messages : FinishedMAC.Layout T
  transcript : one T "CTranscript" = true
  nonces : one T "CNonces" = true

def Mutual (T : Theory) (ex : Exe) (t : Rat) (id a who b : Q) :=
  ∃ (c : Bool), ∃ k m mode nc ns j other md,
    who = lit (side c) ∧ Flight.Bound T ex t c id a k m mode ∧
    ex.trace.actionOccursAt (row "CTranscript" [id,a,who,complete (!c) k m]) t ∧
    ex.trace.actionOccursAt (row "CNonces" [id,a,who,join nc ns]) t ∧
    j < t ∧ Flight.Bound T ex j (!c) other b k m md ∧
    ex.trace.actionOccursAt (row "RTranscript" [other,b,lit (side (!c)),complete (!c) k m]) j ∧
    Delivery.Prior ex j other b (lit (side (!c))) nc ns

theorem distinct (c : Bool) : lit (side c) ≠ lit (side (!c)) :=
  different (a := side c) (b := side (!c)) (by cases c <;> decide)

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid neq accept

private theorem agrees {t id a b c k nc ns other actor}
    (event : Peer.Event ex.trace t id a (lit (side c)) b) (clean : ¬ Revealed ex b t)
    (rhs : Has ex.trace id a (lit (side c)) k)
    (localRow : Recorded ex.trace id a (lit (side c)) nc ns)
    (peerRow : Recorded ex.trace other actor (lit (side (!c))) nc ns)
    (source : Delivery.Source ex actor (lit (side (!c))) k) : b = actor := by
  let auth := layout.messages.conditions.traffic.secrets.cert.complete.identity.toAuth
  rcases Peer.classify auth.toPeer valid event accept clean with sig | ticket
  · obtain ⟨d,x,y,role,own,sid,record⟩ := sig
    have same : c = d := by
      by_cases eq : c = d
      · exact eq
      · apply False.elim
        exact different (a := side c) (b := side d) (by cases c <;> cases d <;> first | contradiction | decide) role
    subst d
    obtain ⟨rfl,rfl⟩ := Lineage.nonceUnique auth.toLineage valid own localRow
    exact Lineage.sameActor auth.toLineage valid record peerRow
  · obtain ⟨psk,xy,status,registered,post⟩ := ticket
    obtain ⟨u,first,identify⟩ := Authentication.preceding auth valid post neq
    obtain ⟨v,lt,previous⟩ := identify status rfl
    obtain ⟨k',y,form,prior⟩ := source
    have keys := Derivation.sameHs ((Lineage.rhsUnique auth.toLineage valid registered rhs).trans form)
    rw [← keys] at prior
    obtain ⟨z,other⟩ := Authentication.counterpart auth valid neq first prior
    exact Authentication.binding auth valid neq accept first other (distinct c) previous
      (fun ⟨r,rev,before⟩ => clean ⟨r,rev,Std.lt_trans before lt⟩)

theorem handshake {id a who b status t}
    (seen : ex.trace.actionOccursAt (row "CIdentity" [id,a,who,join b (join status (lit "auth"))]) t)
    (clean : Clean ex a b t) (safe : Inheritance.Private ex a b t) :
    Mutual T ex t id a who b := by
  obtain ⟨c,k,m,mode,nc,ns,rfl,bound,origin,chain,localRow,transcript,nonces⟩ :=
    Reception.accepted layout.messages valid accept seen
  have event : Peer.Event ex.trace t id a (lit (side c)) b := ⟨"CIdentity",.inl rfl,status,seen⟩
  have rhs : Has ex.trace id a (lit (side c)) k := by
    obtain ⟨_,_,_,_,h,_⟩ := bound
    exact h
  have cert := layout.messages.conditions.traffic.secrets
  have secret := HandshakeSecret.hidden cert valid neq accept event rhs clean safe
  have sent := FinishedMAC.origin layout.messages valid origin secret
  have checked := cert.cert.complete
  obtain ⟨j,other,actor,md,nc',ns',lt,posted,peerKey,src,otherChain,u,record,prior⟩ :=
    Delivery.delivered checked.identity.toLineage valid checked.handshake sent
  obtain ⟨rfl,rfl⟩ := Transcript.same chain otherChain rfl
  have same := agrees layout valid neq accept event clean.ltk rhs localRow ⟨u,record⟩ src
  subst actor
  exact ⟨c,k,m,mode,nc,ns,j,other,md,rfl,bound,transcript,nonces,lt,peerKey,posted,u,record,prior⟩

omit neq accept in
theorem transcript {id a who b t m} (paired : Mutual T ex t id a who b)
    (seen : ex.trace.actionOccursAt (row "CTranscript" [id,a,who,m]) t) :
    ∃ (c : Bool), who = lit (side c) ∧ ∃ tid j,
      ex.trace.actionOccursAt (row "RTranscript" [tid,b,lit (side (!c)),m]) j ∧ j < t := by
  obtain ⟨c,k,p,_,_,_,j,tid,_,sideEq,_,localMsg,_,lt,_,other,_⟩ := paired
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := Theory.sameTimeAction (T := theory T) tr "CTranscript" layout.transcript rfl rfl seen localMsg
  have same : m = complete (!c) k p := Option.some.inj (col eq 3)
  subst m
  exact ⟨c,sideEq,tid,j,other,lt⟩

omit neq accept in
theorem nonces {id a who b t n} (paired : Mutual T ex t id a who b)
    (seen : ex.trace.actionOccursAt (row "CNonces" [id,a,who,n]) t) :
    ∃ (c : Bool), who = lit (side c) ∧ ∃ tid j,
      ex.trace.actionOccursAt (row "RNonces" [tid,b,lit (side (!c)),n]) j ∧ j < t := by
  obtain ⟨c,_,_,_,x,y,j,tid,_,sideEq,_,_,localRow,lt,_,_,u,other,before⟩ := paired
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := Theory.sameTimeAction (T := theory T) tr "CNonces" layout.nonces rfl rfl seen localRow
  have same : n = join x y := Option.some.inj (col eq 3)
  subst n
  exact ⟨c,sideEq,tid,u,other,Std.lt_trans before lt⟩

#tamarin_check_axioms handshake
#tamarin_check_axioms transcript
#tamarin_check_axioms nonces
end TLS13Draft21.Agreement
