import External.tls13_draft21.Shared.Authentication.Peer

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Authentication
open Tamarin.Semantics Marks Credentials
open Transcript (join Tr)
open Lineage (Session KeySource)
open Peer (Event)

structure Layout (T : Theory) (last : String) : Prop extends toPeer : Peer.Layout T where
  reach : PostCheck T last true
  state : (allRules T).all State.check = true
  history : (allRules T).all Identity.check = true

variable {T : Theory} {last : String} {ex : Exe}
  (layout : Layout T last) (valid : Valid T ex)
include layout valid

theorem preceding {i : Rat} {e : Tickets.Entry Q} (prior : Tickets.Prior ex.trace i e)
    (neq : Identity.NoEqual ex.trace) :
    ∃ tid, Session ex.trace tid e.actor e.role e.key ∧
      (∀ a, e.status = join a (lit "auth") → ∃ t, t < i ∧ Event ex.trace t tid e.actor e.role e.peer) := by
  obtain ⟨tid,h,m,u,seen,lt⟩ := prior
  obtain ⟨actor,peer,role,key,status⟩ := e
  obtain ⟨x,rfl⟩ := Quotient.exists_rep actor
  obtain ⟨y,rfl⟩ := Quotient.exists_rep peer
  obtain ⟨s,rfl⟩ := Quotient.exists_rep role
  obtain ⟨z,rfl⟩ := Quotient.exists_rep key
  obtain ⟨q,rfl⟩ := Quotient.exists_rep status
  obtain ⟨id,rfl⟩ := Quotient.exists_rep tid
  obtain ⟨hs,rfl⟩ := Quotient.exists_rep h
  obtain ⟨msg,rfl⟩ := Quotient.exists_rep m
  have act : ex.trace.actionOccursAt (post id x s hs z y q msg) u := by
    simp only [post,payload,Transcript.make]
    exact seen
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  obtain ⟨j,b,c,rrms,_,fields⟩ := priorRow (T := T) tr layout.reach (tid := id)
    (actor := x) (role := s) (hs := hs) (rms := z) (peer := y) (status := q) (m := msg) act
  rw [(fields rfl).1,(fields rfl).2] at rrms
  refine ⟨cls id,⟨cls y,cls msg,j,?_⟩,?_⟩
  · simp only [↓reduceIte,Transcript.make] at rrms
    exact rrms
  intro a auth
  obtain ⟨⟨l,p,hl,_,pairEq⟩,_⟩ := State.postFacts (T := T) tr layout.state
    (tid := id) (actor := x) (role := s) (hs := hs) (rms := z) (peer := y) (status := q) (m := msg) act
  have pe : cls p = lit "auth" := (Transcript.parts
    ((Transcript.make l p).symm.trans (pairEq.symm.trans auth))).2
  have previous := Identity.witness (T := T) tr neq layout.history
    (tid := id) (actor := x) (role := s) (hs := hs) (rms := z) (peer := y) (status := q) (m := msg)
    act hl pairEq
  rcases previous with ⟨v,_,k,ev,before⟩ | ⟨v,_,k,ev,_,_,before⟩
  · refine ⟨k,Std.lt_trans before lt,"CIdentity",.inl rfl,cls v,?_⟩
    rw [Identity.idRow,Transcript.make,Transcript.make,pe] at ev
    exact ev
  · refine ⟨k,?_, "CIdentityPost",.inr rfl,cls v,?_⟩
    · rcases before with l | rfl
      · exact Std.lt_trans l lt
      · exact lt
    rw [Identity.idRow,Transcript.make,Transcript.make,pe] at ev
    exact ev

theorem counterpart (neq : Identity.NoEqual ex.trace) {tid a b c d key}
    (own : Session ex.trace tid a c key) (other : KeySource ex.trace b d key) :
    ∃ id, Session ex.trace id b d key := by
  obtain ⟨p,xy,m,_,_,eq,_⟩ := Lineage.established layout.toLineage valid own
  rcases other with zero | ⟨n,fresh⟩ | ⟨e,_,h,rfl,rfl,rfl⟩
  · exact (Fields.pub_ne (f := "Expand") rfl "0" (eq.symm.trans zero)).elim
  · exact (Fields.fresh_ne (f := "Expand") rfl n (eq.symm.trans fresh)).elim
  · obtain ⟨id,s,_⟩ := preceding layout valid h neq
    exact ⟨id,s⟩

omit layout valid in
private theorem opposite {x y : Q} {c : Bool} (h : x = lit (side c)) (validRole : Peer.isRole y)
    (diff : x ≠ y) : lit (side (!c)) = y := by
  subst x
  cases c <;> rcases validRole with rfl | rfl <;> first | rfl | exact False.elim (diff rfl)

theorem signedSession {tid actor role peer tid' actor' role' key}
    (own : Session ex.trace tid actor role key) (other : Session ex.trace tid' actor' role' key)
    (diff : role ≠ role') (signed : Peer.BySignature ex.trace tid actor role peer) : peer = actor' := by
  obtain ⟨c,n1,n2,sideEq,localRow,id,sigRow⟩ := signed
  rw [opposite sideEq (Peer.actualRole layout.toPeer valid other) diff] at sigRow
  obtain ⟨_,_,_,x,y,k,_,_,m,rec⟩ := Lineage.established layout.toLineage valid own
  obtain ⟨_,_,_,u,v,k',_,_,m',rec'⟩ := Lineage.established layout.toLineage valid other
  obtain ⟨e1,e2⟩ := Lineage.nonceUnique layout.toLineage valid localRow rec
  have messages := (Derivation.sameRms (k.symm.trans k')).2
  obtain ⟨e3,e4⟩ := Transcript.same m m' messages
  rw [e1,e2,e3,e4] at sigRow
  exact Lineage.sameActor layout.toLineage valid sigRow rec'

theorem previous {i tid actor role peer tid' actor' role' key}
    (neq : Identity.NoEqual ex.trace)
    (own : Session ex.trace tid actor role key) (other : Session ex.trace tid' actor' role' key)
    (ticket : Peer.ByTicket ex.trace i tid actor role peer) :
    ∃ u v old t, t < i ∧ Event ex.trace t u actor role peer ∧
      Session ex.trace u actor role old ∧ Session ex.trace v actor' role' old := by
  obtain ⟨psk,xy,a,rhs,post⟩ := ticket
  obtain ⟨u,sess,id⟩ := preceding layout valid post neq
  obtain ⟨t,earlier,seen⟩ := id a rfl
  obtain ⟨_,_,_,_,_,k,h,_⟩ := Lineage.established layout.toLineage valid own
  obtain ⟨_,_,_,_,_,k',_,raw,_⟩ := Lineage.established layout.toLineage valid other
  have main := Lineage.rhsUnique layout.toLineage valid rhs h
  have same := Derivation.sameHs (main.trans (Derivation.sameRms (k.symm.trans k')).1)
  rw [← same] at raw
  obtain ⟨v,sess'⟩ := counterpart layout valid neq sess raw
  exact ⟨u,v,psk,t,earlier,seen,sess,sess'⟩

/-- Descend through the issuing sessions. The observation on the peer side
may be later than the current identity event, so only the authenticating
side supplies the induction index. -/
theorem binding (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)
    {i tid actor role peer tid' actor' role' key}
    (own : Session ex.trace tid actor role key) (other : Session ex.trace tid' actor' role' key)
    (diff : role ≠ role') (seen : Event ex.trace i tid actor role peer)
    (clean : ¬ Revealed ex peer i) : peer = actor' := by
  have indexed {t x} (ev : Event ex.trace t x actor role peer) : ∃ n : Nat, t = n := by
    obtain ⟨_,_,_,n,h,_⟩ := ev
    exact ⟨n,h⟩
  obtain ⟨n,rfl⟩ := indexed seen
  induction n using Nat.strongRecOn generalizing tid tid' key with
  | ind n ih =>
    rcases Peer.classify layout.toPeer valid seen accept clean with sig | psk
    · exact signedSession layout valid own other diff sig
    obtain ⟨u,v,old,t,earlier,id,left,right⟩ := previous layout valid neq own other psk
    obtain ⟨k,rfl⟩ := indexed id
    exact ih k (Rat.natCast_lt_natCast.mp earlier) left right id
      (fun ⟨r,rev,lt⟩ => clean ⟨r,rev,Std.lt_trans lt earlier⟩)

#tamarin_check_axioms binding
end TLS13Draft21.Authentication
