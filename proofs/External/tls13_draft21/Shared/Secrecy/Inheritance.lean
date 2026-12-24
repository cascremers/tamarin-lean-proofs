import External.tls13_draft21.Shared.Secrecy.Inputs

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Inheritance
open Tamarin.Semantics Marks Credentials Knowledge
open Transcript (join)
open Derivation (ext ms hs rms Has)
open Peer (Event)
open Lineage (Session)

structure Layout (T : Theory) : Prop extends toAuth : Authentication.Layout T "L", toInputs : Inputs.Layout T

def Private (ex : Exe) (a b : Q) (bound : Rat) :=
  ∀ x key t, (x = a ∨ x = b) → t < bound → ¬ Release.leaked ex x key t

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid
theorem sameSide {tid tid' actor actor' role key}
    (own : Session ex.trace tid actor role key) (other : Session ex.trace tid' actor' role key) :
    actor = actor' := by
  obtain ⟨_,_,_,_,_,key₁,_,_,m,rec⟩ := Lineage.established layout.toLineage valid own
  obtain ⟨_,_,_,_,_,key₂,_,_,m',rec'⟩ := Lineage.established layout.toLineage valid other
  obtain ⟨rfl,rfl⟩ := Transcript.same m m' (Derivation.sameRms (key₁.symm.trans key₂)).2
  exact Lineage.sameActor layout.toLineage valid rec rec'

include neq accept
theorem unreleased {i tid actor role peer key u}
    (sess : Session ex.trace tid actor role key) (event : Event ex.trace i tid actor role peer)
    (clean : ¬ Revealed ex peer i) (safe : Private ex actor peer u) :
    ¬ Inputs.Released ex u key := by
  rintro ⟨⟨a,b,c,k,q⟩,t,lt,prior,rfl,seen⟩
  obtain ⟨tid',other,_⟩ := Authentication.preceding layout.toAuth valid prior neq
  apply safe a _ t _ lt seen
  change Session ex.trace tid' a c k at other
  by_cases same : role = c
  · subst c
    exact .inl (sameSide layout valid sess other).symm
  · exact .inr (Authentication.binding layout.toAuth valid neq accept sess other same event clean).symm

/-- If an authenticated handshake secret is available by time u, follow
the PSK input backwards. Each resumption forces an earlier identity event.
The terminal event has no authenticated ticket and must be justified
independently by a certificate. -/
theorem descend {i tid actor role peer h u}
    (event : Event ex.trace i tid actor role peer) (derived : Has ex.trace tid actor role h)
    (clean : ¬ Revealed ex peer i) (safe : Private ex actor peer u) (used : Uses T ex u h) :
    ∃ j id k, j ≤ i ∧ Event ex.trace j id actor role peer ∧ Has ex.trace id actor role k ∧
      ¬ Peer.ByTicket ex.trace j id actor role peer ∧ Uses T ex u k := by
  have indexed {t x} (ev : Event ex.trace t x actor role peer) : ∃ n : Nat, t = n := by
    obtain ⟨_,_,_,n,h,_⟩ := ev
    exact ⟨n,h⟩
  obtain ⟨n,rfl⟩ := indexed event
  induction n using Nat.strongRecOn generalizing tid h with
  | ind n ih =>
    by_cases ticket : Peer.ByTicket ex.trace n tid actor role peer
    · obtain ⟨psk,xy,a,rhs,post⟩ := ticket
      obtain ⟨old,sess,identity⟩ := Authentication.preceding layout.toAuth valid post neq
      obtain ⟨t,earlier,id⟩ := identity a rfl
      obtain ⟨m,rfl⟩ := indexed id
      have prior : ¬ Revealed ex peer m :=
        fun ⟨r,rev,lt⟩ => clean ⟨r,rev,Std.lt_trans lt earlier⟩
      have never := unreleased layout valid neq accept sess id prior safe
      obtain ⟨k,d,msg,_,_,shape,origin,_⟩ := Lineage.established layout.toLineage valid sess
      rw [Lineage.rhsUnique layout.toLineage valid derived rhs] at used
      obtain ⟨r,lt,_,es⟩ := Inputs.extract layout.toInputs valid (.inl used)
      obtain ⟨s,lt',read,_⟩ := Inputs.extract layout.toInputs valid (.inl es)
      change psk = rms (hs k d) msg at shape
      change ¬ Inputs.Released ex u psk at never
      rw [shape] at read never
      rcases Inputs.expand layout.toInputs valid (.inl read) with ⟨v,before,master⟩ | ⟨leak,_⟩
      · obtain ⟨w,step,_,j,r',σ,p,le,fire,mem,eq⟩ := Inputs.extract layout.toInputs valid (.inl master)
        have beforeU := Std.lt_trans step (Std.lt_trans before (Std.lt_trans lt' lt))
        have prev : Uses T ex u (hs k d) := ⟨j,r',σ,p,Std.le_trans le (Std.le_of_lt beforeU),fire,mem,eq⟩
        obtain ⟨t',id',k',bound,rest⟩ := ih m (Rat.natCast_lt_natCast.mp earlier) origin prev id prior
        exact ⟨t',id',k',Std.le_trans bound (Std.le_of_lt earlier),rest⟩
      · obtain ⟨e,j,earlier',issued,eq,leaked⟩ := leak
        exact (never ⟨e,j,Std.lt_trans earlier' (Std.lt_trans lt' lt),issued,eq,leaked⟩).elim
    · exact ⟨_,tid,h,Std.le_refl _,event,derived,ticket,used⟩

#tamarin_check_axioms descend
end TLS13Draft21.Inheritance
