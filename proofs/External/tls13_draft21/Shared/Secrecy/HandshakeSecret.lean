import External.tls13_draft21.Shared.Authentication.Certificates

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.HandshakeSecret
open Tamarin.Semantics Marks Credentials
open Erasure (Uncompromised)
open PairSecret (swap)

structure Clean (ex : Exe) (a b : Q) (t : Rat) : Prop where
  ltk : ¬ Revealed ex b t
  own : Uncompromised ex a t
  peer : Uncompromised ex b t

theorem Clean.prior {ex a b i j} (h : Clean ex a b j) (le : i ≤ j) : Clean ex a b i :=
  ⟨fun ⟨t,rev,lt⟩ => h.ltk ⟨t,rev,Std.lt_of_lt_of_le lt le⟩,
   fun id x t lt => h.own id x t (Std.lt_of_lt_of_le lt le),
   fun id x t lt => h.peer id x t (Std.lt_of_lt_of_le lt le)⟩

variable {T : Theory} {ex : Exe} (layout : Certificates.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid neq accept

/-- Secrecy up to a use time w. DH and long-term-key disclosures are
excluded only before the identity event. The PSK condition is needed
only before w, so this also applies to an early Finished check. -/
theorem hidden {t id a role b h w} (event : Peer.Event ex.trace t id a role b)
    (derived : Derivation.Has ex.trace id a role h) (clean : Clean ex a b t)
    (safe : Inheritance.Private ex a b w) : ¬ Knowledge.Uses T ex w h := by
  intro used
  have auth := layout.cert.complete.identity
  obtain ⟨j,u,k,le,prior,rhs,no,known⟩ :=
    Inheritance.descend auth valid neq accept event derived clean.ltk safe used
  have earlier := clean.prior le
  have signed := (Certificates.classify layout valid accept prior earlier.ltk).resolve_right no
  obtain ⟨i,n,c,x,y,m,mode,md,tail,s,rfl,lt,rfl,left,right⟩ := signed
  have localRhs : Derivation.Has ex.trace u a (lit (side c)) x := by
    obtain ⟨_,_,_,_,localRhs,_⟩ := left.1
    exact localRhs
  rw [Lineage.rhsUnique auth.toLineage valid rhs localRhs] at known
  have other := PairSecret.before (Tickets.earlier lt) earlier.peer
  cases c
  · exact (Confirmed.hidden layout.cert valid neq right left other earlier.own (swap safe)).2 known
  · exact (Confirmed.hidden layout.cert valid neq left right earlier.own other safe).1 known

#tamarin_check_axioms hidden
end TLS13Draft21.HandshakeSecret
