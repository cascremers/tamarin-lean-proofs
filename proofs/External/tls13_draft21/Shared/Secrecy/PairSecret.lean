import External.tls13_draft21.Shared.Handshake.Completed

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.PairSecret
open Tamarin.Semantics Marks Credentials Knowledge
open Flight (Bound)
open Inheritance (Private)
open Lineage (Session)
open Derivation (hs rms)
open Erasure (Uncompromised)

variable {T : Theory} {ex : Exe} (layout : Completed.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace)

theorem before {t u a} (lt : t < u) (clean : Uncompromised ex a u) : Uncompromised ex a t :=
  fun i x s prior => clean i x s (Std.lt_trans prior lt)

theorem swap {a b w} (safe : Private ex a b w) : Private ex b a w :=
  fun x k t who => safe x k t who.symm

theorem earlier {w v a b} (lt : v < w) (safe : Private ex a b w) : Private ex a b v :=
  fun x k t who prior => safe x k t who (Std.lt_trans prior lt)

theorem raise {w v k} (lt : v < w) (used : Uses T ex v k) : Uses T ex w k := by
  obtain ⟨j,r,σ,p,le,rest⟩ := used
  exact ⟨j,r,σ,p,Std.le_trans le (Std.le_of_lt lt),rest⟩

theorem differentSources {c a t key d b} (x : External.Assigned T ex c a key)
    (y : Completed.Prior T ex t d b key) : False := by
  obtain ⟨i,σ,made,_,rfl⟩ := x
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := y
  obtain ⟨n,h⟩ := made.sorted ⟨"res_psk",.fresh⟩
  exact Fields.fresh_ne (f := "Expand") rfl n (eq.symm.trans (congrArg cls h))

include layout valid neq
private theorem noRelease {id id' a b key w}
    (l : Session ex.trace id a (lit "client") key) (r : Session ex.trace id' b (lit "server") key)
    (safe : Private ex a b w) : ¬ Inputs.Released ex w key := by
  rintro ⟨⟨owner,peer,role,k,status⟩,t,lt,post,rfl,seen⟩
  obtain ⟨s,session,_⟩ := Authentication.preceding layout.identity.toAuth valid post neq
  change Session ex.trace s owner role k at session
  apply safe owner k _ _ lt seen
  rcases Peer.actualRole layout.identity.toPeer valid session with rfl | rfl
  · exact .inl (Inheritance.sameSide layout.identity valid session l)
  · exact .inr (Inheritance.sameSide layout.identity valid session r)

private theorem underlying {id id' a b k m w}
    (l : Session ex.trace id a (lit "client") (rms k m)) (r : Session ex.trace id' b (lit "server") (rms k m))
    (safe : Private ex a b w) (known : Uses T ex w (rms k m)) : Uses T ex w k := by
  rcases Inputs.expand layout.handshake.inputs valid (.inl known) with ⟨v,lt,master⟩ | ⟨leak,_⟩
  · obtain ⟨s,before,_,used⟩ := Inputs.extract layout.handshake.inputs valid (.inl master)
    exact raise (Std.lt_trans before lt) used
  · exact (noRelease layout valid neq l r safe leak).elim

/-- In a PSK-only handshake both peers used the same key. If that key came
from another session, the two resumption secrets determine equal transcripts
and handshake keys there. Recurse on the earlier client completion. -/
theorem hidden {i u a b id id' k m md md' w}
    (l : Bound T ex (tick i) true id a k m md) (r : Bound T ex u false id' b k m md')
    (left : Uncompromised ex a (tick i)) (right : Uncompromised ex b u)
    (safe : Private ex a b w) : ¬ Uses T ex w k := by
  induction i using Nat.strongRecOn generalizing u id id' k m md md' with
  | ind i ih =>
    by_cases zero : md = lit "0"
    · obtain ⟨p,x,xy,rfl,_,⟨ch,sh,m₁,key,_⟩,src,_⟩ := l
      obtain ⟨q,y,xy',eq,_,⟨ch',sh',m₂,key',_⟩,src',_⟩ := r
      obtain ⟨rfl,rfl⟩ := Hellos.same m₁ m₂ rfl
      have mode := key'.symm.trans (key.trans zero)
      obtain rfl := Derivation.sameHs eq
      have no : lit "0" ≠ lit "na" := different (a := "0") (b := "na") (by decide)
      have one := src (fun h => no (zero.symm.trans h))
      have two := src' (fun h => no (mode.symm.trans h))
      intro known
      obtain ⟨v,lt,_,es⟩ := Inputs.extract layout.handshake.inputs valid (.inl known)
      obtain ⟨s,lt',read,_⟩ := Inputs.extract layout.handshake.inputs valid (.inl es)
      have used := raise (Std.lt_trans lt' lt) read
      rcases Completed.split layout valid one with assigned | prior
      · rcases Completed.split layout valid two with second | prior'
        · obtain ⟨l,σ,made,rfl,k₁⟩ := assigned
          obtain ⟨r,τ,issued,rfl,k₂⟩ := second
          rw [External.same layout.handshake.external valid issued made (k₂.symm.trans k₁) false] at safe
          rw [k₁] at used
          exact External.hidden layout.handshake.external valid made safe used
        · exact differentSources assigned prior'
      rcases Completed.split layout valid two with second | prior'
      · exact differentSources second prior
      obtain ⟨a',k₁,m',v,j,lt₁,s₁,kEq,p₁⟩ := prior
      obtain ⟨b',k₂,m'',z,h,lt₂,s₂,kEq',p₂⟩ := prior'
      obtain ⟨rfl,rfl⟩ := Derivation.sameRms (kEq.symm.trans kEq')
      rw [kEq] at used s₁ s₂
      exact ih j (Nat.lt_of_succ_lt_succ (Rat.natCast_lt_natCast.mp lt₁)) p₁ p₂
        (before lt₁ left) (before lt₂ right) (underlying layout valid neq s₁ s₂ safe used)
    · exact Flight.hidden layout.handshake valid l r rfl zero left right w

#tamarin_check_axioms hidden
end TLS13Draft21.PairSecret
