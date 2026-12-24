import Distribution.examples.asiaccs20_POIDC.OIDC_Implicit.ImplicitEvidence

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

variable {ctx : Context} {s d b u m a uri rp idp cl red auth n uid sig : V}

theorem perform (h : Input ctx u (enter d m)) (br : Browser ctx b u)
    (ses : Session ctx b d s) : Client ctx s d m := by
  cases h with
  | safe h => exact .safe h
  | consent c => exact .consent rfl ses br c

theorem follow {t : V} (h : Server ctx a s (redirect uri m))
    (src : Session ctx b a s) (dst : Session ctx b d t) (owner : HasURI ctx uri d) :
    Client ctx t d m := by
  cases h with
  | safe h => exact .safe h.2.2
  | request toIdp toRP => exact .request (sameOwner owner toIdp) toRP
  | response e ses toRP done =>
    subst a
    have ed := sameOwner owner toRP
    subst d
    exact .response rfl dst (sameBrowser ses src ▸ done)

theorem present (h : Server ctx d s (display m)) : Shown ctx d m := by
  cases h with
  | safe h => exact .safe h.2
  | challenge e => exact .challenge e

theorem leak (h : Client ctx s d m) (comp : ∃ t, event ctx.ex "Is_Compromised" [d] t) :
    Safe ctx m := by
  cases h with
  | safe h => exact h
  | request e _ | consent e _ _ _ => exact (ctx.idpOK (e ▸ comp)).elim
  | response e _ _ => exact (ctx.rpOK (e ▸ comp)).elim

theorem requested (h : Client ctx s idp (req cl red auth n)) (owner : HasURI ctx red rp) :
    Safe ctx n ∨ target ctx rp idp := by
  cases h with
  | safe h => exact .inl h.2.2.2.2
  | request e uri => exact .inr ⟨sameOwner owner uri,e⟩

theorem prompted (h : Shown ctx idp (ask idp rp u n)) :
    Safe ctx n ∨ target ctx rp idp := by
  cases h with
  | safe h => exact .inl h.2.2.2.2
  | challenge _ => exact .inr ⟨rfl,rfl⟩

theorem permitted (h : Client ctx s ctx.idp (permission ctx.idp ctx.rp u n))
    (secret : ¬ Safe ctx n) (acc : Account ctx uid u ctx.idp) :
    ∃ b, Session ctx b ctx.idp s ∧ Done ctx uid b := by
  cases h with
  | safe h => exact (secret h.2.2.2.2).elim
  | consent _ ses br given => exact ⟨_,ses,u,given,acc,br⟩

theorem accepted (h : Client ctx s ctx.rp (resp ctx.idp uid cl n sig))
    (secret : ¬ Safe ctx n) : ∃ b, Session ctx b ctx.rp s ∧ Done ctx uid b := by
  cases h with
  | safe h => exact (secret h.2.1.2.2.2.2.2).elim
  | response _ ses done => exact ⟨_,ses,done⟩

end OIDC_Implicit.Login
