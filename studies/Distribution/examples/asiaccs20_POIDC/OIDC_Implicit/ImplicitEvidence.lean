import Distribution.examples.asiaccs20_POIDC.OIDC_Implicit.ImplicitFlow

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Account (ctx : Context) (uid u idp : V) :=
  ∃ k, event ctx.ex "UserID_belongs_To" [uid,u,idp] k
abbrev Browser (ctx : Context) (b u : V) :=
  ∃ t, event ctx.ex "BrowserUser" [b,u] t
abbrev Start (ctx : Context) (u rp idp : V) (before : Nat) :=
  ∃ t, event ctx.ex "UserStartsSession" [u,rp,idp] t ∧ t < tick before
abbrev Consent (ctx : Context) (u : V) :=
  ∃ t, event ctx.ex "UserGivesConsent" [u,ctx.rp,ctx.idp] t ∧ t < tick ctx.finish ∧
    ∃ a, event ctx.ex "UserStartsSession" [u,ctx.rp,ctx.idp] a ∧ a < t
abbrev Done (ctx : Context) (uid b : V) :=
  ∃ u, Consent ctx u ∧ Account ctx uid u ctx.idp ∧ Browser ctx b u

abbrev req (cl red auth n : V) := V.pair (lit "authRequest") (.pair cl (.pair red (.pair auth n)))
abbrev notice (tag : String) (idp rp u n : V) := V.pair (lit tag) (.pair idp (.pair rp (.pair u n)))
abbrev ask := notice "pleaseGiveConsent"
abbrev permission := notice "Consent"
abbrev token (idp uid cl n : V) := V.pair (lit "id_token")
  (.pair (.pair (lit "iss") idp) (.pair (.pair (lit "sub") uid)
    (.pair (.pair (lit "aud") cl) (.pair (lit "nonce") n))))
abbrev resp (idp uid cl n sig : V) := V.pair (lit "AuthResponse") (.pair (token idp uid cl n) sig)
abbrev redirect (uri m : V) := V.pair (lit "redirectToURI") (.pair uri m)
abbrev display (m : V) := V.pair (lit "show") m
abbrev enter (d m : V) := V.pair (lit "userAction") (.pair d m)

-- Safe payloads may circulate freely. For those carrying a protected
-- nonce, record the evidence that must accompany each channel hop.
inductive Client (ctx : Context) (s d : V) : V → Prop
  | safe {m} : Safe ctx m → Client ctx s d m
  | request {cl red auth n} : d = ctx.idp → HasURI ctx red ctx.rp →
      Client ctx s d (req cl red auth n)
  | consent {b u n} : d = ctx.idp → Session ctx b ctx.idp s → Browser ctx b u → Consent ctx u →
      Client ctx s d (permission ctx.idp ctx.rp u n)
  | response {b uid cl n sig} : d = ctx.rp → Session ctx b ctx.rp s → Done ctx uid b →
      Client ctx s d (resp ctx.idp uid cl n sig)

inductive Server (ctx : Context) (d s : V) : V → Prop
  | safe {m} : Safe ctx m → Server ctx d s m
  | request {cl red auth n} : HasURI ctx auth ctx.idp → HasURI ctx red ctx.rp →
      Server ctx d s (redirect auth (req cl red auth n))
  | challenge {u n} : d = ctx.idp → Server ctx d s (display (ask ctx.idp ctx.rp u n))
  | response {b red uid cl n sig} : d = ctx.idp → Session ctx b ctx.idp s →
      HasURI ctx red ctx.rp → Done ctx uid b → Server ctx d s (redirect red (resp ctx.idp uid cl n sig))

inductive Input (ctx : Context) (u : V) : V → Prop
  | safe {d m} : Safe ctx m → Input ctx u (enter d m)
  | consent {n} : Consent ctx u → Input ctx u (enter ctx.idp (permission ctx.idp ctx.rp u n))

inductive Shown (ctx : Context) (d : V) : V → Prop
  | safe {m} : Safe ctx m → Shown ctx d m
  | challenge {u n} : d = ctx.idp → Shown ctx d (ask ctx.idp ctx.rp u n)

end OIDC_Implicit.Login
