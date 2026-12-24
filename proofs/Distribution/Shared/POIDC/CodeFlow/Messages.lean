import Distribution.Shared.POIDC.CodeFlow.Sessions

namespace OIDC_CodeFlow_no_ClientSecret.Login
open Tamarin.Semantics

abbrev Start (ctx : Context) (u rp idp : V) (before : Rat) :=
  ∃ t, event ctx.ex "UserStartsSession" [u,rp,idp] t ∧ t < before
abbrev Consent (ctx : Context) (u : V) (before : Rat) :=
  ∃ t, event ctx.ex "UserGivesConsent" [u,ctx.rp,ctx.idp] t ∧ t < before ∧
    Start ctx u ctx.rp ctx.idp t
abbrev Account (ctx : Context) (u : V) :=
  ∃ k, ctx.ex.trace.actionOccursAt ⟨"UserID_belongs_To",false,[Q ctx.uid,Q (raw u),Q (raw ctx.idp)]⟩ k
abbrev Done (ctx : Context) (b : V) (before : Rat) :=
  ∃ u, Consent ctx u before ∧ Account ctx u ∧ Browser ctx b u
abbrev Visit (ctx : Context) := ∃ b s t, Done ctx b t ∧ Session ctx b ctx.rp s ∧
  event ctx.ex "RPgetsCode" [ctx.rp,s,ctx.idp] t ∧ t < tick ctx.finish

abbrev auth (u secret : V) := V.pair (lit "IAuthenticate") (.pair u secret)
abbrev notice (tag : String) (idp rp u n : V) := V.pair (lit tag) (.pair idp (.pair rp (.pair u n)))
abbrev ask := notice "pleaseGiveConsent"
abbrev permission := notice "Consent"
abbrev codeReply (idp c : V) := V.pair (lit "AuthResponse")
  (if usesClientSecret then .pair c idp else .pair idp c)
/-- The last request field is either the redirect URI or a pair containing that URI
and the client secret. Both encodings identify the relying party. -/
def redirectField (last : V) := if usesClientSecret then
  match last with | .pair uri _ => uri | _ => last
  else last

abbrev requestField (uri secret : V) := if usesClientSecret then V.pair uri secret else uri

theorem safeCodeReply {ctx idp c} (server : Safe ctx idp) (code : Safe ctx c) :
    Safe ctx (codeReply idp c) := by
  first | exact ⟨True.intro,server,code⟩ | exact ⟨True.intro,code,server⟩

abbrev request (c cl red : V) := V.pair (lit "TokenRequest") (.pair c (.pair cl red))
abbrev token (idp uid cl : V) := V.pair (lit (if usesClientSecret then "idToken" else "id_token"))
  (.pair (.pair (lit "iss") idp) (.pair (.pair (lit "sub") uid) (.pair (lit "aud") cl)))
abbrev answer (idp uid cl sig : V) := V.pair (lit "TokenResponse") (.pair (token idp uid cl) sig)
abbrev redirect (uri m : V) := V.pair (lit "sendTo") (.pair uri m)
abbrev display (m : V) := V.pair (lit "show") m
abbrev Foreign (ctx : Context) (s : V) := ¬ Back ctx ctx.rp ctx.idp s
abbrev Compromised (ctx : Context) (d : V) := ∃ t, event ctx.ex "Is_Compromised" [d] t

theorem consentLater {ctx u t t'} (h : Consent ctx u t) (lt : t ≤ t') : Consent ctx u t' := by
  obtain ⟨a,c,ac,start⟩ := h
  exact ⟨a,c,Std.lt_of_lt_of_le ac lt,start⟩

theorem doneLater {ctx b t t'} (h : Done ctx b t) (lt : t ≤ t') : Done ctx b t' := by
  obtain ⟨u,c,account,br⟩ := h
  exact ⟨u,consentLater c lt,account,br⟩

/-- On the honest RP-to-IdP connection, only the RP can make a token request.
A protected code in such a request has already returned through the consenting browser. -/
inductive Client (ctx : Context) (t : Rat) (s d : V) : V → Prop
  | external {m} : Foreign ctx s → Safe ctx m → Client ctx t s d m
  | authenticate {b u secret} : d = ctx.idp → Session ctx b d s → Client ctx t s d (auth u secret)
  | consent {b u n} : d = ctx.idp → Session ctx b d s → Browser ctx b u → Consent ctx u t →
      Client ctx t s d (permission ctx.idp ctx.rp u n)
  | code {b c} : d = ctx.rp → Session ctx b d s → Done ctx b t → Client ctx t s d (codeReply ctx.idp c)
  | redeem {rp c cl red} : Back ctx rp d s → HasURI ctx (redirectField red) rp → Safe ctx cl → Safe ctx red →
      (Safe ctx c ∨ (target ctx rp d ∧ Visit ctx)) → Client ctx t s d (request c cl red)

inductive Server (ctx : Context) (t : Rat) (d s : V) : V → Prop
  | send {red m} : Safe ctx (redirect red m) → Server ctx t d s (redirect red m)
  | showMsg {m} : Safe ctx (display m) → Server ctx t d s (display m)
  | compromised {m} : Compromised ctx d → Safe ctx m → Server ctx t d s m
  | challenge {b u n} : d = ctx.idp → Session ctx b d s → Server ctx t d s (display (ask ctx.idp ctx.rp u n))
  | code {b red c} : d = ctx.idp → Session ctx b d s → HasURI ctx red ctx.rp → Done ctx b t →
      Server ctx t d s (redirect red (codeReply ctx.idp c))
  | answered {uid cl sig} : Safe ctx (answer d uid cl sig) →
      (d = ctx.idp → uid = v ctx.uid → Back ctx ctx.rp ctx.idp s → Visit ctx) →
      Server ctx t d s (answer d uid cl sig)

inductive Input (ctx : Context) (t : Rat) (u : V) : V → Prop
  | safe {d m} : Safe ctx m → Input ctx t u (redirect d m)
  | authenticate {secret} : Input ctx t u (redirect ctx.idp (auth u secret))
  | consent {n} : Consent ctx u t → Input ctx t u (redirect ctx.idp (permission ctx.idp ctx.rp u n))

inductive Shown (ctx : Context) (d : V) : V → Prop
  | safe {m} : Safe ctx m → Shown ctx d m
  | challenge {u n} : d = ctx.idp → Shown ctx d (ask ctx.idp ctx.rp u n)

variable {ctx : Context} {t t' : Rat} {s d b u m a uri rp idp cl red n uid sig c : V}

theorem perform (h : Input ctx t u (redirect d m)) (br : Browser ctx b u)
    (front : Front ctx b d s) (lt : t ≤ t') : Client ctx t' s d m := by
  have real := realFront br front
  cases h with
  | safe h => exact .external (separateFront front) h
  | authenticate => exact .authenticate rfl real
  | consent c => exact .consent rfl real br (consentLater c lt)

theorem follow {s' : V} (h : Server ctx t a s (redirect uri m))
    (src : Front ctx b a s) (dst : Front ctx b d s') (owner : HasURI ctx uri d)
    (lt : t ≤ t') : Client ctx t' s' d m := by
  cases h with
  | send h | compromised _ h => exact .external (separateFront dst) h.2.2
  | code _ ses toRP done =>
    obtain rfl := onFront ses src
    obtain rfl := sameOwner owner toRP
    obtain ⟨u,cons,acc,br⟩ := done
    exact .code rfl (realFront br dst) ⟨u,consentLater cons lt,acc,br⟩

theorem present (h : Server ctx t d s (display m)) : Shown ctx d m := by
  cases h with
  | showMsg h | compromised _ h => exact .safe h.2
  | challenge e _ => exact .challenge e

theorem clientLeak (h : Client ctx t s d m) (comp : Compromised ctx d) : Safe ctx m := by
  cases h with
  | external _ h => exact h
  | authenticate e _ | consent e _ _ _ => exact (ctx.idpOK (e ▸ comp)).elim
  | code e _ _ => exact (ctx.rpOK (e ▸ comp)).elim
  | redeem _ _ cl red status =>
    rcases status with safe | ⟨⟨_,e⟩,_⟩
    · exact ⟨True.intro,safe,cl,red⟩
    · exact (ctx.idpOK (e ▸ comp)).elim

theorem serverLeak {client} (h : Server ctx t d s m) (back : Back ctx client d s) : Safe ctx m := by
  cases h with
  | send h | showMsg h | compromised _ h | answered h _ => exact h
  | challenge _ ses | code _ ses _ _ => exact (separateTLS ses back).elim

theorem authOrigin {secret} (h : Client ctx t s ctx.idp (auth u secret)) (hidden : ¬ Safe ctx secret) :
    ∃ b, Session ctx b ctx.idp s := by
  cases h with
  | external _ safe => exact (hidden safe.2.2).elim
  | authenticate _ ses => exact ⟨_,ses⟩

theorem prompted (h : Shown ctx idp (ask idp rp u n)) : Safe ctx n ∨ target ctx rp idp := by
  cases h with
  | safe h => exact .inl h.2.2.2.2
  | challenge _ => exact .inr ⟨rfl,rfl⟩

theorem permitted (h : Client ctx t s ctx.idp (permission ctx.idp ctx.rp u n))
    (secret : ¬ Safe ctx n) (acc : Account ctx u) : ∃ b, Session ctx b ctx.idp s ∧ Done ctx b t := by
  cases h with
  | external _ h => exact (secret h.2.2.2.2).elim
  | consent _ ses br given => exact ⟨_,ses,u,given,acc,br⟩

theorem codeOrigin (h : Client ctx t s rp (codeReply idp c)) :
    Safe ctx c ∨ (target ctx rp idp ∧ ∃ b, Session ctx b ctx.rp s ∧ Done ctx b t) := by
  cases h with
  | external _ h => first | exact .inl h.2.2 | exact .inl h.2.1
  | code e ses done => exact .inr ⟨⟨e,rfl⟩,_,e ▸ ses,done⟩

theorem redeemed (h : Client ctx t s ctx.idp (request c cl red)) (back : Back ctx ctx.rp ctx.idp s)
    (binding : HasURI ctx (redirectField red) rp) (secret : target ctx rp ctx.idp → ¬ Safe ctx c) : Visit ctx := by
  cases h with
  | external other _ => exact (other back).elim
  | redeem src owner _ _ status =>
    have e := (sameBack src back).1
    have matching := (sameOwner binding owner).trans e
    rcases status with safe | ⟨_,visit⟩
    · exact (secret ⟨matching,rfl⟩ safe).elim
    · exact visit

theorem accepted (h : Server ctx t ctx.idp s (answer ctx.idp (v ctx.uid) cl sig))
    (back : Back ctx ctx.rp ctx.idp s) : Visit ctx := by
  cases h with
  | compromised bad _ => exact (ctx.idpOK bad).elim
  | answered _ visit => exact visit rfl rfl back

end OIDC_CodeFlow_no_ClientSecret.Login
