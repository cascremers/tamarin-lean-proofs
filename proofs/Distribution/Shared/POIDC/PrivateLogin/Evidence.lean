import Distribution.Shared.POIDC.PrivateLogin.Verification

namespace POIDC.Login
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Account (ctx : Context) (uid u d : V) := ∃ k, event ctx.ex "UserID_belongs_To" [uid,u,d] k
abbrev Browser (ctx : Context) (b u : V) := ∃ t, event ctx.ex "BrowserUser" [b,u] t
abbrev Start (ctx : Context) (u rp d : V) (before : Nat) :=
  ∃ t, event ctx.ex "UserStartsSession" [u,rp,d] t ∧ t < tick before
abbrev Consent (ctx : Context) (u rp d : V) :=
  ∃ t, event ctx.ex "UserGivesConsent" [u,rp,d] t ∧ t < tick ctx.finish ∧
    ∃ a, event ctx.ex "UserStartsSession" [u,rp,d] a ∧ a < t
abbrev Done (ctx : Context) (b : V) :=
  ∃ u, Consent ctx u ctx.rp ctx.idp ∧ Account ctx ctx.uid u ctx.idp ∧ Browser ctx b u

def AdversarySession (ctx : Context) (s : V) := ∃ i σ, Fired ctx.ex i R[7] σ ∧ s = F σ "browser_ID_TLS"

theorem separateTLS {ctx b d s} (real : Session ctx b d s) (adv : AdversarySession ctx s) : False := by
  obtain ⟨i,σ,f,_,_,x⟩ := real
  obtain ⟨j,τ,g,y⟩ := adv
  have eq := congrArg raw (x.symm.trans y)
  rw [rawF f,rawF g] at eq
  have same := sameFr ctx.valid f g (Q (fresh σ "browser_ID_TLS")) (.tail _ (.head _))
    (by rw [eq]; exact .tail _ (.tail _ (.head _)))
  have tags := congrArg (fun r : GroundRuleInstance FV PV E => r.actions.length) (sameStep f g same)
  exact (by decide : (2 : Nat) ≠ 1) tags

abbrev enter (d m : V) := V.pair (lit "userAction") (.pair d m)
abbrev given (rp d : V) := V.pair (lit "consentGiven") (.pair rp d)
abbrev auth (uid cred aud : V) := V.pair (.pair (lit "userAuthenticate") (.pair uid cred)) (.pair (lit "maskedAuthRequest") aud)
abbrev response (m sig n : V) := V.pair (lit "AuthResponse") (.pair m (.pair sig n))
abbrev deliver (m sig : V) := V.pair (lit "sendToRedirectURIFromBinding") (.pair m sig)
abbrev offer (bind sig n d : V) := V.pair (lit "authRequestForBrowser")
  (.pair (.pair (lit "client_id_binding") bind) (.pair (.pair (lit "binding_sig") sig)
    (.pair (.pair (lit "rp_nonce") n) (.pair (lit "IdP") d))))

inductive Input (ctx : Context) (u : V) : V → Prop
  | action {d m} : Safe ctx m → Input ctx u (enter d m)
  | consent {rp d} : Consent ctx u rp d → Input ctx u (given rp d)

inductive Client (ctx : Context) (s d : V) : V → Prop
  | safe {m} : Safe ctx m → Client ctx s d m
  | authentication {b cred aud} : d = ctx.idp → Session ctx b d s → Safe ctx aud →
      (TargetMask ctx aud → Done ctx b) → Client ctx s d (auth ctx.uid cred aud)
  | accepted {b m sig n} : d = ctx.rp → Session ctx b d s → Done ctx b → Client ctx s d (response m sig n)

inductive Server (ctx : Context) (d s : V) : V → Prop
  | safe {m} : Safe ctx m → Server ctx d s m
  | delivery {b fields aud sig} : d = ctx.idp → Session ctx b d s → Done ctx b → TailOf fields aud → TargetMask ctx aud →
      Server ctx d s (deliver (token ctx.idp ctx.uid fields) sig)

abbrev Credential (ctx : Context) (u d cred uid : V) :=
  (Safe ctx cred ↔ ¬ (d = ctx.idp ∧ uid = ctx.uid)) ∧ Account ctx uid u d

abbrev CheckedBinding (ctx : Context) (d m : V) :=
  ∀ rp cl red, m = binding rp cl red → d = ctx.idp → Registration ctx rp ctx.idp cl red

abbrev BoundMask (ctx : Context) (d m aud : V) :=
  ∀ rp cl red, m = binding rp cl red → d = ctx.idp → TargetMask ctx aud → HasURI ctx red ctx.rp

theorem maskClient {ctx cl n u} (t : TargetMask ctx (mask cl n u)) : TargetClient ctx cl := by
  obtain ⟨c,_,_,e,reg⟩ := t
  exact maskOwner e ▸ reg

theorem registeredTarget {ctx rp d cl red n u} (checked : CheckedBinding ctx d (binding rp cl red))
    (de : d = ctx.idp) (t : TargetMask ctx (mask cl n u)) : rp = ctx.rp := by
  obtain ⟨_,reg⟩ := maskClient t
  exact sameClient (checked _ _ _ rfl de) reg

theorem bound {ctx rp d cl red n u} (checked : CheckedBinding ctx d (binding rp cl red)) :
    BoundMask ctx d (binding rp cl red) (mask cl n u) := by
  rintro _ _ _ eq de target
  cases eq
  exact registeredTarget checked de target ▸ registeredOwner (checked _ _ _ rfl de)

theorem authenticate {ctx b s d u uid cred rp cl red n un}
    (input : Input ctx u (given rp d)) (user : Browser ctx b u) (ses : Session ctx b d s)
    (account : Credential ctx u d cred uid) (checked : CheckedBinding ctx d (binding rp cl red))
    (uidOk : Safe ctx uid) (audOk : Safe ctx (mask cl n un)) :
    Client ctx s d (auth uid cred (mask cl n un)) := by
  by_cases h : d = ctx.idp ∧ uid = ctx.uid
  · rw [h.2]
    apply Client.authentication h.1 ses audOk
    intro target
    have e := registeredTarget checked h.1 target
    cases input with
    | consent given => exact ⟨u,e ▸ h.1 ▸ given,h.2 ▸ h.1 ▸ account.2,user⟩
  · exact .safe ⟨⟨True.intro,uidOk,account.1.mpr h⟩,True.intro,audOk⟩

theorem allowedOffer {ctx s d bind sig n idp} (h : Server ctx d s (offer bind sig n idp)) :
    Safe ctx bind ∧ Safe ctx sig ∧ Safe ctx n := by
  cases h with
  | safe ok => exact ⟨ok.2.1.2,ok.2.2.1.2,ok.2.2.2.1.2⟩

theorem checked {ctx s d bind sig n idp r k} (h : Server ctx d s (offer bind sig n idp))
    (eq : sig = .signed bind r k) (origin : KeyOrigin ctx idp k) : CheckedBinding ctx idp bind := by
  have ok := (allowedOffer h).2.1
  rw [eq] at ok
  intro rp cl red e de
  exact (ok.2.2 (de ▸ origin)).1 rp cl red e

theorem issue {ctx s d uid cred aud fields u k} (request : Client ctx s d (auth uid cred aud))
    (account : Credential ctx u d cred uid) (shape : TailOf fields aud)
    (fieldsOk : Safe ctx aud → Safe ctx fields) (dOk : Safe ctx d) (uidOk : Safe ctx uid) :
    Server ctx d s (deliver (token d uid fields) (.signed (token d uid fields) (lit "0") k)) := by
  have audOk : Safe ctx aud := by
    cases request with
    | safe ok => exact ok.2.2
    | authentication _ _ ok _ => exact ok
  have tok : Safe ctx (token d uid fields) := ⟨True.intro,⟨True.intro,dOk⟩,⟨True.intro,uidOk⟩,fieldsOk audOk⟩
  by_cases target : TargetToken ctx (token d uid fields)
  · obtain ⟨_,other,eq,otherShape,maskOk⟩ := target
    obtain ⟨de,ue,fe⟩ : d = ctx.idp ∧ uid = ctx.uid ∧ fields = _ :=
      ⟨(V.pair.inj (V.pair.inj (V.pair.inj eq).2).1).2,
       (V.pair.inj (V.pair.inj (V.pair.inj (V.pair.inj eq).2).2).1).2,
       (V.pair.inj (V.pair.inj (V.pair.inj eq).2).2).2⟩
    have targetMask := sameAudience (fe ▸ shape) otherShape ▸ maskOk
    have secret := fun safe => account.1.mp safe ⟨de,ue⟩
    cases request with
    | safe ok => exact (secret ok.1.2.2).elim
    | authentication _ ses _ done =>
      rw [de] at *
      exact .delivery rfl ses (done targetMask) shape targetMask
  · apply Server.safe
    refine ⟨True.intro,tok,tok,True.intro,fun _ => ⟨?_,target⟩⟩
    intro _ _ _ e
    exact (by decide +kernel : "private_id_token".toUTF8 ≠ "client_id_binding".toUTF8) (V.name.inj (V.pair.inj e).1) |>.elim

theorem forward {ctx d s b rp rs red cl owner iss uid fields aud sig n}
    (packet : Server ctx d s (deliver (token iss uid fields) sig)) (src : Session ctx b d s)
    (dst : Session ctx b rp rs) (uri : HasURI ctx red rp) (shape : TailOf fields aud)
    (bound : BoundMask ctx d (binding owner cl red) aud) (ok : Safe ctx n) :
    Client ctx rs rp (response (token iss uid fields) sig n) := by
  cases packet with
  | safe h => exact .safe ⟨True.intro,h.2.1,h.2.2,ok⟩
  | delivery e ses done field maskOk =>
    have er := sameOwner uri (bound _ _ _ rfl e (sameAudience field shape ▸ maskOk))
    exact .accepted er dst (sameBrowser ses src ▸ done)

theorem finalDelivery {ctx s d m sig n} (packet : Client ctx s d (response m sig n)) (secret : ¬ Safe ctx sig) :
    ∃ b, Session ctx b d s ∧ Done ctx b := by
  cases packet with
  | safe ok => exact (secret ok.2.2.1).elim
  | accepted _ ses done => exact ⟨_,ses,done⟩

theorem registerSignature {ctx rp d cl red k} (reg : Registration ctx rp d cl red)
    (origin : KeyOrigin ctx d k) (ok : Safe ctx (binding rp cl red)) :
    Safe ctx (.signed (binding rp cl red) (lit "0") k) := by
  refine ⟨ok,True.intro,fun key => ⟨?_,?_⟩⟩
  · intro _ _ _ eq
    cases eq
    exact keyDomain origin key ▸ reg
  · rintro ⟨_,_,eq,_⟩
    exact (by decide +kernel : "client_id_binding".toUTF8 ≠ "private_id_token".toUTF8) (V.name.inj (V.pair.inj eq).1)

theorem perform {ctx u d m s} (h : Input ctx u (enter d m)) : Client ctx s d m := by
  cases h with
  | action ok => exact .safe ok

theorem redirect {ctx d s uri m rs dest}
    (h : Server ctx d s (.pair (lit "redirectToURI") (.pair uri m))) : Client ctx rs dest m := by
  cases h with
  | safe ok => exact .safe ok.2.2

theorem leak {ctx d s m} (h : Client ctx s d m) (comp : ∃ t, event ctx.ex "Is_Compromised" [d] t) : Safe ctx m := by
  cases h with
  | safe ok => exact ok
  | authentication e _ _ _ => exact (ctx.idpOK (e ▸ comp)).elim
  | accepted e _ _ => exact (ctx.rpOK (e ▸ comp)).elim

theorem adversaryReceives {ctx d s m} (h : Server ctx d s m) (adv : AdversarySession ctx s) : Safe ctx m := by
  cases h with
  | safe ok => exact ok
  | delivery _ ses _ _ _ => exact (separateTLS ses adv).elim

end POIDC.Login
