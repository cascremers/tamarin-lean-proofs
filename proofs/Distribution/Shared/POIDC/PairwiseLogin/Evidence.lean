import Distribution.Shared.POIDC.PairwiseLogin.Setup

namespace Pairwise_POIDC_H.Login
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Account (ctx : Context) (uid u d : V) := ∃ k, ctx.ex.trace.actionOccursAt ⟨"UserID_belongs_To",false,[Q (message uid),Q (raw u),Q (raw d)]⟩ k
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
abbrev auth (uid cred sub aud : V) := V.pair (.pair (lit "userAuthenticate") (.pair uid cred)) (.pair (lit "maskedAuthRequest") (.pair sub (.pair aud (.proof sub))))
abbrev response (m sig n : V) := V.pair (lit "AuthResponse") (.pair m (.pair sig n))
abbrev deliver (m sig : V) := V.pair (lit "sendToRedirectURIFromBinding") (.pair m sig)
abbrev offer (bind sig n d : V) := V.pair (lit "authRequestForBrowser")
  (.pair (.pair (lit "client_id_binding") bind) (.pair (.pair (lit "binding_sig") sig)
    (.pair (.pair (lit "nonce") n) (.pair (lit "IdP") d))))

inductive Input (ctx : Context) (u : V) : V → Prop
  | action {d m} : Safe ctx m → Input ctx u (enter d m)
  | consent {rp d} : Consent ctx u rp d → Input ctx u (given rp d)

inductive Client (ctx : Context) (s d : V) : V → Prop
  | safe {m} : Safe ctx m → Client ctx s d m
  | authentication {b cred sub aud} : d = ctx.idp → Session ctx b d s → Safe ctx sub → Safe ctx aud →
      (TargetMask ctx aud → Done ctx b) → Client ctx s d (auth ctx.uid cred sub aud)
  | accepted {b m sig n} : d = ctx.rp → Session ctx b d s → Done ctx b → Client ctx s d (response m sig n)

inductive Server (ctx : Context) (d s : V) : V → Prop
  | safe {m} : Safe ctx m → Server ctx d s m
  | delivery {b fields aud sub sig} : d = ctx.idp → Session ctx b d s → Done ctx b → TailOf fields aud → TargetMask ctx aud →
      Server ctx d s (deliver (token ctx.idp sub fields) sig)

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

theorem authenticate {ctx b s d u uid cred sub rp cl red n un}
    (input : Input ctx u (given rp d)) (user : Browser ctx b u) (ses : Session ctx b d s)
    (account : Credential ctx u d cred uid) (checked : CheckedBinding ctx d (binding rp cl red))
    (uidOk : Safe ctx uid) (subOk : Safe ctx sub) (audOk : Safe ctx (mask cl n un)) :
    Client ctx s d (auth uid cred sub (mask cl n un)) := by
  by_cases h : d = ctx.idp ∧ uid = ctx.uid
  · rw [h.2]
    apply Client.authentication h.1 ses subOk audOk
    intro target
    have e := registeredTarget checked h.1 target
    cases input with
    | consent given => exact ⟨u,e ▸ h.1 ▸ given,h.2 ▸ h.1 ▸ account.2,user⟩
  · exact .safe ⟨⟨True.intro,uidOk,account.1.mpr h⟩,True.intro,subOk,audOk,subOk⟩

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

theorem checkSafe {ctx : Context} (p d : V) : Safe ctx (checkSubject p d) := by
  classical
  unfold checkSubject
  split <;> exact True.intro

theorem messageP {ex i r σ} (f : Fired ex i r σ) (x : String) : message (P σ x) = pub σ x := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  rfl

theorem subjectOwner {a c n u cl r : V} (h : maskedSubject a c n = maskedSubject u cl r) : a = u :=
  (V.pair.inj (V.digest.inj (V.pair.inj (V.digest.inj h)).1)).1

/-- The IdP logs the zero-knowledge verification as an Eq action. Equality in the
trace restriction binds the masked subject to the identifier of the credential. -/
theorem certifiedAt {ctx : Context} {i σ} (f : Fired ctx.ex i R[22] σ) :
    certified (.proof (v (msg σ "masked_pairwise_sub"))) (P σ "userID") := by
  let a := R[22].actions[0].args[0]
  let b := R[22].actions[0].args[1]
  have ok := ctx.adm.2 deep.restrictions[4] (List.getElem_mem ..) ctx.θ ctx.ht
    (a.inst σ) (deep.built_term (by intro h; contradiction) f.sorted a (by decide +kernel))
    (b.inst σ) (deep.built_term (by intro h; contradiction) f.sorted b (by decide +kernel))
    (tick i) ((f.firingAt ctx.valid).action R[22].actions[0] (.head _))
  exact subjectOfCheck (model.sound respects ok)

theorem issue {ctx s d uid cred sub aud fields u k} (request : Client ctx s d (auth uid cred sub aud))
    (account : Credential ctx u d cred uid) (cert : certified (.proof sub) uid) (shape : TailOf fields aud)
    (fieldsOk : Safe ctx aud → Safe ctx fields) (dOk : Safe ctx d) :
    Server ctx d s (deliver (token d sub fields) (.signed (token d sub fields) (lit "0") k)) := by
  have observed : Safe ctx sub ∧ Safe ctx aud := by
    cases request with
    | safe ok => exact ⟨ok.2.2.1,ok.2.2.2.1⟩
    | authentication _ _ subOk audOk _ => exact ⟨subOk,audOk⟩
  have tok : Safe ctx (token d sub fields) := ⟨True.intro,⟨True.intro,dOk⟩,⟨True.intro,observed.1⟩,fieldsOk observed.2⟩
  by_cases target : TargetToken ctx (token d sub fields)
  · obtain ⟨_,_,_,eq,⟨c,n,masked⟩,otherShape,maskOk⟩ := target
    have de := (V.pair.inj (V.pair.inj (V.pair.inj eq).2).1).2
    have se := (V.pair.inj (V.pair.inj (V.pair.inj (V.pair.inj eq).2).2).1).2
    have fe := (V.pair.inj (V.pair.inj (V.pair.inj eq).2).2).2
    obtain ⟨cl,r,proof⟩ := cert
    have ue := subjectOwner ((V.proof.inj proof).symm.trans (se.trans masked))
    have targetMask := sameAudience (fe ▸ shape) otherShape ▸ maskOk
    have secret := fun safe => account.1.mp safe ⟨de,ue⟩
    cases request with
    | safe ok => exact (secret ok.1.2.2).elim
    | authentication _ ses _ _ done =>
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
  · rintro ⟨_,_,_,eq,_⟩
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
  | authentication e _ _ _ _ => exact (ctx.idpOK (e ▸ comp)).elim
  | accepted e _ _ => exact (ctx.rpOK (e ▸ comp)).elim

theorem adversaryReceives {ctx d s m} (h : Server ctx d s m) (adv : AdversarySession ctx s) : Safe ctx m := by
  cases h with
  | safe ok => exact ok
  | delivery _ ses _ _ _ => exact (separateTLS ses adv).elim

end Pairwise_POIDC_H.Login
