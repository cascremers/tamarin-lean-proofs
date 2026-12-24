-- Implicit-flow proof specialised to the rules and formula of this theory.
import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.ReplayModel
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
open Tamarin.Semantics
namespace OIDC_Implicit.Login
abbrev R := deep.protocolAndDeductionRules
abbrev E := deep.sig.equations
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Retain pair structure and the three private signature projections.
-- The two sorts of atoms remain distinct even modulo the equations.
inductive V where
  | name (p : PV)
  | nonce (x : FV)
  | pair (x y : V)
  | signed (m r k : V)
  | other

def observe (f : FunctionSymbolName) (xs : List V) : V :=
  match f.text,xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sign_u", [m,r,k] => .signed m r k
  | "mangle", [.signed m _ k,r] => .signed m r k
  | "e1", [.signed x _ _] | "e2", [.signed _ x _] | "e3", [.signed _ _ x] => x
  | _, _ => .other

def model : EquationModel FV PV V := ⟨V.nonce,V.name,observe⟩

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

noncomputable abbrev view := model.onClass respects
abbrev lit (x : String) := V.name x.toUTF8
noncomputable abbrev v (m : M) := view (Q m)
abbrev pub (σ : GS) (x : String) := σ ⟨x,.pub⟩
abbrev fresh (σ : GS) (x : String) := σ ⟨x,.fresh⟩
abbrev msg (σ : GS) (x : String) := σ ⟨x,.msg⟩
noncomputable abbrev P (σ : GS) (x : String) := v (pub σ x)
noncomputable abbrev F (σ : GS) (x : String) := v (fresh σ x)
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)

def raw : V → M
  | .name p => .pub p
  | .nonce n => .fresh n
  | _ => .pub "other".toUTF8

theorem built (x : V) : (raw x).Built deep.sig := by
  cases x <;> first | exact .pub _ | exact .fresh _

abbrev event (ex : Exe) (name : String) (xs : List V) (t : Rat) :=
  ex.trace.actionOccursAt ⟨name,false,xs.map (fun x => Q (raw x))⟩ t

abbrev Fired (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ
variable {ex : Exe} {i : Nat} {r : Rule} {σ : GS}

theorem rawP (f : Fired ex i r σ) (x : String) : raw (P σ x) = pub σ x := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  rfl

theorem rawF (f : Fired ex i r σ) (x : String) : raw (F σ x) = fresh σ x := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.fresh⟩
  unfold F fresh
  rw [h]
  rfl

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  ht : θ.RespectsSorts deep.sig
  rp : V
  idp : V
  finish : Nat
  rpOK : ¬ ∃ t, event ex "Is_Compromised" [rp] t
  idpOK : ¬ ∃ t, event ex "Is_Compromised" [idp] t

-- Protect the RP request nonce and the associated consent challenges for
-- the two honest endpoints. This permits compromise of unrelated servers.
def target (ctx : Context) (rp idp : V) := rp = ctx.rp ∧ idp = ctx.idp

noncomputable def marked (ctx : Context) (g : GroundRuleInstance FV PV E) : Prop :=
  match g.conclusions[1]? with
  | some (Fact.mk "St_RP_1" _ (rp::idp::_)) | some (Fact.mk "St_IdP_2" _ (idp::rp::_)) =>
      target ctx (view rp) (view idp)
  | _ => False

def hidden (ctx : Context) (x : C) := ∃ i, ∃ hi : i < ctx.ex.seq.length,
  ⟨"Fr",false,[x]⟩ ∈ ctx.ex.seq[i].1.premises ∧ marked ctx ctx.ex.seq[i].1

def Safe (ctx : Context) : V → Prop
  | .name _ | .other => True
  | .nonce n => ¬ hidden ctx (Q (.fresh n))
  | .pair a b => Safe ctx a ∧ Safe ctx b
  | .signed m r k => Safe ctx m ∧ Safe ctx r ∧ Safe ctx k

variable {ctx : Context}

theorem publicSafe (ctx : Context) (f : Fired ex i r σ) (x : String) : Safe ctx (P σ x) := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  exact True.intro

theorem projections {a : V} (h : Safe ctx a) :
    Safe ctx (observe "fst" [a]) ∧ Safe ctx (observe "snd" [a]) := by
  cases a <;> first | exact h | exact ⟨True.intro,True.intro⟩

theorem mangle {a b : V} (ha : Safe ctx a) (hb : Safe ctx b) :
    Safe ctx (observe "mangle" [a,b]) := by
  cases a <;> try exact True.intro
  exact ⟨ha.1,hb,ha.2.2⟩

theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem sameStep {j s τ} (f : Fired ex i r σ) (g : Fired ex j s τ)
    (same : i = j) : r.inst E σ = s.inst E τ := by
  subst j
  exact f.same.symm.trans g.same

theorem sameFr (valid : Valid ex) {j s τ} (f : Fired ex i r σ) (g : Fired ex j s τ)
    (x : C) (a : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises)
    (b : ⟨"Fr",false,[x]⟩ ∈ (s.inst E τ).premises) : i = j :=
  ex.fresh_consumers_unique valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
    f.within g.within (f.same ▸ a) (g.same ▸ b)


theorem allocation (ctx : Context) (f : Fired ctx.ex i r σ) (x : String)
    (fr : ⟨"Fr",false,[Q (fresh σ x)]⟩ ∈ (r.inst E σ).premises) :
    Safe ctx (F σ x) ↔ ¬ marked ctx (r.inst E σ) := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.fresh⟩
  have eq : Safe ctx (F σ x) = (¬ hidden ctx (Q (fresh σ x))) := by
    unfold F fresh
    rw [h]
    rfl
  rw [eq]
  apply not_congr
  constructor
  · rintro ⟨j,hj,mem,protectedAt⟩
    have same := ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) _ f.within hj (f.same ▸ fr) mem
    subst j
    rw [f.same] at protectedAt
    exact protectedAt
  · intro hm
    exact ⟨i,f.within, f.same ▸ fr, f.same ▸ hm⟩

abbrev Own (ctx : Context) (uri server : V) :=
  ∃ t, event ctx.ex "UriBelongsTo" [uri,server] t

theorem uniqueURI {uri x y : V} (a : Own ctx uri x) (b : Own ctx uri y)
    (vx : v (raw x) = x) (vy : v (raw y) = y) : x = y := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  have eq := ctx.adm.2 deep.restrictions[1] (List.getElem_mem ..) ctx.θ ctx.ht
    _ (built uri) _ (built x) _ (built y) i j ⟨hi,hj⟩
  exact vx.symm.trans ((congrArg view (Msg.cls_eq_iff.mpr eq)).trans vy)

abbrev HasURI (ctx : Context) (uri server : V) :=
  Own ctx uri server ∧ v (raw server) = server

theorem sameOwner {uri x y : V} (a : HasURI ctx uri x) (b : HasURI ctx uri y) : x = y :=
  uniqueURI a.1 b.1 a.2 b.2

-- A browser session is identified by its single fresh TLS allocation.
def Session (ctx : Context) (b d s : V) := ∃ j τ, Fired ctx.ex j R[2] τ ∧
  b = F τ "browserID" ∧ d = P τ "Server" ∧ s = F τ "browser_ID_TLS"

theorem sameBrowser {a b d s : V} (x : Session ctx a d s) (y : Session ctx b d s) :
    a = b := by
  obtain ⟨i,σ,f,rfl,_,left⟩ := x
  obtain ⟨j,τ,g,rfl,_,right⟩ := y
  have eq := congrArg raw (left.symm.trans right)
  rw [rawF f, rawF g] at eq
  have same := sameFr ctx.valid f g (Q (fresh σ "browser_ID_TLS"))
    (.tail _ (.head _)) (by rw [eq]; exact .tail _ (.head _))
  have e : Q (fresh σ "browserID") = Q (fresh τ "browserID") :=
    congrArg (fun r : GroundRuleInstance FV PV E =>
      (r.actions.head?.map Fact.args).getD [] |>.getD 0 (Q (.pub "0".toUTF8))) (sameStep f g same)
  exact congrArg view e

theorem sessionEvent {b d s : V} (x : Session ctx b d s) :
    ∃ t, event ctx.ex "BrowserServerSession" [b,d,s] t := by
  obtain ⟨j,τ,g,rfl,rfl,rfl⟩ := x
  refine ⟨tick j,?_⟩
  simp only [event,List.map_cons,List.map_nil,rawF g,rawP g]
  exact (g.firingAt ctx.valid).action R[2].actions[1] (.tail _ (.head _))

end OIDC_Implicit.Login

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

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def state (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name, f.args.map view with
  | "K", [x] | "In", [x] | "Out", [x] | "Pk", [_,x] | "Ltk", [_,x] => Safe ctx x
  | "AdversaryAction", _ => False
  | "User_registration_at_IdP", [u,d,x,uid] => Safe ctx x ∧ Account ctx uid u d
  | "St_Browser_Init", [b,u] => Browser ctx b u
  | "St_Browser_Session", [b,d,s] => Session ctx b d s
  | "St_IdP_Init", [d,a] => HasURI ctx a d
  | "St_RP_Registered", [rp,d,_,red,a] => HasURI ctx red rp ∧ HasURI ctx a d
  | "Uri_belongs_to", [a,d] => HasURI ctx a d
  | "St_User_1", [u,_,d,rp] | "St_User_2", [u,_,d,rp,_] => Start ctx u rp d i
  | "Client_to_Server_TLS", [s,d,m] => Client ctx s d m
  | "Server_to_Client_TLS", [d,s,m] => Server ctx d s m
  | "User_InputTo_Browser", [u,_,m] => Input ctx u m
  | "Browser_Shows_User", [_,_,d,m] => Shown ctx d m
  | "St_RP_1", [rp,d,_,_,_,n] => Safe ctx n ↔ ¬ target ctx rp d
  | "St_IdP_1", [d,rp,_,_,red,_,n] => (Safe ctx n ∨ target ctx rp d) ∧ HasURI ctx red rp
  | "St_IdP_2", [d,rp,_,_,red,_,n,u,_,uid,c] =>
    (Safe ctx n ∨ target ctx rp d) ∧ HasURI ctx red rp ∧
    (Safe ctx c ↔ ¬ target ctx rp d) ∧ Account ctx uid u d
  | _, _ => True

theorem later {i j : Nat} (h : i < j) : tick i < tick j := by
  unfold tick
  exact_mod_cast Nat.succ_lt_succ h

theorem step (ctx : Context) {i j : Nat} {r : Rule} {σ : GS} (f : Fired ctx.ex i r σ)
    (hi : i < ctx.finish) (hr : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, state ctx i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (ij : i < j) : state ctx j (c.inst E σ) := by
  change r ∈ [R[0],
    R[1],
    R[2],
    R[3],
    R[4],
    R[5],
    R[6],
    R[7],
    R[8],
    R[9],
    R[10],
    R[11],
    R[12],
    R[13],
    R[14],
    R[15],
    R[16],
    R[17],
    R[18],
    R[19],
    R[20],
    R[21],
    R[22],
    R[23],
    R[24],
    R[25],
    R[26],
    R[27],
    R[28],
    R[29],
    R[30],
    R[31],
    R[32],
    R[33],
    R[34],
    R[35],
    R[36],
    freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hc).elim
    | obtain rfl | hc := List.mem_cons.mp hc
    | exact True.intro
  · have a : Safe ctx (.pair (v (msg σ "sk1")) (v (msg σ "r1"))) := pre _ (.head _)
    have b : Safe ctx (.signed (v (msg σ "m")) (v (msg σ "r2")) (v (msg σ "sk2"))) := pre _ (.tail _ (.head _))
    exact ⟨b.1,a.2,a.1⟩
  · exact pre _ (.head _)
  · exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · exact Client.safe (pre _ (.tail _ (.head _)))
  · exact False.elim (pre _ (.tail _ (.tail _ (.head _))))
  · exact perform (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _))))
  · exact follow (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact present (pre _ (.head _))
  · exact pre _ (.tail _ (.head _))
  · refine leak (s := F σ "browser_ID_TLS") (d := P σ "Server") (pre _ (.head _)) ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[10].actions[2] (.tail _ (.tail _ (.head _)))
  · exact Server.safe (pre _ (.tail _ (.head _)))
  · change Browser ctx (F σ "browserID") (P σ "User")
    refine ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f,rawF f]
    exact (f.firingAt ctx.valid).action R[12].actions[1] (.tail _ (.head _))
  · refine ⟨(allocation ctx f "userSecret" (.head _)).mpr (fun h => h),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "User",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[13].actions[1] (.tail _ (.head _))
  · refine ⟨(allocation ctx f "userSecretAdv" (.head _)).mpr (fun h => h),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "Adversary",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[14].actions[0] (.head _)
  · exact (allocation ctx f "userSecretAdv" (.head _)).mpr (fun h => h)
  · change HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  · change HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  · exact (allocation ctx f "ltk" (.head _)).mpr (fun h => h)
  · refine ⟨?_,pre _ (.head _)⟩
    change HasURI ctx (P σ "redirect_uri_RP") (P σ "RP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[16].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
  · change HasURI ctx (P σ "redirect_uri_RP") (P σ "RP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[16].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
  · change Start ctx (P σ "User") (P σ "RP") (P σ "IdP") j
    refine ⟨tick i,?_,later ij⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[17].actions[1] (.tail _ (.head _))
  · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP"⟩
  · have owns : HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") ∧
        HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP") := pre _ (.tail _ (.tail _ (.head _)))
    by_cases h : target ctx (P σ "RP") (P σ "IdP")
    · exact Server.request (h.2 ▸ owns.2) (h.1 ▸ owns.1)
    · exact Server.safe ⟨True.intro,publicSafe ctx f "authEP_uri_IdP",True.intro,
        publicSafe ctx f "client_id",publicSafe ctx f "redirect_uri_RP",publicSafe ctx f "authEP_uri_IdP",
        (allocation ctx f "nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr h⟩
  · exact allocation ctx f "nonce" (.tail _ (.tail _ (.tail _ (.head _))))
  · have owns := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨requested (s := F σ "browser_ID_TLS") (pre _ (.head _)) owns.1,owns.1⟩
  · exact Server.safe ⟨True.intro,True.intro,publicSafe ctx f "IdP"⟩
  · have acc := pre _ (.tail _ (.tail _ (.head _)))
    exact Input.safe ⟨True.intro,publicSafe ctx f "User",acc.1⟩
  · obtain ⟨t,started,lt⟩ := pre _ (.tail _ (.head _))
    exact ⟨t,started,Std.lt_trans lt (later ij)⟩
  · by_cases h : target ctx (P σ "RP") (P σ "IdP")
    · have h' : Server ctx (P σ "IdP") (F σ "browser_ID_TLS")
          (display (ask (P σ "IdP") (P σ "RP") (P σ "User") (F σ "consent_nonce"))) := by
        rw [h.1,h.2]
        exact .challenge rfl
      exact h'
    · exact Server.safe ⟨True.intro,True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",
        publicSafe ctx f "User",(allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr h⟩
  · have prev := pre _ (.tail _ (.head _))
    have user := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨prev.1,prev.2,allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _)))),user.2⟩
  · have question : Shown ctx (P σ "IdP")
        (ask (P σ "IdP") (P σ "RP") (P σ "User") (v (msg σ "consent_nonce"))) := pre _ (.head _)
    rcases prompted question with unprotected | ⟨rp,idp⟩
    · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",
        publicSafe ctx f "User",unprotected⟩
    · change Input ctx (P σ "User") (enter (P σ "IdP") (permission (P σ "IdP") (P σ "RP")
        (P σ "User") (v (msg σ "consent_nonce"))))
      rw [rp,idp]
      refine .consent ⟨tick i,?_,later hi,?_⟩
      · rw [← rp,← idp]
        simp only [event,List.map_cons,List.map_nil,rawP f]
        exact (f.firingAt ctx.valid).action R[22].actions[0] (.head _)
      · rw [← rp,← idp]
        exact pre _ (.tail _ (.head _))
  · have prev : (Safe ctx (v (msg σ "nonce")) ∨ target ctx (P σ "RP") (P σ "IdP")) ∧
        HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") ∧
        (Safe ctx (F σ "consent_nonce") ↔ ¬ target ctx (P σ "RP") (P σ "IdP")) ∧
        Account ctx (P σ "userID") (P σ "User") (P σ "IdP") := pre _ (.tail _ (.head _))
    rcases prev.1 with unprotected | h
    · have tok : Safe ctx (token (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce"))) :=
        ⟨True.intro,⟨True.intro,publicSafe ctx f "IdP"⟩,⟨True.intro,publicSafe ctx f "userID"⟩,
          ⟨True.intro,publicSafe ctx f "client_id"⟩,True.intro,unprotected⟩
      exact Server.safe ⟨True.intro,publicSafe ctx f "redirect_uri_RP",True.intro,tok,tok,True.intro,pre _ (.tail _ (.tail _ (.head _)))⟩
    · have delivered : Client ctx (F σ "browser_ID_TLS") ctx.idp
          (permission ctx.idp ctx.rp (P σ "User") (F σ "consent_nonce")) := by
        rw [← h.1,← h.2]
        exact pre _ (.head _)
      obtain ⟨b,ses,done⟩ := permitted delivered (fun ok => prev.2.2.1.mp ok h)
        (uid := P σ "userID") (h.2 ▸ prev.2.2.2)
      let tok := token (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce"))
      let signed := V.signed tok (lit "0") (F σ "ltk")
      change Server ctx (P σ "IdP") (F σ "browser_ID_TLS") (redirect (P σ "redirect_uri_RP")
        (resp (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce")) signed))
      rw [h.2]
      exact .response rfl ses (h.1 ▸ prev.2.1) done
  · exact pre _ (.head _)
  · exact pre _ (.head _)
  · exact (allocation ctx f "x" (.head _)).mpr (fun h => h)
  · exact publicSafe ctx f "x"
  · exact ⟨pre _ (.head _),pre _ (.tail _ (.head _))⟩
  · exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).1
  · exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).2
  · exact mangle (a := v (msg σ "x1")) (b := v (msg σ "x2")) (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · exact ⟨pre _ (.head _),pre _ (.tail _ (.head _)),pre _ (.tail _ (.tail _ (.head _)))⟩

open Execution in
theorem prior (ctx : Context) {i : Nat} (hi : i < ctx.ex.seq.length) (upto : i < ctx.finish) :
    ∀ p ∈ ctx.ex.seq[i].1.conclusions, ∀ j > i, state ctx j p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance ctx.valid.2.1 hi
    have pre (p : Fact TheoryTerm) (hp : p ∈ r.premises) : state ctx i (p.inst E σ) := by
      have prem : p.inst E σ ∈ ctx.ex.seq[i].1.premises := eq ▸ List.mem_map_of_mem hp
      rcases earlier_conclusion ctx.valid.2.1 _ hi prem with empty | ⟨k,hk,mem⟩
      · rw [ctx.valid.1] at empty
        exact (Multiset.not_toSet_empty _ empty).elim
      · exact ih k hk (by omega) (by omega) _ mem i hk
    intro p hp j ij
    rw [eq] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact step ctx ⟨sorted,hi,eq⟩ upto hr pre q hq ij

theorem finalPremise (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[24] σ)
    (p : Fact TheoryTerm) (hp : p ∈ R[24].premises) :
    state ctx ctx.finish (p.inst E σ) := by
  have prem : p.inst E σ ∈ (ctx.ex.seq[ctx.finish]'(f.within)).1.premises :=
    f.same ▸ List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion ctx.valid.2.1 _ f.within prem with empty | ⟨i,hi,mem⟩
  · rw [ctx.valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact prior ctx (Nat.lt_trans hi f.within) hi _ mem _ hi

end OIDC_Implicit.Login

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem conclusion (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[24] σ)
    (rp : P σ "RP" = ctx.rp) (idp : P σ "IdP" = ctx.idp) :
    ∃ b, Session ctx b ctx.rp (F σ "browser_ID_TLS") ∧ Done ctx (P σ "userID") b := by
  have channel : Client ctx (F σ "browser_ID_TLS") (P σ "RP")
      (resp (P σ "IdP") (P σ "userID") (P σ "client_id") (F σ "nonce") (v (msg σ "id_token_sig"))) :=
    finalPremise ctx f _ (.head _)
  have hidden : Safe ctx (F σ "nonce") ↔ ¬ target ctx (P σ "RP") (P σ "IdP") :=
    finalPremise ctx f _ (.tail _ (.head _))
  rw [rp,idp] at channel
  exact accepted channel (fun h => hidden.mp h ⟨rp,idp⟩)

end OIDC_Implicit.Login

namespace OIDC_Implicit
open Tamarin.Semantics Login

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := by
  intro tr adm θ ht rp _ uid _ idp _ finish ⟨⟨⟨seen,noIdp⟩,noRp⟩,_⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := finish) (f := ⟨"RP_gets_IDToken",false,[Q rp,Q uid,Q idp]⟩) seen
  change ep ∈ [(R[24],R[24].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : [Q (pub σ "RP"),Q (pub σ "userID"),Q (pub σ "IdP")] = [Q rp,Q uid,Q idp] :=
    congrArg Fact.args matchEvent
  simp only [List.cons.injEq] at eq
  have rpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "RP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.1]
    exact noRp
  have idpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "IdP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.2.2.1]
    exact noIdp
  let ctx : Context := ⟨ex,valid,adm,θ,ht,P σ "RP",P σ "IdP",i,rpOK,idpOK⟩
  obtain ⟨b,ses,u,⟨c,consent,lt,a,start,earlier⟩,⟨k,account⟩,⟨n,br⟩⟩ := conclusion ctx f rfl rfl
  obtain ⟨m,session⟩ := sessionEvent ses
  refine ⟨raw u,built u,raw (F σ "browser_ID_TLS"),built _,raw b,built b,k,a,c,m,n,?_⟩
  simp only [event,ctx,List.map_cons,List.map_nil,rawP f,eq.1,eq.2.1,eq.2.2.1]
    at consent start account br session
  refine ⟨⟨⟨⟨⟨⟨⟨consent,start⟩,account⟩,?_⟩,br⟩,session⟩,lt⟩,earlier⟩
  change ex.trace.actionOccursAt ⟨"RPgetsIDToken_FromBrowser",false,
    [Q rp,Q (raw (F σ "browser_ID_TLS")),Q idp]⟩ (tick i)
  rw [← eq.1,← eq.2.2.1,rawF f]
  exact (f.firingAt valid).action R[24].actions[2] (.tail _ (.tail _ (.head _)))


end OIDC_Implicit
