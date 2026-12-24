import Distribution.examples.asiaccs20_POIDC.OIDC_CodeFlow_no_ClientSecret.ReplayModel
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.QuotientApplication
open Tamarin.Semantics
namespace OIDC_CodeFlow_no_ClientSecret.Login
abbrev R := deep.protocolAndDeductionRules
/-- The registration rule allocates a client secret in the authenticated-client variant. -/
abbrev usesClientSecret := R[21].premises.length == 2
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
  | other (term : M)

/-- Rebuild the message represented by a view. Retaining opaque applications lets us
recover the user identifier from a received token even when it is a message variable. -/
def message : V → M
  | .name p => .pub p
  | .nonce n => .fresh n
  | .pair a b => .app "pair" [message a,message b]
  | .signed m r k => .app "sign_u" [message m,message r,message k]
  | .other m => m

def observe (f : FunctionSymbolName) (xs : List V) : V :=
  match f.text,xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sign_u", [m,r,k] => .signed m r k
  | "mangle", [.signed m _ k,r] => .signed m r k
  | "e1", [.signed x _ _] | "e2", [.signed _ x _] | "e3", [.signed _ _ x] => x
  | _, _ => .other (.app f (xs.map message))

def model : EquationModel FV PV V := ⟨V.nonce,V.name,observe⟩

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

noncomputable abbrev view := model.onClass respects
private theorem representsApp (f : FunctionSymbolName) (xs : List V) :
    Q (message (observe f xs)) = Q (.app f (xs.map message)) := by
  unfold observe
  split <;> first | rfl | rename_i eq
  all_goals change f = _ at eq
  all_goals subst f
  all_goals first | rfl | apply Eq.symm; apply Msg.cls_eq_iff.mpr
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i m r k x
    exact EqE.inst (List.getElem_mem (l := E) (n := 2) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | 2 => message k | _ => message x)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 3) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 4) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)

abbrev lit (x : String) := V.name x.toUTF8
noncomputable abbrev v (m : M) := view (Q m)
theorem messageClass : ∀ m : M, Q (message (v m)) = Q m
  | .fresh _ | .pub _ => rfl
  | .var x => nomatch x
  | .app f xs => by
    change Q (message (observe f (model.evalList xs))) = Q (.app f xs)
    rw [representsApp, EquationModel.evalList_eq_map]
    apply TamarinDyLean.cls_app_congr f []
    simp only [List.map_map, List.map_eq_map_iff]
    intro x hx
    exact messageClass x
termination_by m => sizeOf m
decreasing_by have := List.sizeOf_lt_of_mem hx; simp_wf; omega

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
  uid : M
  finish : Nat
  rpOK : ¬ ∃ t, event ex "Is_Compromised" [rp] t
  idpOK : ¬ ∃ t, event ex "Is_Compromised" [idp] t
  noAdv : ∀ t, ¬ ex.trace.actionOccursAt ⟨"AdversaryRegisters",false,[Q uid]⟩ t

-- A code or consent challenge is private while its two endpoints are honest.
def target (ctx : Context) (rp idp : V) := rp = ctx.rp ∧ idp = ctx.idp

def wanted (ctx : Context) (rp idp uid : V) := target ctx rp idp ∧ uid = v ctx.uid

noncomputable def marked (ctx : Context) (g : GroundRuleInstance FV PV E) : Prop :=
  match g.conclusions with
  | ⟨"User_registration_at_IdP",_,[_,idp,_,uid]⟩ :: _ =>
    view idp = ctx.idp ∧ view uid = v ctx.uid
  | _ :: ⟨"St_IdP_2",_,[idp,rp,_,_,_,_,_,_,_,uid,_]⟩ :: _
  | _ :: ⟨"St_IdP_2",_,[idp,rp,_,_,_,_,_,_,_,_,uid,_]⟩ :: _
  | _ :: ⟨"St_IdP_3",_,[idp,rp,_,_,_,_,_,_,_,uid,_,_]⟩ :: _
  | _ :: ⟨"St_IdP_3",_,[idp,rp,_,_,_,_,_,_,uid,_,_]⟩ :: _ =>
    wanted ctx (view rp) (view idp) (view uid)
  | _ => False

def hidden (ctx : Context) (x : C) := ∃ i, ∃ hi : i < ctx.ex.seq.length,
  ⟨"Fr",false,[x]⟩ ∈ ctx.ex.seq[i].1.premises ∧ marked ctx ctx.ex.seq[i].1

def Safe (ctx : Context) : V → Prop
  | .name _ | .other _ => True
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
  b = F τ "browserID" ∧ d = P τ "Server" ∧ s = F τ "client_ID_TLS_Browser"

theorem sameBrowser {a b d s : V} (x : Session ctx a d s) (y : Session ctx b d s) :
    a = b := by
  obtain ⟨i,σ,f,rfl,_,left⟩ := x
  obtain ⟨j,τ,g,rfl,_,right⟩ := y
  have eq := congrArg raw (left.symm.trans right)
  rw [rawF f, rawF g] at eq
  have same := sameFr ctx.valid f g (Q (fresh σ "client_ID_TLS_Browser"))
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
  exact (g.firingAt ctx.valid).action R[2].actions[0] (.head _)

/-- A server-to-server TLS session has a unique client and server, determined by the
fresh session identifier allocated by Hello_Client_TLS. -/
def Back (ctx : Context) (rp idp s : V) := ∃ j τ, Fired ctx.ex j R[3] τ ∧
  rp = P τ "Client" ∧ idp = P τ "Server" ∧ s = F τ "client_ID_TLS"

theorem sameBack {a b d e s : V} (left : Back ctx a d s) (right : Back ctx b e s) :
    a = b ∧ d = e := by
  obtain ⟨i,σ,f,rfl,rfl,x⟩ := left
  obtain ⟨j,τ,g,rfl,rfl,y⟩ := right
  have eq := congrArg raw (x.symm.trans y)
  rw [rawF f, rawF g] at eq
  have same := sameFr ctx.valid f g (Q (fresh σ "client_ID_TLS")) (.head _) (by rw [eq]; exact .head _)
  have factEq : [Q (pub σ "Client"),Q (pub σ "Server"),Q (fresh σ "client_ID_TLS")] =
      [Q (pub τ "Client"),Q (pub τ "Server"),Q (fresh τ "client_ID_TLS")] :=
    congrArg (fun r : GroundRuleInstance FV PV E => (r.conclusions.head?.map Fact.args).getD [])
      (sameStep f g same)
  simp only [List.cons.injEq] at factEq
  exact ⟨congrArg view factEq.1, congrArg view factEq.2.1⟩

theorem separateTLS {b d a e s : V} (browser : Session ctx b d s) (back : Back ctx a e s) : False := by
  obtain ⟨i,σ,f,_,_,x⟩ := browser
  obtain ⟨j,τ,g,_,_,y⟩ := back
  have eq := congrArg raw (x.symm.trans y)
  rw [rawF f,rawF g] at eq
  have same := sameFr ctx.valid f g (Q (fresh σ "client_ID_TLS_Browser")) (.tail _ (.head _))
    (by rw [eq]; exact .head _)
  have tags := congrArg (fun r : GroundRuleInstance FV PV E => r.actions.length) (sameStep f g same)
  exact Nat.noConfusion (show 1 = 0 from tags)

def AdversarySession (ctx : Context) (b d s : V) := ∃ i σ, Fired ctx.ex i R[6] σ ∧
  b = F σ "browserID" ∧ d = P σ "Server" ∧ s = F σ "browser_ID_TLS"

def Browser (ctx : Context) (b u : V) := ∃ i σ, Fired ctx.ex i R[17] σ ∧
  b = F σ "browserID" ∧ u = P σ "User"

abbrev Front (ctx : Context) (b d s : V) := Session ctx b d s ∨ AdversarySession ctx b d s

private theorem distinctAllocation {r q : Rule} {i j σ τ}
    (f : Fired ctx.ex i r σ) (g : Fired ctx.ex j q τ) (x y : String)
    (left : ⟨"Fr",false,[Q (fresh σ x)]⟩ ∈ (r.inst E σ).premises)
    (right : ⟨"Fr",false,[Q (fresh τ y)]⟩ ∈ (q.inst E τ).premises)
    (distinct : (r.actions.map Fact.name) ≠ q.actions.map Fact.name) : F σ x ≠ F τ y := by
  intro same
  have eq := congrArg raw same
  rw [rawF f,rawF g] at eq
  have ij := sameFr ctx.valid f g (Q (fresh σ x)) left (eq ▸ right)
  have names := congrArg (fun r : GroundRuleInstance FV PV E => r.actions.map Fact.name) (sameStep f g ij)
  apply distinct
  simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using names

theorem realFront {b d s u} (br : Browser ctx b u) (front : Front ctx b d s) : Session ctx b d s := by
  rcases front with real | ⟨j,τ,g,y,_⟩
  · exact real
  · obtain ⟨i,σ,f,x,_⟩ := br
    exact (distinctAllocation f g "browserID" "browserID" (.head _) (.tail _ (.head _))
      (by decide +kernel) (x.symm.trans y)).elim

theorem onFront {a b d s} (real : Session ctx a d s) (front : Front ctx b d s) : a = b := by
  rcases front with genuine | ⟨j,τ,g,_,_,y⟩
  · exact sameBrowser real genuine
  · obtain ⟨i,σ,f,_,_,x⟩ := real
    exact (distinctAllocation f g "client_ID_TLS_Browser" "browser_ID_TLS" (.tail _ (.head _))
      (.tail _ (.tail _ (.head _))) (by decide +kernel) (x.symm.trans y)).elim

theorem separateFront {b d a e s} (front : Front ctx b d s) (back : Back ctx a e s) : False := by
  rcases front with genuine | ⟨i,σ,f,_,_,x⟩
  · exact separateTLS genuine back
  · obtain ⟨j,τ,g,_,_,y⟩ := back
    exact distinctAllocation f g "browser_ID_TLS" "client_ID_TLS" (.tail _ (.tail _ (.head _)))
      (.head _) (by decide +kernel) (x.symm.trans y)

theorem browserEvent {b u} (br : Browser ctx b u) : ∃ t, event ctx.ex "BrowserUser" [b,u] t := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := br
  refine ⟨tick i,?_⟩
  simp only [event,List.map_cons,List.map_nil,rawP f,rawF f]
  exact (f.firingAt ctx.valid).action R[17].actions[1] (.tail _ (.head _))

end OIDC_CodeFlow_no_ClientSecret.Login
