import Distribution.examples.asiaccs20_POIDC.POIDC.ReplayModel
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.FiringFresh
open Tamarin.Semantics
namespace POIDC.Login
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
  | digest (data : V)
  | publicKey (k : V)
  | other

def observe (f : FunctionSymbolName) (xs : List V) : V :=
  match f.text,xs with
  | "h", [a] => .digest a
  | "pk", [k] => .publicKey k
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sign_u", [m,r,k] => .signed m r k
  | "mangle", [.signed m _ k,r] => .signed m r k
  | "e1", [.signed x _ _] | "e2", [.signed _ x _] | "e3", [.signed _ _ x] => x
  | _, _ => .other

def model : EquationModel FV PV V := ⟨V.nonce,V.name,observe⟩

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
  uid : V
  finish : Nat
  rpOK : ¬ ∃ t, event ex "Is_Compromised" [rp] t
  idpOK : ¬ ∃ t, event ex "Is_Compromised" [idp] t
  noAdv : ¬ ∃ t, event ex "AdversaryRegisters" [uid] t

-- Only the user's credential for the chosen account and the honest IdP's signing
-- key are secret atoms. A public key can be published without exposing its key.
noncomputable def marked (ctx : Context) (x : C) (g : GroundRuleInstance FV PV E) : Prop :=
  match g.conclusions.head? with
  | some ⟨"User_registration_at_IdP",_,[_,idp,cred,uid]⟩
  | some ⟨"User_registration_at_IdP",_,[_,idp,cred,uid,_]⟩ => x = cred ∧ view idp = ctx.idp ∧ view uid = ctx.uid
  | some ⟨"St_IdP_Init",_,[idp]⟩ => match g.premises.head? with
    | some ⟨"Fr",_,[key]⟩ => x = key ∧ view idp = ctx.idp
    | _ => False
  | _ => False

def hidden (ctx : Context) (x : C) := ∃ i, ∃ hi : i < ctx.ex.seq.length,
  ⟨"Fr",false,[x]⟩ ∈ ctx.ex.seq[i].1.premises ∧ marked ctx x ctx.ex.seq[i].1

def AtomOK (ctx : Context) : V → Prop
  | .nonce n => ¬ hidden ctx (Q (.fresh n))
  | _ => True

variable {ctx : Context}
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
    AtomOK ctx (F σ x) ↔ ¬ marked ctx (Q (fresh σ x)) (r.inst E σ) := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.fresh⟩
  have eq : AtomOK ctx (F σ x) = (¬ hidden ctx (Q (fresh σ x))) := by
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

/-- The selected credential or signing key occupies the first fresh slot in its rule.
Other fresh inputs of the same rule may be published. -/
theorem firstAllocation (ctx : Context) (f : Fired ctx.ex i r σ) (x : String)
    (fr : ⟨"Fr",false,[Q (fresh σ x)]⟩ ∈ (r.inst E σ).premises) {A B : Prop} (a : A)
    (h : marked ctx (Q (fresh σ x)) (r.inst E σ) ↔ A ∧ B) : AtomOK ctx (F σ x) ↔ ¬ B :=
  (allocation ctx f x fr).trans (not_congr (h.trans (and_iff_right a)))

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
def Session (ctx : Context) (b d s : V) := ∃ j τ, Fired ctx.ex j R[6] τ ∧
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
  exact (g.firingAt ctx.valid).action R[6].actions[1] (.tail _ (.head _))

end POIDC.Login
