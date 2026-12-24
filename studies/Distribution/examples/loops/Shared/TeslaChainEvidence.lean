import Distribution.examples.loops.Shared.TeslaChainEpoch
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TESLA_Scheme2.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  typed : θ.RespectsSorts deep.sig

abbrev Signing (ex : Exe) (owner key : V) := ∃ i σ, Fired ex i R[0] σ ∧ owner = P σ "A" ∧ key = F σ "ltk"
abbrev Top (ex : Exe) (owner top : V) := ∃ e : Epoch ex, owner = e.owner ∧ top = e.top

theorem signingOwner {ex a b k} (valid : Valid ex) (one : Signing ex a k) (two : Signing ex b k) : a = b := by
  obtain ⟨i,σ,f,rfl,x⟩ := one
  obtain ⟨j,τ,g,rfl,y⟩ := two
  have eq := equalClass (x.symm.trans y)
  have same := sameFresh valid f g (x := Q (fresh σ "ltk")) (.head _) (by rw [eq]; exact .head _)
  have z := congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions.head?.map Fact.args).getD [] |>.getD 0 (Q (.pub "0".toUTF8))) (sameStep f g same)
  exact congrArg view z

def Trust (ex : Exe) : V → Prop
  | .nonce n => ¬ ∃ s, Signing ex s (.nonce n)
  | .pair a b => Trust ex a ∧ Trust ex b
  | .signed m k => ∀ s n top, Signing ex s k → m = .pair n top → Top ex s top
  | _ => True

theorem freshAtomTrusted {ex i r σ} (valid : Valid ex) (f : Fired ex i r σ) (m : M)
    (fr : ⟨"Fr",false,[Q m]⟩ ∈ (r.inst E σ).premises) (atom : ∃ n, v m = .nonce n)
    (tag : (r.inst E σ).conclusions.head?.map Fact.name ≠ some "Ltk") : Trust ex (v m) := by
  obtain ⟨n,h⟩ := atom
  rw [h]
  rintro ⟨_,j,τ,g,_,k⟩
  have eq := equalClass (h.trans k)
  have same := sameFresh valid f g fr (by rw [eq]; exact .head _)
  exact tag (congrArg (fun s : GroundRuleInstance FV PV E => s.conclusions.head?.map Fact.name) (sameStep f g same))

theorem freshIsAtom {ex i r σ} (f : Fired ex i r σ) (x : String) : ∃ n, F σ x = .nonce n := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.fresh⟩
  refine ⟨n,?_⟩
  unfold F fresh
  rw [h]
  rfl

theorem freshTrusted {ex i r σ} (valid : Valid ex) (f : Fired ex i r σ) (x : String)
    (fr : ⟨"Fr",false,[Q (fresh σ x)]⟩ ∈ (r.inst E σ).premises)
    (tag : (r.inst E σ).conclusions.head?.map Fact.name ≠ some "Ltk") : Trust ex (F σ x) :=
  freshAtomTrusted valid f _ fr (freshIsAtom f x) tag

theorem chainTrusted {ex seed k} (valid : Valid ex) (alc : Seed ex seed) (rooted : root k = seed) : Trust ex k := by
  obtain ⟨i,σ,f,rfl⟩ := alc
  obtain ⟨n,h⟩ := f.sorted ⟨"seed",.fresh⟩
  have atom : F σ "seed" = .nonce n := by unfold F fresh; rw [h]; rfl
  have eq := rooted.trans atom
  cases k <;> try exact True.intro
  case nonce x =>
    change V.nonce x = _ at rooted
    rw [rooted]
    exact freshTrusted valid f "seed" (.head _) (by change some "Gen" ≠ some "Ltk"; decide +kernel)
  all_goals cases eq


theorem trustKey {ex s k} (h : Trust ex k) (owned : Signing ex s k) : False := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := owned
  obtain ⟨n,same⟩ := f.sorted ⟨"ltk",.fresh⟩
  have eq : F σ "ltk" = .nonce n := by unfold F fresh; rw [same]; rfl
  rw [eq] at h
  exact h ⟨_,i,σ,f,rfl,eq.symm⟩

theorem verifiedTop {ctx : Context} {i σ} (f : Fired ctx.ex i R[6] σ)
    (packet : Trust ctx.ex (.pair (.pair (X σ "nR") (X σ "kZero")) (X σ "signature")))
    (pk : ∃ k, X σ "pkS" = .pubKey k ∧ Signing ctx.ex (X σ "S") k) : Top ctx.ex (X σ "S") (X σ "kZero") := by
  let a := R[6].actions[0].args[0]
  let b := R[6].actions[0].args[1]
  have ok := ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.typed (a.inst σ)
    (deep.built_term (by intro h; contradiction) f.sorted a (by decide +kernel)) (b.inst σ)
    (deep.built_term (by intro h; contradiction) f.sorted b (by decide +kernel)) (tick i)
    ((f.firingAt ctx.valid).action R[6].actions[0] (.head _))
  obtain ⟨k,sigEq,keyEq⟩ := verified (model.sound respects ok)
  obtain ⟨key,pkEq,owned⟩ := pk
  have eq := V.pubKey.inj (pkEq.symm.trans keyEq)
  have signed := packet.2
  change X σ "signature" = .signed (.pair (X σ "nR") (X σ "kZero")) k at sigEq
  rw [sigEq] at signed
  exact signed _ _ _ (eq ▸ owned) rfl

abbrev payload (top check owner ref m : V) := V.pair top (.pair check (.pair owner (.pair ref m)))

def Receipt (ex : Exe) (before : Nat) (owner top check packet : V) :=
  Top ex owner top ∧ ∃ i σ, Fired ex i R[8] σ ∧ i < before ∧
  check = X σ "expiryCheck" ∧ packet = .pair (X σ "m") (X σ "mac")

def Loop (ex : Exe) (before : Nat) (current args : V) := ∃ top check owner ref packet,
  args = payload top check owner ref packet ∧ Receipt ex before owner top check packet ∧
  root ref = root current ∧ level ref ≤ level current

theorem Receipt.later {ex i j s k c m} (h : Receipt ex i s k c m) (ij : i ≤ j) : Receipt ex j s k c m := by
  obtain ⟨top,t,σ,f,lt,same,eq⟩ := h
  exact ⟨top,t,σ,f,by omega,same,eq⟩

theorem loopStep {ex i j k args} (h : Loop ex i k args) (ij : i ≤ j) : Loop ex j (.link k) args := by
  obtain ⟨top,c,s,ref,m,rfl,origin,r,l⟩ := h
  exact ⟨top,c,s,ref,m,rfl,origin.later ij,r,Nat.le_trans l (Nat.le_succ _)⟩

theorem atClaim {ex i s top c ref m} (h : Loop ex i top (payload top c s ref m)) :
    Receipt ex i s top c m ∧ root ref = root top ∧ level ref ≤ level top := by
  obtain ⟨_,_,_,_,_,e,origin,r,l⟩ := h
  cases e
  exact ⟨origin,r,l⟩

end TESLA_Scheme2.Auth
