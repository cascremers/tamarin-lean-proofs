import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessEpoch
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TESLA_Scheme2_lossless.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  typed : θ.RespectsSorts deep.sig
  owner : V
  finish : Nat
  noLeak : ¬ Before ex "RevealLtk" [owner] finish

abbrev Signing (ex : Exe) (owner key : V) := ∃ i σ, Fired ex i R[0] σ ∧ owner = P σ "A" ∧ key = F σ "ltk"
abbrev Top (ex : Exe) (owner top : V) := ∃ e : Epoch ex, owner = e.owner ∧ top = e.top
abbrev Initial (ex : Exe) (i : Nat) (s k : V) := ∃ e : Epoch ex, e.index < i ∧ s = e.owner ∧ k = e.top

def Trust (ctx : Context) : V → Prop
  | .nonce n => ¬ Signing ctx.ex ctx.owner (.nonce n)
  | .pair a b => Trust ctx a ∧ Trust ctx b
  | .signed m k => ∀ n top, Signing ctx.ex ctx.owner k → m = .pair n top → Top ctx.ex ctx.owner top
  | _ => True

theorem signingOwner {ex a b k} (valid : Valid ex) (one : Signing ex a k) (two : Signing ex b k) : a = b := by
  obtain ⟨i,σ,f,rfl,x⟩ := one
  obtain ⟨j,τ,g,rfl,y⟩ := two
  have eq := equalClass (x.symm.trans y)
  have same := sameFresh valid f g (x := Q (fresh σ "ltk")) (.head _) (by rw [eq]; exact .head _)
  have z := congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions.head?.map Fact.args).getD [] |>.getD 0 (Q (.pub "0".toUTF8))) (sameStep f g same)
  exact congrArg view z

theorem freshIsAtom {ex i r σ} (f : Fired ex i r σ) (x : String) : ∃ n, F σ x = .nonce n := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.fresh⟩
  refine ⟨n,?_⟩
  unfold F fresh
  rw [h]
  rfl

theorem freshAtomTrusted {ctx : Context} {i r σ} (f : Fired ctx.ex i r σ) (m : M)
    (fr : ⟨"Fr",false,[Q m]⟩ ∈ (r.inst E σ).premises) (atom : ∃ n, v m = .nonce n)
    (tag : (r.inst E σ).conclusions.head?.map Fact.name ≠ some "Ltk") : Trust ctx (v m) := by
  obtain ⟨n,h⟩ := atom
  rw [h]
  rintro ⟨j,τ,g,_,k⟩
  have eq := equalClass (h.trans k)
  have same := sameFresh ctx.valid f g fr (by rw [eq]; exact .head _)
  exact tag (congrArg (fun s : GroundRuleInstance FV PV E => s.conclusions.head?.map Fact.name) (sameStep f g same))

theorem chainTrusted {ctx : Context} {seed k} (alc : Seed ctx.ex seed) (rooted : root k = seed) : Trust ctx k := by
  obtain ⟨i,σ,f,rfl⟩ := alc
  obtain ⟨n,h⟩ := f.sorted ⟨"seed",.fresh⟩
  have atom : F σ "seed" = .nonce n := by unfold F fresh; rw [h]; rfl
  have eq := rooted.trans atom
  cases k <;> try exact True.intro
  case nonce x =>
    change V.nonce x = _ at rooted
    rw [rooted]
    exact freshAtomTrusted f (fresh σ "seed") (.head _) (freshIsAtom f _) (by change some "Gen" ≠ some "Ltk"; decide +kernel)
  all_goals cases eq


theorem trustKey {ctx : Context} {k} (h : Trust ctx k) (owned : Signing ctx.ex ctx.owner k) : False := by
  obtain ⟨i,σ,f,owner,rfl⟩ := owned
  obtain ⟨n,same⟩ := f.sorted ⟨"ltk",.fresh⟩
  have eq : F σ "ltk" = .nonce n := by unfold F fresh; rw [same]; rfl
  rw [eq] at h
  exact h ⟨i,σ,f,owner,eq.symm⟩

theorem verifiedTop {ctx : Context} {i σ} (f : Fired ctx.ex i R[7] σ)
    (packet : Trust ctx (.pair (.pair (X σ "nR") (X σ "kZero")) (X σ "signature")))
    (pk : ∃ k, X σ "pkS" = .pubKey k ∧ Signing ctx.ex (X σ "S") k) : X σ "S" = ctx.owner → Top ctx.ex ctx.owner (X σ "kZero") := by
  intro sender
  let a := R[7].actions[0].args[0]
  let b := R[7].actions[0].args[1]
  have ok := ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.typed (a.inst σ)
    (deep.built_term (by intro h; contradiction) f.sorted a (by decide +kernel)) (b.inst σ)
    (deep.built_term (by intro h; contradiction) f.sorted b (by decide +kernel)) (tick i)
    ((f.firingAt ctx.valid).action R[7].actions[0] (.head _))
  obtain ⟨k,sigEq,keyEq⟩ := verified (model.sound respects ok)
  obtain ⟨key,pkEq,owned⟩ := pk
  have eq := V.pubKey.inj (pkEq.symm.trans keyEq)
  have signed := packet.2
  change X σ "signature" = .signed (.pair (X σ "nR") (X σ "kZero")) k at sigEq
  rw [sigEq] at signed
  exact signed _ _ (sender ▸ eq ▸ owned) rfl

def Active (ex : Exe) (i : Nat) (s k : V) := ∃ e : Epoch ex,
  e.index < i ∧ s = e.owner ∧ root k = root e.top ∧ level k < level e.top ∧
  ∀ x, root x = root k → level k < level x → level x ≤ level e.top → Before ex "Expired" [x] i

theorem advance {ex i j s old k} (eq : old = V.link k) (ij : i < j)
    (source : Initial ex i s old ∨ Active ex i s old) (expiry : Before ex "Expired" [old] j) : Active ex j s k := by
  obtain ⟨e,lt,owner,rooted,le,prior⟩ : ∃ e : Epoch ex, e.index < i ∧ s = e.owner ∧ root old = root e.top ∧
      level old ≤ level e.top ∧ ∀ x, root x = root old → level old < level x → level x ≤ level e.top → Before ex "Expired" [x] i := by
    rcases source with ⟨e,lt,same,rfl⟩ | ⟨e,lt,same,r,l,h⟩
    · exact ⟨e,lt,same,rfl,Nat.le_refl _,fun _ _ l h => (Nat.not_lt_of_ge h l).elim⟩
    · exact ⟨e,lt,same,r,Nat.le_of_lt l,h⟩
  subst old
  change level k + 1 ≤ level e.top at le
  refine ⟨e,by omega,owner,rooted,by omega,?_⟩
  intro x r gt hi
  by_cases same : level x = level k + 1
  · exact (sameKey (y := V.link k) r same).symm ▸ expiry
  · exact (prior x r (by change level k+1 < level x; omega) hi).later (by omega)

abbrev firstPacket (m tag : V) := V.pair m tag
abbrev nextPacket (parent m tag : V) := V.pair parent (.pair m tag)

def Buffered (ctx : Context) (i : Nat) (owner current c packet m tag : V) :=
  owner = ctx.owner → ∃ e : Epoch ctx.ex, owner = e.owner ∧ root current = root e.top ∧
    ((current = e.top ∧ packet = firstPacket m tag) ∨ (level current < level e.top ∧ packet = nextPacket current m tag)) ∧
    ∃ j, j < i ∧ event ctx.ex "NotExpiredHere" [c] (tick j) ∧
      ∃ (r : Rule) (σ : GS) (p : Fact TheoryTerm), Fired ctx.ex j r σ ∧ p ∈ r.premises ∧
        p.inst E σ = ⟨"In",false,[Q (message packet)]⟩

theorem checkedPacket {ctx : Context} {i σ} (f : Fired ctx.ex i R[11] σ) :
    X σ "kNpp" = .link (X σ "kNp") ∧ X σ "macNp" = .mac (X σ "kNp") (X σ "mNp") := by
  have eqAt (p : Fact TheoryTerm) (mem : p ∈ R[11].actions) (named : p.name = "Eq")
      (x y : TheoryTerm) (args : p.args = [x,y]) (bx : x.declared deep.sig = true) (by' : y.declared deep.sig = true) :
      v (x.inst σ) = v (y.inst σ) := by
    have act := (f.firingAt ctx.valid).action p mem
    have shape : p.inst E σ = ⟨"Eq",false,[Q (x.inst σ),Q (y.inst σ)]⟩ := by
      have persistent : p.persistent = false := by
        change p ∈ [R[11].actions[0],R[11].actions[1],R[11].actions[2],R[11].actions[3]] at mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> rfl
      simp only [Fact.inst,named,persistent,args,List.map_cons,List.map_nil]
    rw [shape] at act
    exact model.sound respects (ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.typed (x.inst σ)
      (deep.built_term (by intro h; contradiction) f.sorted x bx) (y.inst σ)
      (deep.built_term (by intro h; contradiction) f.sorted y by') (tick i) act)
  exact ⟨eqAt _ (.head _) rfl _ _ rfl (by decide +kernel) (by decide +kernel),
    eqAt _ (.tail _ (.head _)) rfl _ _ rfl (by decide +kernel) (by decide +kernel)⟩

end TESLA_Scheme2_lossless.Auth
