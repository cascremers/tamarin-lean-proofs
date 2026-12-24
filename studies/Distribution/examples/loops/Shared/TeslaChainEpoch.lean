import Distribution.examples.loops.Shared.TeslaChainModel

namespace TESLA_Scheme2.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem equalClass {a b : M} (h : v a = v b) : Q a = Q b :=
  (messageClass a).symm.trans ((congrArg (fun x => Q (message x)) h).trans (messageClass b))

theorem sameStep {ex i j r s σ τ} (f : Fired ex i r σ) (g : Fired ex j s τ)
    (time : i = j) : r.inst E σ = s.inst E τ := by subst j; exact f.same.symm.trans g.same

theorem sameFresh {ex i j r s σ τ} (valid : Valid ex) (f : Fired ex i r σ) (g : Fired ex j s τ)
    {x : C} (a : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises) (b : ⟨"Fr",false,[x]⟩ ∈ (s.inst E τ).premises) :
    i = j := ex.fresh_consumers_unique valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x f.within g.within (f.same ▸ a) (g.same ▸ b)

abbrev Before (ex : Exe) (name : String) (values : List V) (limit : Nat) :=
  ∃ j, j < limit ∧ event ex name values (tick j)

theorem Before.later {ex n xs i j} (h : Before ex n xs i) (le : i ≤ j) : Before ex n xs j := by
  obtain ⟨k,lt,ev⟩ := h
  exact ⟨k,by omega,ev⟩

abbrev Seed (ex : Exe) (x : V) := ∃ i σ, Fired ex i R[1] σ ∧ x = F σ "seed"

structure Epoch (ex : Exe) where
  index : Nat
  subst : GS
  fire : Fired ex index R[3] subst
  allocated : Seed ex (X subst "seed")
  rooted : root (X subst "kZero") = X subst "seed"

noncomputable abbrev Epoch.top {ex} (e : Epoch ex) := X e.subst "kZero"
noncomputable abbrev Epoch.owner {ex} (e : Epoch ex) := P e.subst "S"

theorem Epoch.expired {ex} (valid : Valid ex) (e : Epoch ex) :
    event ex "Expired" [e.top] (tick e.index) := by
  change ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X e.subst "kZero"))]⟩ _
  rw [messageClass]
  exact (e.fire.firingAt valid).action R[3].actions[0] (.head _)

/-- The generator conserves one linear Gen fact per seed. Its stop event spends it. -/
theorem Epoch.sameTop {ex} (valid : Valid ex) (e e' : Epoch ex) (r : root e.top = root e'.top) : e.top = e'.top := by
  have seed := equalClass (e.rooted.symm.trans (r.trans e'.rooted))
  have a := (e.fire.firingAt valid).action R[3].actions[1] (.tail _ (.head _))
  have b := (e'.fire.firingAt valid).action R[3].actions[1] (.tail _ (.head _))
  have time := IndexedBudget.uniqueTime (T := deep) [("Gen",0)] [("KeyZero",0)] (by decide +kernel) clean
    ⟨ex,valid,rfl⟩ (Q (msg e.subst "seed")) (f := R[3].actions[1].inst E e.subst)
    (g := R[3].actions[1].inst E e'.subst) rfl (congrArg some seed.symm) a b
  change tick e.index = tick e'.index at time
  unfold tick at time
  have same : e.index+1 = e'.index+1 := by exact_mod_cast time
  have eq := congrArg (fun x : GroundRuleInstance FV PV E =>
    (x.actions[1]?.map Fact.args).getD [] |>.getD 1 (Q (.pub "0".toUTF8))) (sameStep e.fire e'.fire (by omega))
  exact congrArg view eq

theorem otherAllocation {ex i r σ} (valid : Valid ex) (seed : V) (alloc : Seed ex seed)
    (f : Fired ex i r σ) (m : M) (fr : ⟨"Fr",false,[Q m]⟩ ∈ (r.inst E σ).premises)
    (different : (r.inst E σ).conclusions.head?.map Fact.name ≠ some "Gen") : v m ≠ seed := by
  obtain ⟨j,τ,g,rfl⟩ := alloc
  intro eq
  have cls := equalClass eq
  have same := sameFresh valid f g fr (by rw [cls]; exact .head _)
  exact different (congrArg (fun s : GroundRuleInstance FV PV E => s.conclusions.head?.map Fact.name) (sameStep f g same))

def Sender (ex : Exe) (atIndex : Nat) (k : V) := ∃ e : Epoch ex,
  e.index < atIndex ∧ root k = root e.top ∧ level k ≤ level e.top ∧
  ∀ x, root x = root k → level k < level x → level x ≤ level e.top → Before ex "Expired" [x] atIndex

theorem startSender {ex i} (e : Epoch ex) (before : e.index < i) : Sender ex i e.top :=
  ⟨e,before,rfl,Nat.le_refl _,fun _ _ lt le => False.elim (Nat.not_lt_of_ge le lt)⟩

theorem advance {ex i j} {old k : V} (sender : Sender ex i old) (eq : old = .link k)
    (expired : event ex "Expired" [old] (tick i)) (ij : i < j) : Sender ex j k := by
  obtain ⟨e,earlier,rooted,height,history⟩ := sender
  subst old
  change level k + 1 ≤ level e.top at height
  refine ⟨e,by omega,rooted,by omega,?_⟩
  intro x r gt le
  by_cases same : level x = level k + 1
  · have key := sameKey (y := V.link k) r same
    exact ⟨i,ij,key.symm ▸ expired⟩
  · exact (history x r (by change level k + 1 < level x; omega) le).later (by omega)

end TESLA_Scheme2.Auth
