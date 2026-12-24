import Distribution.examples.sapic.export.SSH.Shared.SshBoundedAlgebra
import TamarinDyLean.ProtocolProofs.StateProvenance

namespace SSH.Bounded
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
noncomputable section

abbrev sVar : Var := ⟨"skS.1",.fresh⟩
abbrev pVar : Var := ⟨"skP.1",.fresh⟩
def locals := deep.rules.flatMap Rule.conclusions |>.filter fun f =>
  !(["In","Out","K","Fr"] : List String).contains f.name

/-- The generated process carries each signing key in a named argument of its
local state. The proof checks every producer, including replication steps. -/
def keyViews (v : Var) : List TermProjection :=
  locals.filterMap fun f => (f.args.idxOf? (.var v)).map (fun n => ⟨f.name,f.persistent,[.arg n]⟩)

def origins (n : Nat) : List (Rule × Fact TheoryTerm) :=
  let r := R.getD n freshRule
  [(r,r.conclusions.getD 0 ⟨"",false,[]⟩)]
abbrev keyAlgebra := KeyExpr.classAlgebra FV PV E
abbrev holdsKey (v : Var) (p : GFact FV PV E) (x : C) := StateProvenance.key keyAlgebra (keyViews v) p = some [x]
abbrev Issued (ex : Exe) (n : Nat) (v : Var) (q : C) := ∃ i σ, Fire ex i (R.getD n freshRule) σ ∧ Q (σ v) = q

theorem issuedKey {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var) (n : Nat)
    (which : (n = 4 ∧ v = sVar) ∨ (n = 8 ∧ v = pVar))
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (q : C) (held : holdsKey v (p.inst E σ) q) : Issued ex n v q := by
  have check : rules.all (StateProvenance.check (keyViews v) (origins n)) = true := by
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨ep,found,τ,j,_,made,same⟩ := StateProvenance.originIn (T := deep) (keyViews v) (origins n) check valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  refine ⟨j,τ,made,?_⟩
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact (List.cons.inj (Option.some.inj same)).1

def publicCols : Exposure.Columns := [("K",[0]),("In",[0]),("Out",[0])] ++
  (locals.map fun f => (f.name,f.args.zipIdx.filterMap (fun (t,i) =>
    if t == .var sVar || t == .var pVar then none else some i))).eraseDups

def signatureCols : Exposure.Columns := (rules.flatMap (fun r => r.premises ++ r.conclusions)).map
  (fun f => (f.name,List.range f.args.length)) |>.eraseDups

theorem signingKeyHidden {ex i r σ q} (valid : Valid ex) (n : Nat) (v : Var)
    (which : (n = 4 ∧ v = sVar) ∨ (n = 8 ∧ v = pVar)) (issue : Issued ex n v q)
    (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (known : p.inst E σ = ⟨"K",true,[q]⟩) : False := by
  obtain ⟨j,τ,made,key⟩ := issue
  have fresh : v.sort = .fresh := by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨tag,hTag⟩ := fresh ▸ made.sorted v
  rw [hTag] at key
  let extra := Execution.otherAllocation (R.getD n freshRule) v
  have clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
  have check : rules.all (Exposure.checkedUsing publicCols extra) = true := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have slot : (R.getD n freshRule).premises[1]? = some ⟨"Fr",false,[.var v]⟩ := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have safe := Exposure.safePremiseBefore (T := deep) (exposureOK tag) publicCols extra check valid (cutoff := i) (fun _ f m w hw =>
    Exposure.clear_of_separate_fresh (f.firingAt valid) w (Execution.otherAllocation_fresh hw) tag (fun eq =>
      f.otherAllocation_ne made valid clean (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl) (slot := 1) slot m hw (eq.trans (congrArg Q hTag).symm))) fire (Nat.le_refl _) p mem
  rw [known,← key] at safe
  have bit := congrFun (safe (Q (.fresh tag)) (by simp [Exposure.select,publicCols])) []
  exact Bool.noConfusion ((decide_eq_true (rfl : tag = tag)).symm.trans bit)

theorem serverHidden {ex i r σ q} (valid : Valid ex) (issue : Issued ex 4 sVar q)
    (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (known : p.inst E σ = ⟨"K",true,[q]⟩) : False :=
  signingKeyHidden valid 4 sVar (.inl ⟨rfl,rfl⟩) issue fire p mem known

end
end SSH.Bounded
