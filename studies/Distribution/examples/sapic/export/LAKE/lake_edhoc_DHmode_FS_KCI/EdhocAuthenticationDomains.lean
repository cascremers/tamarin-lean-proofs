import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationKeys

namespace edhoc.Authentication.Domain
open Tamarin.Semantics DHObservation
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Distinguish a power of a signing public key from a Diffie–Hellman group
share. Only the ephemeral exponents of the two protocol roles are marked. -/
def keyBase : View := fun _ => (0,fun d => decide (d = 1))
theorem basePublic : Public keyBase := by intro p; exact ⟨rfl,rfl⟩

def op (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "pk",[_] => keyBase
  | "hkdfexpand",[x,_] => x
  | "hkdfextract",[_,y] => y
  | "senc",[a,_] | "sdec",[a,_] => a
  | _,_ => DHObservation.operation f xs

def algebra (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (sel n),fun _ => zero,op⟩
theorem sound (sel : FV → Bool) : (algebra sel).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | apply DHObservation.mulAssoc | apply DHObservation.mulComm |
    apply DHObservation.mulZero | apply DHObservation.mulInv | apply DHObservation.powerPower | apply DHObservation.powerZero

abbrev view (sel : FV → Bool) (x : C) := (algebra sel).onClass (sound sel) x

theorem publicOp (f : FunctionSymbolName) (xs : List View) (ok : ∀ x ∈ xs, Public x) : Public (op f xs) := by
  unfold op; split
  · exact basePublic
  · exact ok _ (by simp)
  · exact ok _ (by simp)
  · exact ok _ (by simp)
  · exact ok _ (by simp)
  · exact DHObservation.publicOperation _ _ ok

theorem applied (sel : FV → Bool) (f : FunctionSymbolName) (xs : List M)
    (ok : ∀ x ∈ xs, Public (view sel (Q x))) : Public (view sel (Q (.app f xs))) := by
  change Public (op f ((algebra sel).evalList xs))
  apply publicOp
  rw [EquationModel.evalList_eq_map]
  rintro _ mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact ok y hy

abbrev markedNames := [((ruleAt 23).conclusions.map Fact.name),((ruleAt 39).conclusions.map Fact.name),((ruleAt 56).conclusions.map Fact.name)]
def selected (ex : Exe) (n : FV) := decide (∃ (i : Nat) (hi : i < ex.seq.length),
  row "Fr" [Q (.fresh n)] ∈ ex.seq[i].1.premises ∧ (ex.seq[i].1.conclusions.map Fact.name) ∈ markedNames)

theorem allocation {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var) (fresh : v.sort = .fresh)
    (fr : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises) :
    ∃ n, σ v = .fresh n ∧ selected ex n = markedNames.contains (r.conclusions.map Fact.name) := by
  obtain ⟨n,value⟩ := fresh ▸ fire.sorted v
  refine ⟨n,value,?_⟩
  have frm := List.mem_map_of_mem (f := Fact.inst E σ) fr
  change row "Fr" [Q (σ v)] ∈ (r.inst E σ).premises at frm
  rw [value] at frm
  apply Bool.eq_iff_iff.mpr
  simp only [selected,decide_eq_true_eq,List.contains_iff_mem]
  have clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
  have within := fire.within
  have names : ex.seq[i].1.conclusions.map Fact.name = r.conclusions.map Fact.name := by
    rw [fire.same]; simp [Rule.inst,List.map_map,Fact.inst,Function.comp_def]
  constructor
  · rintro ⟨j,hj,hfr,marked⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) _ fire.within hj (fire.same ▸ frm) hfr
    exact names ▸ marked
  · exact fun marked => ⟨i,fire.within,fire.same ▸ frm,names ▸ marked⟩

def allocations : List (String × Nat) := [("skR.1",3),("skI.1",4),("kI.1",5),("kR.1",6),("x2.1",23),("x1.1",39),("y.1",56)]

theorem scalarObservation {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (s : String) (n : Nat)
    (which : (s,n) ∈ allocations) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (held : Carries (fv s) (p.inst E σ) (Q (F σ s))) :
    view (selected ex) (Q (F σ s)) = atom (markedNames.contains ((ruleAt n).conclusions.map Fact.name)) := by
  simp only [allocations,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  obtain ⟨ep,found,τ,j,_,made,same⟩ := CausalPredecessor.StateProvenance.originIn (T := deep) (views (fv s)) (origins n)
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  have eq : Q (F τ s) = Q (F σ s) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (List.cons.inj (Option.some.inj same)).1
  obtain ⟨k,value,chosen⟩ := allocation valid made (fv s) rfl
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .tail _ (.head _))
  change F τ s = .fresh k at value
  rw [← eq,value,← chosen]; rfl

theorem sharePublic (sel : FV → Bool) (y : M) : Public (view sel (Q (share y))) := by intro p; exact ⟨rfl,rfl⟩
theorem distinctShare (x k : M) : Q (share x) ≠ Q (pk k) := by
  intro eq
  have h := congrArg (fun q => (view (fun _ => false) q []).2 1) eq
  exact Bool.noConfusion (show false = true from h)

theorem markedPower {ex : Exe} {x k y : M} (key : Q x = Q (pk k)) (ephemeral : view (selected ex) (Q y) = atom true) :
    marked (view (selected ex) (Q (.app "exp" [x,y]))) = true := by
  change (power (view (selected ex) (Q x)) (view (selected ex) (Q y)) []).2 0 = true
  rw [key,ephemeral]; rfl

end
end edhoc.Authentication.Domain
