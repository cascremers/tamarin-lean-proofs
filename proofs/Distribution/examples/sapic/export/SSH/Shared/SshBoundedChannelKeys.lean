import Distribution.examples.sapic.export.SSH.Shared.SshBoundedServer
import TamarinDyLean.ProtocolProofs.DHObservation

namespace SSH.Bounded.Channel
open Tamarin.Semantics
open DHObservation (View Public atom publicName zero power marked)
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- A channel key retains the observation of the DH secret in the first
transcript field. Ciphertexts and their decryption retain the payload. -/
def op (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "kdfPtoS",[a] | "kdfStoP",[a] => fun p => a (false::p)
  | "senc",[a,_] | "sdec",[a,_] => a
  | _,_ => DHObservation.operation f xs

def algebra (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (sel n),fun _ => publicName,op⟩

theorem sound (sel : FV → Bool) : (algebra sel).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | apply DHObservation.mulAssoc | apply DHObservation.mulComm |
    apply DHObservation.mulZero | apply DHObservation.mulInv | apply DHObservation.powerPower | apply DHObservation.powerZero

abbrev view (sel : FV → Bool) (x : C) := (algebra sel).onClass (sound sel) x

theorem publicOp (f : FunctionSymbolName) (xs : List View) (ok : ∀ x ∈ xs, Public x) : Public (op f xs) := by
  unfold op; split
  · exact fun p => ok _ (by simp) (false::p)
  · exact fun p => ok _ (by simp) (false::p)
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

open Classical in
def selected (ex : Exe) (n : FV) := decide (∃ (i : Nat) (hi : i < ex.seq.length),
  row "Fr" [Q (.fresh n)] ∈ ex.seq[i].1.premises ∧ (ex.seq[i].1.conclusions.any (·.name != "K")) = true)

theorem allocation {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var) (fresh : v.sort = .fresh)
    (fr : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises) :
    ∃ n, σ v = .fresh n ∧ selected ex n = (r.conclusions.any (·.name != "K")) := by
  obtain ⟨n,value⟩ := fresh ▸ fire.sorted v
  refine ⟨n,value,?_⟩
  have frm := List.mem_map_of_mem (f := Fact.inst E σ) fr
  change row "Fr" [Q (σ v)] ∈ (r.inst E σ).premises at frm
  rw [value] at frm
  apply Bool.eq_iff_iff.mpr
  simp only [selected,decide_eq_true_eq]
  have clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
  have within := fire.within
  have names : (ex.seq[i].1.conclusions.any (·.name != "K")) = r.conclusions.any (·.name != "K") := by
    rw [fire.same]; simp [Rule.inst,List.any_map,Fact.inst,Function.comp_def]
  constructor
  · rintro ⟨j,hj,hfr,marked⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) _ fire.within hj (fire.same ▸ frm) hfr
    exact names ▸ marked
  · exact fun marked => ⟨i,fire.within,fire.same ▸ frm,names ▸ marked⟩

abbrev Live (ex : Exe) (q : C) := ∃ n, selected ex n = true ∧ q = Q (share (.fresh n))
abbrev markedKey (ex : Exe) (q : C) := marked (view (selected ex) q)

theorem shared {ex : Exe} {x y : M} (a : Live ex (Q x)) (b : Live ex (Q (share y))) :
    markedKey ex (Q (.app "exp" [x,y])) = true := by
  obtain ⟨n,sel,eq⟩ := a
  obtain ⟨k,sel',eq'⟩ := b
  have left := congrArg (view (selected ex)) eq
  have right := congrArg (fun q => (view (selected ex) q []).2 1) eq'
  change (publicName []).2 (1 + (view (selected ex) (Q y) []).1) =
    (publicName []).2 (1 + (atom (selected ex k) []).1) at right
  rw [sel'] at right
  change (power (view (selected ex) (Q x)) (view (selected ex) (Q y)) []).2 0 = true
  rw [left]
  change (publicName []).2 ((0 + (view (selected ex) (Q y) []).1) + (atom (selected ex n) []).1) = true
  rw [sel]
  have comm : ∀ a b : Fin 3, a+b = b+a := by decide
  simpa [publicName,atom,comm] using right

end
end SSH.Bounded.Channel
