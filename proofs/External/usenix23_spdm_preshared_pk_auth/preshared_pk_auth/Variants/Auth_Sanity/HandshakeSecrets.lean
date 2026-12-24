import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.SignedRecord
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.DHObservation

namespace spdm_pk_auth.HandshakeSecrets
set_option maxHeartbeats 1500000
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord DHObservation
open scoped Classical

private abbrev Alloc (ex : Exe) (r : Rule) (field : String) (key : SignedRecord.Q) :=
  ∃ σ i, Execution.Fired T ex i r σ ∧ cls (fresh σ field) = key
noncomputable def selected (ex : Exe) (n : FV) := decide (
  Alloc ex R[14] "newPrivKey" (cls (.fresh n)) ∨ Alloc ex R[15] "respPrivKey" (cls (.fresh n)))

/-- The multiset deduction rule may project either component of a union. -/
def bag (a b : View) : View := fun p => (max (a p).1 (b p).1,fun k => (a p).2 k || (b p).2 k)

private theorem bagComm (a b : View) : bag a b = bag b a := by
  funext p
  exact Prod.ext ((by decide : ∀ a b : Fin 3, max a b = max b a) _ _) (funext fun k => Bool.or_comm ..)

private theorem bagAssoc (a b c : View) : bag a (bag b c) = bag (bag a b) c := by
  funext p
  exact Prod.ext ((by decide : ∀ a b c : Fin 3, max a (max b c) = max (max a b) c) _ _ _) (funext fun k => (Bool.or_assoc ..).symm)

theorem bagPublic {a b : View} (ha : Public a) (hb : Public b) : Public (bag a b) := by
  intro p
  exact ⟨by change max (a p).1 (b p).1 = 0; rw [(ha p).1,(hb p).1]; rfl,by simp [bag,(ha p).2,(hb p).2]⟩

theorem bagLeft {a b : View} (h : Public (bag a b)) : Public a := by
  intro p
  have zero := (h p).1
  change max (a p).1 (b p).1 = 0 at zero
  have bit := (h p).2
  change ((a p).2 0 || (b p).2 0) = false at bit
  exact ⟨(by decide : ∀ a b : Fin 3, max a b = 0 → a = 0) _ _ zero,(Bool.or_eq_false_iff.mp bit).1⟩

/-- The model reveals updated traffic secrets under the binstr label.
In a compromised run, keep the DH observation through the handshake and
initial derivation. Otherwise it persists through key updates as well. -/
def op (f : Tamarin.Semantics.FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "union",[a,b] => bag a b
  | "hkdf",[secret,_,label] => if (label []).2 2 then combine secret zero else zero
  | "hmac",[secret,_] => combine secret zero
  | "senc",[msg,_] | "sdec",[msg,_] => msg
  | _,_ => DHObservation.operation f xs

noncomputable def compromised (ex : Exe) := decide (∃ i σ, Execution.Fired T ex i R[31] σ)

def algebra (leak : Bool) (atoms : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (atoms n),fun s => if s = "binstr".toUTF8 then (if leak then zero else publicName) else publicName,op⟩

theorem respectsAtoms (leak : Bool) (atoms : FV → Bool) : (algebra leak atoms).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact bagAssoc ..
    | exact bagComm ..
    | exact mulAssoc ..
    | exact mulComm ..
    | exact powerPower ..
    | exact powerZero ..
    | exact mulZero ..
    | exact mulInv ..

theorem respects (ex : Exe) : (algebra (compromised ex) (selected ex)).Respects E := respectsAtoms _ _

noncomputable abbrev view (ex : Exe) := (algebra (compromised ex) (selected ex)).onClass (respects ex)
abbrev Protected (ex : Exe) (m : Message) := marked (view ex (cls m)) = true

theorem publicOp (f : Tamarin.Semantics.FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) : Public (op f xs) := by
  unfold op
  split
  · exact bagPublic (all _ (by simp)) (all _ (by simp))
  · rename_i ss _ label _
    split
    · have h := (all ss (by simp) []).2
      exact fun _ => ⟨rfl,by change (marked ss || false) = false; simp [marked,h]⟩
    · exact zeroPublic
  · rename_i ss _ _
    have h := (all ss (by simp) []).2
    exact fun _ => ⟨rfl,by change (marked ss || false) = false; simp [marked,h]⟩
  · exact all _ (by simp)
  · exact all _ (by simp)
  · exact publicOperation _ _ all

theorem freshPublic {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (v : Var) (sort : v.sort = .fresh)
    (exceptI : ∀ {τ j}, Execution.Fired T ex j R[14] τ → cls (σ v) ≠ cls (fresh τ "newPrivKey"))
    (exceptR : ∀ {τ j}, Execution.Fired T ex j R[15] τ → cls (σ v) ≠ cls (fresh τ "respPrivKey")) :
    Public (view ex (cls (σ v))) := by
  obtain ⟨n,value⟩ := sort ▸ fire.sorted v
  change σ v = .fresh n at value
  have off : selected ex n = false := by
    apply decide_eq_false
    rintro (⟨τ,j,made,h⟩ | ⟨τ,j,made,h⟩)
    · exact exceptI made ((congrArg cls value).trans h.symm)
    · exact exceptR made ((congrArg cls value).trans h.symm)
  rw [value]
  change Public (atom (selected ex n))
  rw [off]
  exact atomPublic

theorem observed {ex : Exe} {r σ i} (fire : Execution.Fired T ex i r σ) (field : String)
    (which : (r = R[14] ∧ field = "newPrivKey") ∨ (r = R[15] ∧ field = "respPrivKey")) :
    view ex (cls (fresh σ field)) = atom true := by
  obtain ⟨n,value⟩ := fire.sorted ⟨field,.fresh⟩
  change fresh σ field = .fresh n at value
  have yes : selected ex n = true := by
    apply decide_eq_true
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨σ,i,fire,congrArg cls value⟩
    · exact Or.inr ⟨σ,i,fire,congrArg cls value⟩
  rw [value]
  change atom (selected ex n) = _
  rw [yes]

theorem publicShare {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (share (fresh σ n)))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.fresh⟩
  change fresh σ n = .fresh k at value
  rw [value]
  exact sharePublic _

theorem publicVar {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (σ ⟨n,.pub⟩))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.pub⟩
  rw [value]
  change Public (if k = "binstr".toUTF8 then (if compromised ex then zero else publicName) else publicName)
  split
  · split
    · exact zeroPublic
    · exact namePublic
  · exact namePublic

theorem derived {ex : Exe} {x y : Message} (own : view ex (cls x) = atom true)
    (peer : view ex (cls y) = power publicName (atom true)) :
    Protected ex (.app "hmac" [.app "exp" [y,x],.pub "salt_o".toUTF8]) := by
  change (((view ex (cls y) []).2 (0 + (view ex (cls x) []).1)) || false) = true
  rw [own,peer]
  rfl

end spdm_pk_auth.HandshakeSecrets
