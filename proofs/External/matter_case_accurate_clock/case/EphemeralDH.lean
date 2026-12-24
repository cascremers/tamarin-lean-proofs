import External.matter_case_accurate_clock.case.AuthenticatedShares
import TamarinDyLean.ProtocolProofs.DHObservation

namespace MatterCASE.EphemeralDH
set_option maxHeartbeats 1500000
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures DHObservation
open scoped Classical

abbrev Clean (ex : Exe) (pk : Ephemeral.Q) := ¬ ∃ u, ex.trace.actionOccursAt (row "Leak_Eph" [pk]) u
private abbrev Alloc (ex : Exe) (r : Rule) (field : String) (key : Ephemeral.Q) :=
  ∃ σ i, Execution.Fired T ex i r σ ∧ cls (fresh σ field) = key
noncomputable def selected (ex : Exe) (n : FV) := decide (
  (Alloc ex R[7] "iEphsK" (cls (.fresh n)) ∨ Alloc ex R[8] "rEphsK" (cls (.fresh n))) ∧ Clean ex (cls (share (.fresh n))))

def op (f : Tamarin.Semantics.FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "kdf",[ss,_,_] => combine ss zero
  | "aead_enc",[_,msg,_,_] | "aead_dec",[_,msg,_,_] => msg
  | "hmac",_ => zero
  | _,_ => DHObservation.operation f xs

def algebra (atoms : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (atoms n),fun _ => publicName,op⟩

theorem respectsAtoms (atoms : FV → Bool) : (algebra atoms).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3]] ++ dhBasis at he
  simp only [dhBasis,acEqs,dhIdentities,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact mulAssoc ..
  · exact mulComm ..
  · exact powerPower ..
  · exact powerZero ..
  · exact mulZero ..
  · exact mulInv ..
  · rfl

theorem respects (ex : Exe) : (algebra (selected ex)).Respects E := respectsAtoms _

noncomputable abbrev view (ex : Exe) := (algebra (selected ex)).onClass (respects ex)
abbrev Protected (ex : Exe) (m : M) := marked (view ex (cls m)) = true

theorem publicOp (f : Tamarin.Semantics.FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) : Public (op f xs) := by
  unfold op
  split
  · rename_i ss _ _ _
    have h := (all ss (by simp) []).2
    exact fun _ => ⟨rfl,by change (marked ss || false) = false; simp [marked,h]⟩
  · exact all _ (by simp)
  · exact all _ (by simp)
  · exact zeroPublic
  · exact publicOperation _ _ all

theorem freshPublic {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (v : Var) (sort : v.sort = .fresh)
    (exceptI : ∀ {τ j}, Execution.Fired T ex j R[7] τ → cls (σ v) ≠ cls (fresh τ "iEphsK"))
    (exceptR : ∀ {τ j}, Execution.Fired T ex j R[8] τ → cls (σ v) ≠ cls (fresh τ "rEphsK")) :
    Public (view ex (cls (σ v))) := by
  obtain ⟨n,value⟩ := sort ▸ fire.sorted v
  change σ v = .fresh n at value
  have off : selected ex n = false := by
    apply decide_eq_false
    rintro ⟨(⟨τ,j,made,h⟩ | ⟨τ,j,made,h⟩),_⟩
    · exact exceptI made ((congrArg cls value).trans h.symm)
    · exact exceptR made ((congrArg cls value).trans h.symm)
  rw [value]
  change Public (atom (selected ex n))
  rw [off]
  exact atomPublic

theorem otherSlot {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j r r' σ τ}
    (fire : Execution.Fired T ex i r σ) (made : Execution.Fired T ex j r' τ) (x y : TheoryTerm)
    (hx : ⟨"Fr",false,[x]⟩ ∈ r.premises) (hy : ⟨"Fr",false,[y]⟩ ∈ r'.premises)
    (label : String) (right : r'.actions.any (·.name == label) = true) (left : r.actions.all (·.name != label) = true) :
    cls (x.inst σ) ≠ cls (y.inst τ) :=
  fire.separateByAction made valid (by decide +kernel) x y hx hy label right left

theorem observeShare {ex : Exe} {p : Ephemeral.Q} (made : PeerCertificates.Generated ex p) (safe : Clean ex p) :
    view ex p = power publicName (atom true) := by
  rcases made with ⟨τ,j,fire,pk⟩ | ⟨τ,j,fire,pk⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"iEphsK",.fresh⟩
    change fresh τ "iEphsK" = .fresh n at value
    rw [value] at pk
    have on : selected ex n = true := decide_eq_true ⟨.inl ⟨τ,j,fire,congrArg cls value⟩,pk ▸ safe⟩
    rw [← pk]
    change power publicName (atom (selected ex n)) = _
    rw [on]
  · obtain ⟨n,value⟩ := fire.sorted ⟨"rEphsK",.fresh⟩
    change fresh τ "rEphsK" = .fresh n at value
    rw [value] at pk
    have on : selected ex n = true := decide_eq_true ⟨.inr ⟨τ,j,fire,congrArg cls value⟩,pk ▸ safe⟩
    rw [← pk]
    change power publicName (atom (selected ex n)) = _
    rw [on]

theorem shared {ex : Exe} {x y : M} (own : PeerCertificates.Generated ex (cls (share x)))
    (peer : PeerCertificates.Generated ex (cls y)) (ownSafe : Clean ex (cls (share x))) (peerSafe : Clean ex (cls y)) :
    Protected ex (.app "exp" [y,x]) := by
  have a := observeShare own ownSafe
  have b := observeShare peer peerSafe
  have bits := congrArg (fun (f : View) => (f []).2 1) a
  change decide (1 + (view ex (cls x) []).1 = 2) = true at bits
  have weight : (view ex (cls x) []).1 = 1 := by
    have yes := of_decide_eq_true bits
    exact (by decide : ∀ w : Fin 3, 1 + w = 2 → w = 1) _ yes
  change (view ex (cls y) []).2 (0 + (view ex (cls x) []).1) = true
  rw [b,weight]
  rfl

end MatterCASE.EphemeralDH
