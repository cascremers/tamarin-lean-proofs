import Distribution.examples.idbased.Shared.IdBasedIBS4Messages
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
abbrev GS := GSubst FV PV
abbrev Exe := Execution FV PV E
abbrev R := deep.protocolAndDeductionRules
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev Fire (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev P (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev markEvent : GFact FV PV E := ⟨"Once",false,[cls (lit "SIGN")]⟩
def allocated (ex : Exe) (x : C) :=
  ∃ (i : Nat) (hi : i < ex.seq.length), ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises ∧ markEvent ∈ ex.seq[i].1.actions

def target (ex : Exe) (id msg : C) : Target := by
  classical
  exact ⟨id,msg,fun n => decide (allocated ex (cls (.fresh n)))⟩

theorem allocation {ex : Exe} (valid : Valid ex) {i r σ} (f : Fire ex i r σ) {x}
    (used : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises) :
    allocated ex x ↔ markEvent ∈ (r.inst E σ).actions := by
  constructor
  · rintro ⟨j,hj,h,act⟩
    obtain rfl := ex.fresh_consumers_unique valid
      (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (show R.all (fun r => r.conclusions.all (·.name != "Fr")) = true by decide +kernel) r hr) p hp))
      x f.within hj (f.same ▸ used) h
    exact f.same ▸ act
  · intro act
    exact ⟨i,f.within,f.same ▸ used,f.same ▸ act⟩

theorem separation (w : Target) : cls (lit "AUTH") ≠ cls (lit "SIGN") := by
  intro eq
  have bad : false = true := congrArg (hint w) eq
  contradiction

theorem freshBits {ex : Exe} (valid : Valid ex) {i r σ} (f : Fire ex i r σ) (s : String)
    (id msg : C) (used : ⟨"Fr",false,[cls (F σ s)]⟩ ∈ (r.inst E σ).premises) :
    (bits (target ex id msg) (cls (F σ s))).1 =
      flag (Classical.propDecidable (markEvent ∈ (r.inst E σ).actions) |> @decide _ ) := by
  classical
  obtain ⟨n,h⟩ := f.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at h
  rw [h] at used ⊢
  change flag (decide (allocated ex (cls (.fresh n)))) = _
  rw [propext (allocation valid f used)]

abbrev share (x : M) : M := .app "pmult" [x,lit "P"]
def idFlag (x y : C) : Bool := by classical exact decide (x = y)

structure Context where
  ex : Exe
  valid : Valid ex
  id : C
  msg : C
  hiddenUser : ∀ t, ¬ ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),id]⟩ t
  hiddenMaster : ∀ t, ¬ ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  noI : ∀ {i σ}, Fire ex i R[8] σ → cls (V σ "Ini") = id → cls (smI (V σ "resp_share") (V σ "Resp")) ≠ msg
  noR : ∀ {i σ}, Fire ex i R[7] σ → cls (V σ "Resp") = id →
    cls (smR (V σ "ini_share") (share (F σ "b")) (V σ "Ini")) ≠ msg

abbrev Context.w (c : Context) := target c.ex c.id c.msg
def credentials (w : Target) (id pk sk : C) :=
  Safe w id ∧ hint w pk = true ∧ (bits w sk).1 = flag (idFlag id w.identity)

def state (w : Target) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "K",[x] | "In",[x] | "Out",[x] => Safe w x
  | "IB_MasterPrivateKey",[k,x] =>
    (k ≠ cls (lit "SIGN") → Safe w x) ∧ (k = cls (lit "SIGN") → danger w x = true)
  | "IB_Identity",[_,id,_,a,pk,sk] => credentials w id pk sk ∧ Safe w a
  | "St_Ini_1",[_,id,_,_,pk,sk,_,_] => credentials w id pk sk
  | "St_Resp_1",[_,_,_,_,pk,_,_,_,_,_] => hint w pk = true
  | _,_ => True

abbrev Preserves (c : Context) (r : Rule) := ∀ {i σ}, Fire c.ex i r σ →
  (∀ p ∈ r.premises, state c.w (p.inst E σ)) →
  ∀ p ∈ r.conclusions ++ r.actions, state c.w (p.inst E σ)


end
end BP_IBS_4.Signature
