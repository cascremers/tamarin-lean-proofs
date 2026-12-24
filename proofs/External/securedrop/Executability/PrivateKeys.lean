import External.securedrop.Executability.CipherFields
import TamarinDyLean.ProtocolProofs.ProjectionBefore
import TamarinDyLean.ProtocolProofs.AllocationCheck

namespace SecureDrop.PrivateKeys
open Tamarin.Semantics GroundExecution Exposure CipherFields
abbrev Exe := Execution FV PV E
abbrev ops (f : FunctionSymbolName) : ArgumentView := (cipherView false f).getD (.primitive (operation f))
abbrev atoms (tag : Nat) (x : FV) : Bits := fun _ => decide (x = tag)

set_option maxHeartbeats 1500000 in
theorem laws (tag : Nat) : (ProjectionFlow.algebra ops (atoms tag)).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

inductive Kind where | passphrase | journalistEphemeral | journalistLongTerm

def Kind.issue : Kind → Rule
  | .passphrase => R[17] | .journalistEphemeral => R[26] | .journalistLongTerm => R[22]
def Kind.release : Kind → Rule
  | .passphrase => R[18] | .journalistEphemeral => R[28] | .journalistLongTerm => R[25]
def Kind.key : Kind → String
  | .passphrase => "passphrase" | .journalistEphemeral => "j_eapke_sk" | .journalistLongTerm => "j_apke_sk"
def Kind.slot : Kind → Nat
  | .passphrase => 0 | .journalistEphemeral => 2 | .journalistLongTerm => 3
def Kind.event : Kind → String
  | .passphrase => "Reveal_Source_APKE" | .journalistEphemeral => "Reveal_Journalist_EAPKE"
  | .journalistLongTerm => "Reveal_Journalist_APKE"

abbrev sourceSecret (x : M) : M := .app "kdf" [pair (lit "apke") x]
def Kind.publicKey : Kind → M → M
  | .passphrase, x => pk (sourceSecret x)
  | _, x => pk x

private abbrev slot (v : Var) : Fact TheoryTerm := ⟨"Fr",false,[.var v]⟩
private abbrev keyVar (k : Kind) : Var := ⟨k.key,.fresh⟩
private theorem atSlot (k : Kind) : k.issue.premises[k.slot]? = some (slot (keyVar k)) := by cases k <;> rfl

private def extra (k : Kind) (r : Rule) (v : Var) :=
  Execution.otherAllocation k.issue (keyVar k) r v ||
  (r.name == k.release.name && v == keyVar k)

def cols (k : Kind) : Columns :=
  [("Challenged",[4,5]),("Client",[2]),("Client_In",[2]),("Client_Out",[2]),("In",[0]),
   ("Journalist_Recv",[2]),("K",[0]),("LongTerm_Journalist_FETCHING_Key",[1]),("LongTerm_Journalist_SIG_Key",[2]),
   ("LongTerm_Newsroom_Key",[1]),("LongTerm_Source_Key",[0,1,2]),("NonPQSecKey",[0]),("Out",[0]),
   ("Server",[2]),("Server_Out",[2]),("Submission",[2])] ++
  (match k with
  | .passphrase => [("Journalist_Ephemeral_Key_Reveal",[1,2]),("LongTerm_Journalist_APKE_Key",[1])]
  | .journalistEphemeral => [("Journalist_Ephemeral_Key_Reveal",[1]),("LongTerm_Journalist_APKE_Key",[1]),("Passphrase",[1])]
  | .journalistLongTerm => [("Journalist_Ephemeral_Key_Reveal",[1,2]),("Passphrase",[1])])

private theorem checked (k : Kind) : rules.all (ProjectionFlow.check ops (cols k) (extra k)) = true := by
  cases k <;> decide +kernel

abbrev Quiet (tr : Tr) (k : Kind) (secret : M) (cutoff : Nat) :=
  ∀ t, t < ((cutoff+1 : Nat) : Rat) → ¬ tr.actionOccursAt (row k.event [cls (k.publicKey secret)]) t

private theorem releaseEvent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind)
    {i σ} (fire : Execution.Fired T ex i k.release σ) :
    ex.trace.actionOccursAt (row k.event [cls (k.publicKey (σ (keyVar k)))]) ((i+1 : Nat) : Rat) := by
  cases k
  · exact (fire.firingAt valid).action R[18].actions[3] (List.getElem_mem ..)
  · exact (fire.firingAt valid).action R[28].actions[0] (List.getElem_mem ..)
  · exact (fire.firingAt valid).action R[25].actions[0] (List.getElem_mem ..)

/-- The fresh passphrase and the two journalist APKE secret keys cannot occur
in a selected input before their corresponding reveal, including when a
different key allocated at the same registration is disclosed. -/
theorem clearBefore {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind)
    {j τ tag} (issued : Execution.Fired T ex j k.issue τ) (value : τ (keyVar k) = .fresh tag)
    {cutoff} (quiet : Quiet ex.trace k (.fresh tag) cutoff)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    ProjectionFlow.Safe (laws tag) (cols k) (p.inst E σ) := by
  apply ProjectionFlow.safeBefore (laws tag) (cols k) (extra k) (checked k) valid _ fire bound p mem
  intro u s ρ before step member v allowed
  simp only [extra,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at allowed
  have sort : v.sort = .fresh := by
    rcases allowed with other | ⟨_,rfl⟩
    · exact Execution.otherAllocation_fresh other
    · rfl
  obtain ⟨n,raw⟩ := (show ∃ n : Nat, ρ v = .fresh n from by have h := step.sorted v; rw [sort] at h; exact h)
  change (ProjectionFlow.algebra ops (atoms tag)).eval (ρ v) = clear
  rw [raw]
  funext path
  apply decide_eq_false
  intro same
  obtain rfl := same
  rcases allowed with other | ⟨name,rfl⟩
  · exact step.otherAllocation_ne issued valid (by decide +kernel) (by cases k <;> rfl)
      (atSlot k) member other (congrArg cls (raw.trans value.symm))
  · have h : s ∈ rules.filter (·.name == k.release.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    have one : rules.filter (·.name == k.release.name) = [k.release] := by cases k <;> rfl
    obtain rfl := List.mem_singleton.mp (one ▸ h)
    have event := releaseEvent valid k step
    rw [raw] at event
    exact quiet _ (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) event

end SecureDrop.PrivateKeys
