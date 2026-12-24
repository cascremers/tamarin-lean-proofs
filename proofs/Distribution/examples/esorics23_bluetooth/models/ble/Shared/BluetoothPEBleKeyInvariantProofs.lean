import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothPEKeyInvariantProofs
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecPEi.Theory

namespace Bluetooth.DH.PE.Ble
open Tamarin.Semantics

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private abbrev base := BluetoothLowEnergyPairing_SecPEiSecPEi.deep

theorem sound (sel : FV → Bool) (marks : FV → Bits) :
    (readout sel marks).Respects base.sig.equations := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Bluetooth.DH.Ble.sound sel _ he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals try rfl
  all_goals first
    | funext p; change xor _ (xor _ _) = xor (xor _ _) _; exact (Bool.xor_assoc ..).symm
    | funext p; change xor _ _ = xor _ _; exact Bool.xor_comm ..
    | funext p; change xor _ false = _; exact Bool.xor_false ..
    | funext p; change xor _ _ = false; exact Bool.xor_self ..

/-- Only the mode choices and their shared user transition vary. -/
abbrev template (chooseI chooseR interact : Rule) : List Rule :=
  [ base.rules[0], base.rules[1], base.rules[2], base.rules[3], base.rules[4],
    chooseI, chooseR, base.rules[7], base.rules[8], base.rules[9],
    base.rules[10], base.rules[11], base.rules[12], base.rules[13], base.rules[14],
    base.rules[15], base.rules[16], base.rules[17], base.rules[18], base.rules[19],
    base.rules[20], base.rules[21], base.rules[22], base.rules[23], base.rules[24],
    base.rules[25], base.rules[26], base.rules[27], base.rules[28], base.rules[29],
    base.rules[30], base.rules[31], base.rules[32], interact, base.rules[34],
    base.rules[35], base.rules[36], base.rules[37], base.rules[38], base.rules[39],
    base.rules[40], base.rules[41] ]

variable {T : Theory} (C : Setup T)
  (eqs : ∀ sel m, (readout sel m).Respects T.sig.equations)
  {ex : Execution FV PV T.sig.equations}

abbrev config := Config.mk C eqs 6

theorem protocol (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {chooseI chooseR interact : Rule} (rules : T.rules = template chooseI chooseR interact)
    (ci : keeps (config C eqs) ex chooseI) (cr : keeps (config C eqs) ex chooseR)
    (action : keeps (config C eqs) ex interact) :
    ∀ r ∈ T.rules, keeps (config C eqs) ex r := by
  intro r hr
  rw [rules] at hr
  repeat' first | exact (List.not_mem_nil hr).elim | obtain rfl | hr := List.mem_cons.mp hr
  · intro _ σ fire early _ _
    let id := obs (T := T) ex σ ⟨"id",.pub⟩
    let cap := obs (T := T) ex σ ⟨"cap",.pub⟩
    change True ∧ Visible early (combine id (combine cap (literal,empty))) ∧ True
    unfold id cap
    rw [pub fire "id",pub fire "cap"]
    exact ⟨trivial,⟨publicPair publicLiteral (publicPair publicLiteral publicLiteral),
      fun _ => clearPair (fun _ => rfl) (clearPair (fun _ => rfl) (fun _ => rfl))⟩,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact ci
  · exact cr
  · intro _ σ fire early _ _
    have h := fresh (config C eqs) valid fire "is" (.tail _ (.head _)) (b := false) rfl
    let x := obs (T := T) ex σ ⟨"is",.fresh⟩
    let pk : Data := (power literal x.1,empty)
    let good := (x.1 []).1 = 1 ∧ Share pk.1 ∧ Public pk.1
    change good ∧ Visible early (combine pk pk) ∧ good ∧ True
    unfold good pk x
    rw [h]
    exact ⟨⟨rfl,rfl,publicShare⟩,⟨publicPair publicShare publicShare,
      fun _ => clearPair (fun _ => rfl) (fun _ => rfl)⟩,⟨rfl,rfl,publicShare⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,pre.1,trivial⟩
  · intro _ σ _ _ pre _
    have result := And.intro pre.1.2.1 (And.intro pre.1.2.2
      (shift pre.1.1 (x := (obs (T := T) ex σ ⟨"n",.msg⟩).1)))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · intro _ σ fire early _ _
    have h := fresh (config C eqs) valid fire "rs" (.tail _ (.head _)) (b := false) rfl
    let x := obs (T := T) ex σ ⟨"rs",.fresh⟩
    let pk : Data := (power literal x.1,empty)
    let good := (x.1 []).1 = 1 ∧ Share pk.1 ∧ Public pk.1
    change good ∧ Visible early (combine pk pk) ∧ good ∧ True
    unfold good pk x
    rw [h]
    exact ⟨⟨rfl,rfl,publicShare⟩,⟨publicPair publicShare publicShare,
      fun _ => clearPair (fun _ => rfl) (fun _ => rfl)⟩,⟨rfl,rfl,publicShare⟩,trivial⟩
  · intro _ σ _ _ pre _
    have result := And.intro pre.1.2.1 (And.intro pre.1.2.2
      (shift pre.1.1 (x := (obs (T := T) ex σ ⟨"n",.msg⟩).1)))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · intro _ σ fire early pre _
    have h := fresh (config C eqs) valid fire "ni" (.tail _ (.tail _ (.head _))) (b := false) rfl
    have mask : Masked (obs (T := T) ex σ ⟨"ni",.fresh⟩) := by
      rw [h]
      exact ⟨publicScalar,rfl⟩
    have visible := firstRound (x := obs (T := T) ex σ ⟨"pkI",.msg⟩)
      (obs (T := T) ex σ ⟨"pkR",.msg⟩) (obs (T := T) ex σ ⟨"passkey",.msg⟩)
      early pre.1.1 pre.1.2.1 mask
    exact ⟨⟨pre.1,pre.2.1,mask⟩,⟨pre.2.1.1,fun _ => mask.2⟩,visible,trivial⟩
  · intro _ σ _ _ pre gate
    obtain ⟨late,prior⟩ := gate _ (.head _) rfl rfl
    exact ⟨⟨late,pre.1.1,pre.1.2.1,prior.2.1.2 trivial⟩,⟨pre.1.2.2.1,fun h => (late h).elim⟩,trivial⟩
  · intro _ σ _ _ pre _
    obtain ⟨late,localView,mask,clear⟩ := pre.1
    have link := clearFirst (x := obs (T := T) ex σ ⟨"pkR",.msg⟩) (y := obs (T := T) ex σ ⟨"pkI",.msg⟩)
      (k := obs (T := T) ex σ ⟨"nr",.msg⟩) mask clear
    exact ⟨⟨late,localView.2.1,fun _ => localView.2.2 link.1⟩,trivial⟩
  · intro _ σ fire _ pre _
    have h := fresh (config C eqs) valid fire "ni" (.tail _ (.head _)) (b := false) rfl
    have pk : Public (obs (T := T) ex σ ⟨"ni",.fresh⟩).1 := by rw [h]; exact publicScalar
    have visible := publicCommit (k := obs (T := T) ex σ ⟨"ni",.fresh⟩)
      (x := obs (T := T) ex σ ⟨"pkI",.msg⟩) (branch (obs (T := T) ex σ ⟨"pkR",.msg⟩).1 zero) pk pre.1.2.1
    have late := pre.1.1
    exact ⟨⟨late,pre.1.2.2 rfl,pk⟩,⟨publicZero,fun h => (late h).elim⟩,
      ⟨visible,fun h => (late h).elim⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,⟨pre.1.2.2,fun h => (pre.1.1 h).elim⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,trivial,pre.1,trivial⟩
  · intro _ σ fire early pre _
    have h := fresh (config C eqs) valid fire "nr" (.tail _ (.tail _ (.head _))) (b := false) rfl
    have mask : Masked (obs (T := T) ex σ ⟨"nr",.fresh⟩) := by
      rw [h]
      exact ⟨publicScalar,rfl⟩
    have visible := firstRound (x := obs (T := T) ex σ ⟨"pkR",.msg⟩)
      (obs (T := T) ex σ ⟨"pkI",.msg⟩) (obs (T := T) ex σ ⟨"passkey",.msg⟩)
      early pre.1.1 pre.1.2.1 mask
    exact ⟨⟨pre.1,pre.2.1,mask,pre.2.2.2.1.2⟩,⟨pre.2.1.1,fun _ => mask.2⟩,visible,trivial⟩
  · intro _ σ _ early pre _
    obtain ⟨localView,mask,nonce,clear⟩ := pre.1
    have late : ¬early := by
      intro h
      have link := clearFirst (x := obs (T := T) ex σ ⟨"pkI",.msg⟩) (y := obs (T := T) ex σ ⟨"pkR",.msg⟩)
        (k := obs (T := T) ex σ ⟨"ni",.msg⟩) mask (clear h)
      exact Bool.noConfusion (link.2.symm.trans (pre.2.1.2 h []))
    exact ⟨⟨late,localView.2.1,fun h => ((by decide : "RespSecPEEndPart1" ≠ "InitSecPEEndPart1") h).elim⟩,⟨nonce.1,fun h => (late h).elim⟩,trivial⟩
  · intro _ σ fire _ pre _
    have h := fresh (config C eqs) valid fire "nr" (.tail _ (.head _)) (b := false) rfl
    have pk : Public (obs (T := T) ex σ ⟨"nr",.fresh⟩).1 := by rw [h]; exact publicScalar
    have visible := publicCommit (k := obs (T := T) ex σ ⟨"nr",.fresh⟩)
      (x := obs (T := T) ex σ ⟨"pkR",.msg⟩) (branch (obs (T := T) ex σ ⟨"pkI",.msg⟩).1 zero) pk pre.1.2.1
    have late := pre.1.1
    exact ⟨⟨late,pk⟩,⟨publicZero,fun h => (late h).elim⟩,
      ⟨visible,fun h => (late h).elim⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,⟨pre.1.2,fun h => (pre.1.1 h).elim⟩,trivial,pre.1,trivial⟩
  · intro _ _ _ _ pre _
    refine ⟨⟨pre.1.1,?_⟩,trivial,trivial⟩
    intro h
    exact Bool.noConfusion ((pre.1.2 h).symm.trans (pre.2.2.2.1.2 h []))
  · exact fun _ _ _ _ pre _ => False.elim pre.1
  · exact fun _ _ _ _ pre _ => ⟨⟨pre.1.1,pre.1.2.1⟩,
      ⟨publicPair publicZero pre.1.2.2,fun h => (pre.1.1 h).elim⟩,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1.1,⟨publicPair publicZero pre.1.2,fun h => (pre.1.1 h).elim⟩,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1.2,trivial,⟨publicLiteral,fun h => (pre.1.1 h).elim⟩,pre.1.2,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,trivial,⟨publicLiteral,fun h => (pre.1 h).elim⟩,trivial,trivial,trivial⟩
  · exact action
  all_goals exact fun _ _ _ _ _ _ => ⟨trivial,trivial⟩

end Bluetooth.DH.PE.Ble
