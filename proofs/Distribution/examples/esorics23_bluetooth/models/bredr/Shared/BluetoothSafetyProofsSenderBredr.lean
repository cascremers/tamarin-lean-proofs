import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsSender
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsOOBBredr

namespace Bluetooth.DH.Sender.Bredr
open Tamarin.Semantics

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private abbrev reference := BluetoothClassicPairing_SecOOBioSecOOBio.deep

theorem compatible (mode : Mode) (mark sel : FV → Bool) : (observer mode mark sel).Respects reference.sig.equations := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Bluetooth.DH.Bredr.sound sel _ he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first
    | rfl | apply mulAssoc | apply mulComm | apply mulZero | apply mulInv
    | apply powerPower | apply powerZero | apply addAssoc | apply addComm | apply addZero | apply addSelf

abbrev system {T : Theory} (C : Setup T) (mode : Mode)
    (eq : ∀ mark sel, (observer mode mark sel).Respects T.sig.equations) : System T :=
  ⟨C,mode,eq,4⟩

theorem protocol {T : Theory} {ex : Execution FV PV T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) (C : Setup T) (mode : Mode)
    (eq : ∀ mark sel, (observer mode mark sel).Respects T.sig.equations)
    (noI : mode.both = true → mode.init = false → ∀ {i σ}, ¬ Execution.Fired T ex i reference.rules[28] σ)
    (noR : mode.both = true → mode.init = true → ∀ {i σ}, ¬ Execution.Fired T ex i reference.rules[29] σ)
    {chooseI chooseR actI actR : Rule}
    (rules : T.rules = Bluetooth.DH.Bredr.template chooseI chooseR actI actR)
    (ci : keeps (system C mode eq) ex chooseI) (cr : keeps (system C mode eq) ex chooseR)
    (ai : keeps (system C mode eq) ex actI) (ar : keeps (system C mode eq) ex actR) :
    ∀ r ∈ T.rules, keeps (system C mode eq) ex r := by
  let S := system C mode eq
  intro r hr
  rw [rules] at hr
  simp only [Bluetooth.DH.Bredr.template,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · intro _ σ fire _ _
    change True ∧ Public (branch ((inspect S ex).eval (σ ⟨"id",.pub⟩)).2
      ((inspect S ex).eval (σ ⟨"cap",.pub⟩)).2) ∧ True
    rw [publicVariable S fire "id",publicVariable S fire "cap"]
    exact ⟨trivial,publicPair publicZero publicZero,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact ci
  · exact cr
  · exact fun _ _ _ _ _ => ⟨trivial,publicPair publicZero publicZero,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,publicPair publicZero publicZero,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ prior _ => False.elim prior.1
  · exact fun _ _ _ prior _ => False.elim prior.1
  · exact ai
  · exact ar
  -- Each output-only transition marks the newly allocated value.
  · intro _ σ fire _ _
    have h := allocation S valid fire "ri" (.tail _ (.tail _ (.head _)))
    have tag : Secret ((inspect S ex).eval (σ ⟨"ri",.fresh⟩)).2 := by rw [h]; rfl
    exact ⟨fun _ => ⟨tag,publicZero⟩,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.2.1),trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.2.1,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.1),trivial⟩
  · intro _ σ fire _ pre
    have pub : Public ((inspect S ex).eval (σ ⟨"ni",.fresh⟩)).2 := by
      rw [allocation S valid fire "ni" (.tail _ (.head _))]; exact publicZero
    exact ⟨pre.1,pub,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.1,trivial,pre.1,trivial⟩
  · intro _ σ fire _ _
    have h := allocation S valid fire "rr" (.tail _ (.tail _ (.head _)))
    have tag : Secret ((inspect S ex).eval (σ ⟨"rr",.fresh⟩)).2 := by rw [h]; rfl
    exact ⟨fun _ => ⟨tag,publicZero⟩,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.2.1),trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.2.1,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.1),trivial⟩
  · intro _ σ fire _ pre
    have pub : Public ((inspect S ex).eval (σ ⟨"nr",.fresh⟩)).2 := by
      rw [allocation S valid fire "nr" (.tail _ (.head _))]; exact publicZero
    exact ⟨trivial,pub,pre.1,trivial,pre.1,trivial⟩
  -- A public confirmation on a marked field implies a protected DH key.
  · intro _ σ _ prior pre
    let k := ((inspect S ex).eval (σ ⟨"dh",.msg⟩)).1
    refine ⟨pre.1,?_,trivial,trivial⟩
    cases side : mode.init with
    | true => exact publicField mode k (pre.1 side).2
    | false =>
      have secure : Secret k := by
        unfold k inspect
        rw [first]
        exact prior.1.1 (by change (!mode.init) = true; rw [side]; rfl)
      exact privateGate mode secure (by rw [side]; rfl)
  · intro _ σ fire _ pre
    let k := ((inspect S ex).eval (σ ⟨"dh",.msg⟩)).1
    have fact := fun h : mode.init = true => protectedKey mode (k := k) (pre.1 h).1 pre.2.1
    have active : mode.both = false := by
      cases side : mode.init with
      | true => exact (fact side).2 side
      | false =>
        cases b : mode.both with
        | false => rfl
        | true => exact False.elim (noI b side fire)
    exact ⟨⟨active,fun h => (fact h).1⟩,trivial,trivial⟩
  · intro _ σ fire prior pre
    let k := ((inspect S ex).eval (σ ⟨"dh",.msg⟩)).1
    have active : mode.both = true → mode.init = false := by
      intro b
      cases side : mode.init with
      | true => exact False.elim (noR b side fire)
      | false => rfl
    refine ⟨⟨active,fun h => (protectedKey mode (k := k) (pre.1 h).1 pre.2.1).1⟩,?_,trivial,trivial⟩
    cases side : mode.init with
    | false => exact publicField mode k (pre.1 side).2
    | true =>
      have secure : Secret k := by
        unfold k inspect
        rw [first]
        exact prior.1.1 side
      exact privateGate mode secure (by cases b : mode.both <;> simp_all)
  all_goals
    intro _ σ fire _ pre
    have id := publicVar fire "idR"
    have flag : (((inspect S ex).eval (σ ⟨"idR",.pub⟩)).1 []).2 2 = true := by
      unfold inspect
      rw [first]
      change (observation (T := T) ex σ ⟨"idR",.pub⟩ []).2 2 = true
      rw [id]; rfl
    let k := ((inspect S ex).eval (σ ⟨"dh",.msg⟩)).1
    let ltk := branch (if (((inspect S ex).eval (σ ⟨"idR",.pub⟩)).1 []).2 2 then k else zero)
      ((inspect S ex).eval (σ ⟨"ni",.fresh⟩)).1
    have same : left ltk = k := by unfold ltk; rw [ite_eq_left flag]; rfl
  · have done := And.intro pre.1.1 (fun h => show Secret (left ltk) by rw [same]; exact pre.1.2 h)
    exact ⟨done,ordinaryCipher mode _ pre.1.1,done,trivial,trivial⟩
  · let actual := branch (left ltk) ((inspect S ex).eval (σ ⟨"ni",.msg⟩)).1
    have keep := fun h => show Secret (left ltk) by rw [same]; exact pre.1.2 h
    have off : mode.both = false := by
      cases b : mode.both with
      | false => rfl
      | true =>
        have side := pre.1.1 b
        exact b.symm.trans <| requiresSender mode (k := actual) side (keep side) pre.2.1
    have done := And.intro off keep
    exact ⟨done,ordinaryCipher mode _ off,done,trivial,trivial⟩

end Bluetooth.DH.Sender.Bredr
