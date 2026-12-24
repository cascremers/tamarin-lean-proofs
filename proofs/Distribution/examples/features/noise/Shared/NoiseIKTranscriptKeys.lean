import Distribution.examples.features.noise.Shared.NoiseIKInitiatorSecrecy
import TamarinDyLean.ProtocolProofs.TupleTags

namespace secrecy_2_IK.Security
open Tamarin.Semantics ConstructorOccurrence
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def digest : Pattern := {
  name := "h", views := fun f => match f.text with
    | "aead" => some (.arg 3)
    | "decrypt" => some (.arg 2)
    | _ => none }

private theorem digestSound (g : Guard E) : (model digest g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private noncomputable def contents (q : C) : C := by
  classical
  exact if h : ∃ m : M, cls (.app "h" [m]) = q then cls h.choose else cls (pub "missing")

private theorem contentsHash (x : M) : contents (cls (.app "h" [x])) = cls x := by
  classical
  let h : ∃ y : M, cls (.app "h" [y]) = cls (.app "h" [x]) := ⟨x,rfl⟩
  rw [contents,dif_pos h]
  exact (List.cons.inj (application_fields digest [h.choose] [x] (digestSound _) h.choose_spec)).1

noncomputable def previousHash (q : C) := MsgE.applySym "fst" [contents q]
noncomputable def lastHashField (q : C) := MsgE.applySym "snd" [contents q]

theorem previousPair (x y : M) : previousHash (cls (transcriptHash x y)) = cls x := by
  unfold previousHash transcriptHash
  rw [contentsHash]
  exact TupleTags.left_pair (by decide +kernel) x y

theorem lastPair (x y : M) : lastHashField (cls (transcriptHash x y)) = cls y := by
  unfold lastHashField transcriptHash
  rw [contentsHash]
  exact TupleTags.right_pair (by decide +kernel) x y

/-- The first flight extends the initial transcript three times. Its initial
hash ends in the responder's static share on both sides. -/
noncomputable abbrev staticField (q : C) := lastHashField (previousHash (previousHash (previousHash q)))

private theorem stripFlight (h a b c : M) :
    staticField (cls (transcriptHash (transcriptHash (transcriptHash h a) b) c)) = lastHashField (cls h) := by
  simp only [staticField,previousPair]

theorem initiatorStaticField {ex i σ} (valid : Valid ex) (accept : Fire ex i R[2] σ) :
    staticField (cls (V σ "hash")) = cls (share (V σ "rs")) := by
  obtain ⟨ep,found,τ,_,_,first,e1⟩ := accept.origin valid R[2].premises[0] (.head _)
  change ep ∈ [(R[1],R[1].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,υ,_,_,_,e0⟩ := first.origin valid R[1].premises[0] (.head _)
  change ep ∈ [(R[0],R[0].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have h1 := congrArg staticField (Option.some.inj (col e1 1))
  have h0 := congrArg lastHashField (Option.some.inj (col e0 1))
  have s1 := Option.some.inj (col e1 6)
  have s0 := Option.some.inj (col e0 4)
  have a : staticField (cls (V σ "hash")) = lastHashField (cls (V τ "hash")) :=
    h1.symm.trans (stripFlight _ _ _ _)
  have b : lastHashField (cls (V τ "hash")) = cls (share (V υ "rs")) :=
    h0.symm.trans (lastPair _ _)
  exact a.trans (b.trans (s0.trans s1))
theorem responderStaticField {ex i σ} (valid : Valid ex) (accept : Fire ex i R[6] σ) :
    staticField (cls (V σ "hash")) = cls (share (F σ "s")) := by
  obtain ⟨ep,found,τ,_,_,first,e1⟩ := accept.origin valid R[6].premises[0] (.head _)
  change ep ∈ [(R[5],R[5].conclusions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,υ,_,_,_,e0⟩ := first.origin valid R[5].premises[0] (.head _)
  change ep ∈ [(R[4],R[4].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have h1 := congrArg staticField (Option.some.inj (col e1 1))
  have h0 := congrArg lastHashField (Option.some.inj (col e0 1))
  have s1 := Option.some.inj (col e1 5)
  have s0 := Option.some.inj (col e0 3)
  have a : staticField (cls (V σ "hash")) = lastHashField (cls (V τ "hash")) :=
    h1.symm.trans (stripFlight _ _ _ _)
  have b : lastHashField (cls (V τ "hash")) = cls (share (F υ "s")) :=
    h0.symm.trans (lastPair _ _)
  have shares : cls (F υ "s") = cls (F σ "s") := s0.trans s1
  exact a.trans (b.trans ((shareClass _).trans ((congrArg publicShare shares).trans (shareClass _).symm)))
end secrecy_2_IK.Security
