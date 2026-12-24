/-
  Helpers for `SapicGjmTimelinessBProofs` (design document §14 item 31): the proof setup, the origin lemmas of
  the state facts that the proof follows back, and the theory's terms.
-/
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace GJMLocks

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origin lemmas of the state facts that the proof follows back (D82, D216)
#tamarin_origin_kit origin_State_1111111 origin_State_111111 origin_State_11111 origin_State_1111 origin_State_111 origin_State_11111111 origin_State_111111111 origin_State_1111111111 origin_State_111111111111 origin_State_1111111111111 origin_State_111111111111111 origin_State_1111111111111111 origin_State_1111111111211 origin_State_11111111112111 origin_State_1111111111211111 origin_State_11111111112111111 origin_State_1111111111111211 origin_State_11111111111112111 origin_State_11111111112111211 origin_State_111111111121112111 origin_State_111111111122121 origin_State_1111111111221211 origin_State_111111111122111 origin_State_1111111111221111 origin_State_1111121111 origin_State_111112111 origin_State_11111211 origin_State_1111122111 origin_State_111112211 origin_State_11111222111111 origin_State_11111222111121 origin_State_211111 origin_Semistate_211111 origin_State_21111 origin_State_2111 origin_State_111111211111 origin_State_11111121111 origin_State_1111112111 origin_State_111111221111 origin_State_11111122111 origin_State_1111112211 origin_State_11111221111 origin_State_111111211111121 origin_State_1111112111111 origin_State_111111221111121 origin_State_1111112211111 same_State_11111111_5

/-! ## Terms -/

theorem hpair (xs : List Bytes) : app sig "pair" xs = node "pair" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (xs : List Bytes) : app sig "sign_u" xs = node "sign_u" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpcs (xs : List Bytes) : app sig "pcs" xs = node "pcs" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem haenc (xs : List Bytes) : app sig "aenc_u" xs = node "aenc_u" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsk (xs : List Bytes) : app sig "sk" xs = node "sk" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hfake (xs : List Bytes) : app sig "fakepcs" xs = node "fakepcs" xs := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tup_cons (x y : Bytes) (ys : List Bytes) : tuple sig (x :: y :: ys) = node "pair" [x, tuple sig (y :: ys)] :=
  hpair _
theorem tup_one (x : Bytes) : tuple sig [x] = x := rfl

theorem pub_ne_node (s : String) (f : String) (as : List Bytes) : (pub s = node f as) ↔ False := by
  constructor
  · intro h
    have h1 : (Literal.bytesToLiteral (node f as) : Option ByteArray) = none := bytes_disjoint.lit_node f as
    rw [← h] at h1
    simp [pub, Literal.bytesToLiteral_literalToBytes] at h1
  · exact False.elim

theorem node_ne_pub (s : String) (f : String) (as : List Bytes) : (node f as = pub s) ↔ False := by
  rw [eq_comm]; exact pub_ne_node s f as

theorem isPub_node (f : String) (as : List Bytes) : isPub (node f as) = false := by
  simp [isPub, bytes_disjoint.lit_node]

/-- A public name is not a node. -/
theorem pubv_ne {x : Bytes} (hx : isPub x = true) {f : String} {as : List Bytes} (h : x = node f as) : False := by
  rw [h, isPub_node] at hx; exact Bool.false_ne_true hx

/-- `msg_simp at h`: an equation of messages, with the free symbols as nodes, split into the equations
    of their arguments (or `False`). -/
scoped macro "msg_simp" " at " h:ident : tactic => `(tactic| (
  simp only [tup_cons, tup_one, hpair, hsign, hpcs, haenc, hpk, hsk, hfake, node_eq_node, List.cons.injEq,
    and_true, true_and, pub_ne_node, node_ne_pub, Tamarin.pub_eq_pub, String.reduceEq, false_and, and_false,
    reduceCtorEq] at $h:ident))

/-! ## Following a process back -/

set_option hygiene false in
/-- `back h => p σ hs h' e hu`: the step `h'` that stored the state fact (premise 0) consumed by step
    `h`, the equalities `e` of its terms with `h`'s, and the position `hu` of the stored fact. -/
scoped macro "back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, $hlt, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111121112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111122121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111221211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111222111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111222111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111221111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112211111 hes _hstu
  clear _hstu))

set_option hygiene false in
/-- `back1 h => p σ hs h' e hu`: as `back`, for the state fact at premise 1 (after `MID_Sender`). -/
scoped macro "back1 " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, -, $hlt, _hstu⟩ := Tamarin.SapicR.premK $h 1 rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111112111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111121112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111122121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111221211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111222111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111222111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111122111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111221111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111221111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112211111 hes _hstu
  clear _hstu))

end GJMLocks
