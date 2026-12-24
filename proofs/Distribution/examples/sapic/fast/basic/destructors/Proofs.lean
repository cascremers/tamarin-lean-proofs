/-
  Design document §14 items 31 and 34, D148: `main2` of `examples/sapic/fast/basic/destructors.spthy`
  (a `let` with the destructor `sdec`, renamed `sdec_u`, D72), on Tamarin's translation of the process
  `new k; out(senc(k, '1')); in(x); let y = sdec(k, x) in event Dec(y); out(y) else event Else()`,
  without hypotheses.

  The label theory gives the user symbols `senc_u`/`sdec_u` (equation `sdec_u(k, senc_u(k, m)) = m`, the
  key first) no role, so the proof uses the attacker's knowledge itself (`SapicXKit`): every value it
  knows is safe for the keys `k` of the steps of `new k` (`KSafe`): it contains no key, except as the key
  of `senc_u(k, '1')`. The process outputs `senc_u(k, '1')` and the plaintext `y` of a received
  `senc_u(k, y)`; the attacker applies `sdec_u` only where it reduces (`Signature.canApply`), which for a
  key `k` needs `k`. So a received `x = senc_u(k, y)` (the `let` matched) has `y = '1'`.
-/
import Distribution.examples.sapic.fast.basic.destructors.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicXKit

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX
open Tamarin.Notation

namespace Destructors

#tamarin_disjointness

#sapic_origin_kit

/-! ## Terms -/

theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "sdec_u" [.var 0, .app "senc_u" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl

theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "sdec_u" [.var 0, .app "senc_u" [.var 0, .var 1]], .var 1⟩ := by
  rw [sig_rules_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> simp [h]

/-- `f(args)` is a node, or an equation rewrites it. -/
theorem app_cases (f : String) (args : List Bytes) :
    (sig.reduces f args = false ∧ Tamarin.app sig f args = node f args) ∨
    (∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args)) := by
  unfold Tamarin.app Semantics.Signature.reduces
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => left; simp [sig_ac]
  | some b =>
    right
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact ⟨r, hr, hrw⟩

/-- `sdec_u(k, senc_u(k, m)) = m` (the key first). -/
theorem rewrite_sdecu {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "sdec_u" [.var 0, .app "senc_u" [.var 0, .var 1]], .var 1⟩ f args = some b) :
    ∃ k m, args = [k, node "senc_u" [k, m]] ∧ b = m := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [key, c], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      rcases matchEquationTerm_var h1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
      · simp at hl1
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h3
      have hl2 := matchEquationTerms_length hxs
      match xs, hl2, hxs with
      | [k', m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          rcases matchEquationTerm_var g3 with ⟨hl4, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl4
          exact ⟨key, m, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- The symbols the attacker may apply. -/
theorem name_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f ∈ ["fst", "pair", "sdec_u", "senc_u", "snd"] := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  simp only [Semantics.Signature.isPublic, sig, Semantics.Signature.merge, Semantics.Signature.pairing, List.any_eq_true] at hp
  obtain ⟨s, hs, hsn⟩ := hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsn
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter] at hs
  rcases hs with hs | ⟨hs, -⟩
  · rcases hs with rfl | rfl | rfl <;> simp_all
  · rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem root_ne {r : Semantics.RRule} {g f : String} {ps : List Semantics.EquationTerm} {args : List Bytes} {b : Bytes}
    (hl : r.lhs = .app g ps) (h : r.rewrite? f args = some b) (hne : g ≠ f) : False :=
  hne (rewrite_root hl h)

theorem app_node' {f : String} (hf : f ∉ ["fst", "snd", "sdec_u"]) (xs : List Bytes) :
    Tamarin.app sig f xs = node f xs := by
  rcases app_cases f xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · exfalso
    rcases mem_sig_rules hq with rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; subst this; simp at hf

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs := app_node' (by decide) xs
theorem app_senc (xs : List Bytes) : Tamarin.app sig "senc_u" xs = node "senc_u" xs := app_node' (by decide) xs

/-- A fresh value. -/
theorem fresh_atom (t : Nat) : (freshVec t 1)[0].view? AppF = none := by
  rw [freshVec_get _ _ 0 (by decide)]; exact bytes_disjoint.app_rnd _ _

/-! ## Safe values -/

/-- Values without the keys `Sec`, except as the key of `senc_u(k, '1')`. -/
inductive KSafe (Sec : Bytes → Prop) : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → ¬ Sec b → KSafe Sec b
  | nd (f : String) (args : List Bytes) : (∀ a ∈ args, KSafe Sec a) → KSafe Sec (Tamarin.node f args)
  | enc (k : Bytes) : Sec k → KSafe Sec (Tamarin.node "senc_u" [k, pub "1"])

variable {Sec : Bytes → Prop}

theorem KSafe.inv {f : String} {args : List Bytes} (h : KSafe Sec (node f args)) :
    (∀ a ∈ args, KSafe Sec a) ∨ (f = "senc_u" ∧ ∃ k, args = [k, pub "1"] ∧ Sec k) := by
  generalize hb : node f args = b at h
  cases h with
  | atom b hv _ => rw [← hb, node_view] at hv; cases hv
  | nd f' args' h' => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inl h'
  | enc k hk => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr ⟨rfl, k, rfl, hk⟩

/-- A key is not safe (keys are fresh values). -/
theorem KSafe.not_sec (hSec : ∀ b, Sec b → b.view? AppF = none) {b : Bytes} (h : KSafe Sec b) (hb : Sec b) : False := by
  cases h with
  | atom _ _ hn => exact hn hb
  | nd f args _ => have := hSec _ hb; rw [node_view] at this; cases this
  | enc k _ => have := hSec _ hb; rw [node_view] at this; cases this

/-- **The attacker's rules keep `KSafe`**: decryption needs the key. -/
theorem kSafe_app (hSec : ∀ b, Sec b → b.view? AppF = none) {f : String} {args : List Bytes}
    (h : ∀ a ∈ args, KSafe Sec a) : KSafe Sec (Tamarin.app sig f args) := by
  rcases app_cases f args with ⟨-, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]; exact .nd f args h
  · rcases mem_sig_rules hq with rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
      · rcases (h _ (List.mem_singleton.2 rfl)).inv with hargs | ⟨hf, -⟩
        · exact hargs _ (by simp)
        · simp at hf
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
      · rcases (h _ (List.mem_singleton.2 rfl)).inv with hargs | ⟨hf, -⟩
        · exact hargs _ (by simp)
        · simp at hf
    · obtain ⟨k, m, rfl, hb⟩ := rewrite_sdecu hrw
      rw [hb]
      rcases (h (node "senc_u" [k, m]) (by simp)).inv with hargs | ⟨-, k', he, hk⟩
      · exact hargs _ (by simp)
      · simp only [List.cons.injEq, and_true] at he
        obtain ⟨rfl, -⟩ := he
        exact ((h k (by simp)).not_sec hSec hk).elim

-- `whole_cases` and `base_cases` (D148), proven for this theory
#tamarin_attacker_cases

/-- A message on the network of a prefix of `es` is a message on the network of `es`. -/
theorem net_of_base {es pre : List (Entry Fact Action)} (hp : pre <+: es) {x : Bytes}
    (hx : (build pre).BaseAttackerKnows x) : ∃ i, i < pre.length ∧ es[i]? = some (.net x) := by
  obtain ⟨i, hi⟩ := base_cases hx
  rw [at?_build_net trace_disjoint] at hi
  cases hn : pre[i]? with
  | none => rw [hn] at hi; cases hi
  | some e =>
    rw [hn] at hi
    cases e <;> simp only [Option.bind_some, Entry.net?, Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at hi
    rename_i m
    have hm : m = x := congrArg Network.TracePart.Exec.msg hi
    subst hm
    have hil := (List.getElem?_eq_some_iff.1 hn).1
    exact ⟨i, hil, by rw [getElem?_of_prefix hp hil]; exact hn⟩


/-- The keys: the fresh values of the steps of `new k`. -/
def Key (es : List (Entry Fact Action)) (b : Bytes) : Prop :=
  ∃ p σ hs, StepAt rules es p newk_0_ σ hs ∧ b = newk_0_.«k.1» (freshVec p.length newk_0_.nFresh)

theorem key_fresh (t : Nat) : newk_0_.«k.1» (freshVec t newk_0_.nFresh) = freshValue (t + 0) 32 := by
  dsimp only [newk_0_.«k.1»]; exact freshVec_get _ _ 0 (by decide)

theorem key_atom {es : List (Entry Fact Action)} : ∀ b, Key es b → b.view? AppF = none := by
  rintro b ⟨p, σ, hs, -, rfl⟩; rw [key_fresh]; exact bytes_disjoint.app_rnd _ _

/-- The step after `let y = sdec(k, x)` matched: the process received `senc_u(k, y)` before, for a key `k`. -/
theorem let_chain {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {y k x : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11101 y k x)))) :
    ∃ k' w, w < u ∧ es[w]? = some (.st (.In (node "senc_u" [k', y]))) ∧ Key es k' := by
  obtain ⟨p3, σ3, hs3, hst3, rfl, e3m, -, -⟩ := origin_Let_11101 hes h
  obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst3 rfl
  obtain ⟨p4, σ4, hs4, hst4, rfl, e4p, e4k, e4x⟩ := origin_Let_1111 hes h3
  obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst4 rfl
  obtain ⟨p5, σ5, hs5, hst5, rfl, e5k, e5x⟩ := origin_State_111 hes h4
  obtain ⟨u5, hu5, h5, -⟩ := prem1_linear hst5 rfl
  obtain ⟨u6, hu6, h6, -⟩ := prem0_linear hst5 rfl
  obtain ⟨p6, σ6, hs6, hst6, rfl, e6k⟩ := origin_State_11 hes h6
  obtain ⟨u7, hu7, h7, -⟩ := prem0_linear hst6 rfl
  obtain ⟨p7, σ7, hs7, hst7, rfl, e7k⟩ := origin_State_1 hes h7
  -- the match: `<k, x> = <k', senc_u(k', y)>`
  simp only [Tamarin.tuple, app_pair, app_senc] at e4p
  obtain ⟨-, hargs⟩ := node_inj e4p
  simp only [List.cons.injEq, and_true] at hargs
  refine ⟨σ3.«k.2», u5, by simp at *; omega, ?_, ⟨p7, σ7, hs7, hst7, ?_⟩⟩
  · rw [e5x, hargs.2, e3m] at h5; exact h5
  · rw [e7k, e6k, e5k, hargs.1]

/-- **The attacker's knowledge at every prefix of a trace is `KSafe` for the keys.** -/
theorem knows_safe {es : List (Entry Fact Action)} (hes : ReachableE rules es) :
    ∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) → KSafe (Key es) b := by
  refine knows_prefix_induction (fun pre hp ih b hk => ?_)
  have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) → KSafe (Key es) m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk'
  refine Bytes.AttackerKnows.induction (KSafe (Key es)) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · refine .atom _ (bytes_disjoint.app_lit l) (fun hs => ?_)
      obtain ⟨p, σ, hs', -, he⟩ := hs
      rw [key_fresh] at he
      have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
      simp [Literal.bytesToLiteral_literalToBytes, bytes_disjoint.lit_rnd] at this
    · rcases happ with ⟨f, args, -, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · exact kSafe_app key_atom hargs
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨n, hn, hnet⟩ := net_of_base hp hx
    rcases net_origin hes hnet with ⟨pre', s, hpfx', -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, ho', hpos⟩
    · refine .atom _ (bytes_disjoint.app_rnd _ _) (fun hk => ?_)
      obtain ⟨p, σ, hs', hst', he⟩ := hk
      rw [key_fresh] at he
      exact hst'.fresh_ne_rand (by decide) hpfx' he.symm
    · subst ho'
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, newk_0_, inx_0_11, letysdeckx_0_111, letysdeckx_1_111, letysdeckx_2_111, letysdeckx_3_111, letysdeckx_4_111, eventDecy_0_1111, p_0_111111, eventElse_0_1112, p_0_11121] at ho; done)
      · -- `out(senc(k, '1'))` with the key `k` of `new k`
        simp only [outsenck_0_1, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, e1⟩ := origin_State_1 hes h1
        simp only [outsenck_0_1, List.getElem_cons_zero, app_senc]
        exact .enc _ ⟨p1, σ1, hs1, hst1, e1.symm⟩
      · -- `out(y)`: the plaintext of a received `senc_u(k, y)`, which is `'1'`
        simp only [outy_0_11111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by simp [outy_0_11111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, e1⟩ := origin_State_11111 hes h1
        obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
        obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, e2⟩ := origin_State_1111 hes h2
        obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
        obtain ⟨k', w, hw, hin, hkey⟩ := let_chain hes h3
        have hsafe := known_in (by simp at hu1 hu2 hu3; omega) hin
        simp only [outy_0_11111, List.getElem_cons_zero]
        rcases hsafe.inv with hargs | ⟨-, k'', he, -⟩
        · exact ((hargs k' (by simp)).not_sec key_atom hkey).elim
        · simp only [List.cons.injEq, and_true] at he
          rw [← e1, ← e2, he.2]
          refine .atom _ (bytes_disjoint.app_lit _) (fun hs => ?_)
          obtain ⟨p, σ, hs', -, he'⟩ := hs
          rw [key_fresh] at he'
          have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he'
          simp [pub, Literal.bytesToLiteral_literalToBytes, bytes_disjoint.lit_rnd] at this

/-! ## The lemma -/

/-- **`main2`**: `Dec(y)` follows the match of `let y = sdec(k, x)`: the process received
    `x = senc_u(k, y)` for its key `k`, which the attacker knew; a safe `senc_u(k, y)` has `y = '1'`. -/
theorem main2_proof : main2 := by
  intro tr h _ _ m t ht
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes ht
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, newk_0_, outsenck_0_1, inx_0_11, letysdeckx_0_111, letysdeckx_1_111, letysdeckx_2_111, letysdeckx_3_111, letysdeckx_4_111, outy_0_11111, p_0_111111, eventElse_0_1112, p_0_11121] at hm; done)
  simp only [eventDecy_0_1111, List.mem_singleton, Action.Dec.injEq] at hm
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, e2⟩ := origin_State_1111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst2 rfl
  obtain ⟨k', w, hw, hin, hkey⟩ := let_chain hes h2
  obtain ⟨pre', hpfx, -, hk, -⟩ := in_origin hes hin
  have hsafe := knows_safe hes pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  rcases hsafe.inv with hargs | ⟨-, k'', he, -⟩
  · exact ((hargs k' (by simp)).not_sec key_atom hkey).elim
  · simp only [List.cons.injEq, and_true] at he
    rw [hm, ← e2, he.2]
