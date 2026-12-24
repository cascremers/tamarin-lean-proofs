/-
  Design document §14 item 31, §16 (D70): `order` and `delivery_order` of
  `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` (OPC UA Secure Conversation), on
  Tamarin's translation of the processes, without hypotheses. They build on the proofs of
  `delivery_wo_order` (`SapicROpcUaProofs`) and `all_received_were_sent(_injective)`
  (`SapicROpcUaAuthProofs`).

  Each iteration of `A`'s replicated body runs between `lock <a, b>` and `unlock <a, b>`: the step
  `lockab` generates a fresh lock value `l` (action `Lock_0('0', l, <a, b>)`), and every later step of
  the iteration carries `l` in its state fact (`Seq_Sent`, `Sent`, the output, `Unlock_0('0', l, <a, b>)`).
  The fresh `l` makes these steps unique (the origin kit's `unique_lock`). `B`'s iterations do the same
  with `lock <b, a>` (`Lock_1`, `Unlock_1`, `Seq_Recv`, `Recv`).

  * **The lock argument** (`a_order`, `b_order`): two iterations of `A` for the same `a`, `b` whose
    `Seq_Sent` come in one order log their `Sent` in the same order. By the restriction `locking_0`,
    the iteration that locks first unlocks before the other locks; its unlock comes after its `Sent`
    (the unlock step consumes the state that the `Sent` step stored, through the output step), and the
    other's `Seq_Sent` after its lock. The same for `B` with `locking_1`, `Seq_Recv` and `Recv`.
  * **The counters as multisets** (`no_grow`, `no_grow2`): by `A_Counter_Increases`, a later
    `Seq_Sent(a, b, s2)` has `s2 = dif + s1`, and by `B_Counter_Counter_Increases` the same for
    `Seq_Recv`. A union of normal forms has as many elements as its parts together, so `s = d + s` and
    `s = d' + (d + s)` are impossible.
  * **Sequence numbers link the two roles**: `B` receives `m` with the sequence number `seq` of the
    `A` iteration that generated `m` (`seqAt`, from the encryption predicate of `kEnc`).
  * `order`: two `Recv(A, B, m)`, `Recv(A, B, m2)` at `i < j` have their `Seq_Recv` in that order
    (`b_order`), so `s2 = dif + s1`. On `A`'s side the iteration of `m2` cannot come first (it would
    give `s1 = dif' + s2`), nor be the same (`m = m2` is received once, by injectivity), so `A`'s
    `Seq_Sent` of `m` comes first, and so does its `Sent` (`a_order`).
  * `delivery_order`: `Sent(A, B, m)`, `Sent(A, B, m2)` at `i < j` have their `Seq_Sent` in that
    order (`a_order`), so `s2 = dif + s1`; `delivery_wo_order` gives their `Recv`, whose `Seq_Recv`
    carry `s1` and `s2`, which can only come in that order, and so do the `Recv` (`b_order`).
-/
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Theory
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.SapicROpcUaProofs
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.SapicROpcUaAuthProofs
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace OPC_UA_Secure_Communication

namespace OrderKit

/-! ## Multisets: a counter does not repeat -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem union_arity : (sig.funs.filter (fun s => s.name == "union")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "union" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => rhsSimple r.rhs) = true := by decide

theorem ugood {b : Bytes} (h : IsNormal sig b) : UGood b :=
  normal_ugood bytes_disjoint sig_multiset sig_dh sig_xor sig_union_arity rhs_simple h

theorem union_normal {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y) :
    IsNormal sig union(x, y) :=
  .app "union" [x, y] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hx, hy])

theorem args_pos {b : Bytes} (h : UGood b) : 1 ≤ (unionArgs b).length := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · omega

/-- The elements of a union of two good values. -/
theorem union_args {x y : Bytes} (hx : UGood x) (hy : UGood y) :
    (unionArgs (mkUnion [x, y])).Perm (unionArgs x ++ unionArgs y) := by
  have hl : 2 ≤ (unionArgs x).length + (unionArgs y).length := by
    have := args_pos hx; have := args_pos hy; omega
  have hp := List.mergeSort_perm (unionArgs x ++ unionArgs y) (fun a b => compare a b != .gt)
  unfold mkUnion
  have hf : [x, y].flatMap unionArgs = unionArgs x ++ unionArgs y := by simp
  rw [hf]
  generalize (unionArgs x ++ unionArgs y).mergeSort (fun a b => compare a b != .gt) = s at hp
  rcases s with _ | ⟨w, _ | ⟨w', rest⟩⟩
  · have := hp.length_eq; simp only [List.length_append, List.length_nil] at this; omega
  · have := hp.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  · show (unionArgs (node "union" (w :: w' :: rest))).Perm _
    rw [unionArgs_union]; exact hp

/-- A union of normal forms has the elements of both. -/
theorem len_union {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y) :
    (unionArgs union(x, y)).length = (unionArgs x).length + (unionArgs y).length := by
  rw [app_union, (union_args (ugood hx) (ugood hy)).length_eq, List.length_append]

/-- **`s = d + s` is impossible** for normal forms. -/
theorem no_grow {s d : Bytes} (hs : IsNormal sig s) (hd : IsNormal sig d) (h : s = union(d, s)) : False := by
  have e := congrArg (fun b => (unionArgs b).length) h
  simp only [len_union hd hs] at e
  have := args_pos (ugood hd)
  omega

/-- **`s = d' + (d + s)` is impossible** for normal forms. -/
theorem no_grow2 {s d d' : Bytes} (hs : IsNormal sig s) (hd : IsNormal sig d) (hd' : IsNormal sig d')
    (h : s = union(d', union(d, s))) : False := by
  have e := congrArg (fun b => (unionArgs b).length) h
  simp only [len_union hd' (union_normal hd hs), len_union hd hs] at e
  have := args_pos (ugood hd)
  omega

/-! ## Steps of an iteration -/

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [MessageIDRule, Init, A_0_111111, p_1_1111111, lockab_0_11111111, incseq_0_111111111, eventSeqSentabseq_0_1111111111, eventSentabm_0_111111111111, outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111, unlockab_0_11111111111111, p_1_, B_0_111112, p_1_1111121, lockba_0_11111211, inrMHSHsencseqmpadxmackEnc_0_111112111, ifxmacmacMHSHseqmpadkSign_0_1111121111, eventSeqRecvabseq_0_11111211111, eventRecvabm_0_111112111111, unlockba_0_1111121111111, ifxmacmacMHSHseqmpadkSign_1_1111121111] at $hm:ident; done)))

set_option hygiene false in
/-- `sapic_back h => p σ hs h' hE hlt`: the step `h'` that stored the state fact that step `h`
    consumed (premise 0), the equalities `hE` of its terms with `h`'s, and its earlier event `hlt`. -/
local macro "sapic_back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, _hu, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111111 hes _hstu
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))

section Steps

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- **`A`'s `Seq_Sent` step comes after its lock**: the step `lockab` of its iteration logged
    `Lock_0('0', l, <a, b>)` at an earlier event, with `l` the iteration's lock value. -/
theorem seqSent_lock {pH : List (Entry Fact Action)} {σH : eventSeqSentabseq_0_1111111111.Vars} {hsH : List Nat}
    (hH : StepAt rules es pH eventSeqSentabseq_0_1111111111 σH hsH) :
    ∃ t, t < pH.length + 1 ∧
      ActionAt (build es) t (LAction.user (Action.Lock_0 (pub "0") σH.lock ⟪σH.«a.1», σH.«b.1»⟫)) ∧
      ActionAt (build es) t (LAction.user (Action.Lock (pub "0") σH.lock ⟪σH.«a.1», σH.«b.1»⟫)) := by
  sapic_back hH => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  have a1 := act_of_step trace_disjoint h2
    (a := Action.Lock_0 (pub "0") (lockab_0_11111111.lock (freshVec p2.length lockab_0_11111111.nFresh))
      ⟪σ2.«a.1», σ2.«b.1»⟫) (by simp [lockab_0_11111111])
  have a2 := act_of_step trace_disjoint h2
    (a := Action.Lock (pub "0") (lockab_0_11111111.lock (freshVec p2.length lockab_0_11111111.nFresh))
      ⟪σ2.«a.1», σ2.«b.1»⟫) (by simp [lockab_0_11111111])
  simp only [e2, e1] at a1 a2
  refine ⟨_, ?_, a1, a2⟩
  simp only [eventSeqSentabseq_0_1111111111, incseq_0_111111111, lockab_0_11111111] at l1 l2 ⊢
  omega

/-- **`A`'s unlock comes after its `Sent`**: a step that logs `Unlock_0('0', l, x)` consumed (through
    the output step) the state stored by a `Sent` step with lock value `l`. -/
theorem unlock_sent {u : Nat} {p l x : Bytes}
    (hU : ActionAt (build es) u (LAction.user (Action.Unlock_0 p l x))) :
    ∃ pK σK hsK, StepAt rules es pK eventSentabm_0_111111111111 σK hsK ∧ σK.lock = l ∧ pK.length < u := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  sapic_cases hU' hmU
  simp only [unlockab_0_11111111111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Unlock_0.injEq] at hmU
  obtain ⟨-, rfl, -⟩ := hmU
  sapic_back hU' => p1 σ1 hs1 h1 e1 l1
  obtain ⟨u2, l2, hst2, -⟩ := prem1_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111111111111 hes hst2
  refine ⟨p2, σ2, hs2, h2, by simp only [e2, e1], ?_⟩
  simp only [unlockab_0_11111111111111, outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111,
    eventSentabm_0_111111111111] at l1 l2 ⊢
  omega

/-- **`A`'s `Sent` step comes after the `Seq_Sent` step of its iteration** (the one with its lock
    value), which stored the fresh `m` and the sequence number it sends. -/
theorem sent_seqSent {pK : List (Entry Fact Action)} {σK : eventSentabm_0_111111111111.Vars}
    {hsK : List Nat} (hK : StepAt rules es pK eventSentabm_0_111111111111 σK hsK) :
    ∃ pH σH hsH, StepAt rules es pH eventSeqSentabseq_0_1111111111 σH hsH ∧ σH.lock = σK.lock ∧
      σH.«a.1» = σK.«a.1» ∧ σH.«b.1» = σK.«b.1» ∧ σH.«seq.1» = σK.«seq.1» ∧
      eventSeqSentabseq_0_1111111111.«m.1» (freshVec pH.length eventSeqSentabseq_0_1111111111.nFresh) = σK.«m.1» ∧
      pH.length + 1 < pK.length ∧
      (eventSentabm_0_111111111111.instAt σK hsK pK.length).linear[0]? =
        some (pH.length + eventSeqSentabseq_0_1111111111.nFresh + 1 + 0) := by
  obtain ⟨u, hu, hstu, hlu⟩ := prem0_linear hK rfl
  obtain ⟨pH, σH, hsH, hH, rfl, eH⟩ := origin_State_111111111111 hes hstu
  obtain ⟨-, -, -, h3, h4, h5, -, -, h8, h9⟩ := eH
  refine ⟨pH, σH, hsH, hH, h3, h4, h5, h9, h8, ?_, hlu⟩
  simp only [eventSeqSentabseq_0_1111111111] at hu
  omega

/-- Two lock actions at one event are those of one `lockab` step: the same lock value. -/
theorem lock_same {t : Nat} {l l' x x' : Bytes}
    (h1 : ActionAt (build es) t (LAction.user (Action.Lock_0 (pub "0") l x)))
    (h2 : ActionAt (build es) t (LAction.user (Action.Lock (pub "0") l' x'))) : l = l' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hmS⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  sapic_cases hS hmS
  simp only [lockab_0_11111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Lock_0.injEq, Action.Lock.injEq] at hmS hm2
  rw [hmS.2.1, hm2.2.1]

/-- **The lock argument for `A`**: of two iterations for the same `a`, `b`, the one whose `Seq_Sent`
    comes first also logs its `Sent` first. -/
theorem a_order (hl : LinearE es) (hlock : locking_0 (build es))
    {pH1 pH2 : List (Entry Fact Action)} {σH1 σH2 : eventSeqSentabseq_0_1111111111.Vars} {hsH1 hsH2 : List Nat}
    (hH1 : StepAt rules es pH1 eventSeqSentabseq_0_1111111111 σH1 hsH1)
    (hH2 : StepAt rules es pH2 eventSeqSentabseq_0_1111111111 σH2 hsH2)
    {pK1 pK2 : List (Entry Fact Action)} {σK1 σK2 : eventSentabm_0_111111111111.Vars} {hsK1 hsK2 : List Nat}
    (hK1 : StepAt rules es pK1 eventSentabm_0_111111111111 σK1 hsK1)
    (hK2 : StepAt rules es pK2 eventSentabm_0_111111111111 σK2 hsK2)
    (hk1 : σK1.lock = σH1.lock) (hk2 : σK2.lock = σH2.lock)
    (ha : σH1.«a.1» = σH2.«a.1») (hb : σH1.«b.1» = σH2.«b.1»)
    (hlt : pH1.length < pH2.length) : pK1.length < pK2.length := by
  -- each `Sent` step comes after the `Seq_Sent` step of its iteration
  have after : ∀ {pH : List (Entry Fact Action)} {σH : eventSeqSentabseq_0_1111111111.Vars} {hsH : List Nat}
      {pK : List (Entry Fact Action)} {σK : eventSentabm_0_111111111111.Vars} {hsK : List Nat},
      StepAt rules es pH eventSeqSentabseq_0_1111111111 σH hsH →
      StepAt rules es pK eventSentabm_0_111111111111 σK hsK → σK.lock = σH.lock → pH.length + 1 < pK.length := by
    intro pH σH hsH pK σK hsK hH hK hk
    obtain ⟨pH', σH', hsH', hH', e1, -, -, -, -, hlt', -⟩ := sent_seqSent hes hK
    have := eventSeqSentabseq_0_1111111111.unique_lock hes hl hH hH' (by rw [e1, hk])
    omega
  have hK1a := after hH1 hK1 hk1
  have hK2a := after hH2 hK2 hk2
  obtain ⟨t1, ht1, hL1, hL1'⟩ := seqSent_lock hes hH1
  obtain ⟨t2, ht2, hL2', hL2⟩ := seqSent_lock hes hH2
  rw [← ha, ← hb] at hL2 hL2'
  rcases hlock _ _ _ _ _ _ _ ⟨hL1, hL2⟩ with (⟨-, u, hU⟩ | h21) | heq
  · -- iteration 1 unlocks after its `Sent` and before iteration 2 locks
    obtain ⟨⟨⟨⟨⟨hu, -⟩, hu2⟩, -⟩, -⟩, -⟩ := hU
    obtain ⟨pK, σK, hsK, hK, hkl, hKu⟩ := unlock_sent hes hu
    have := eventSentabm_0_111111111111.unique_lock hes hl hK hK1 (by rw [hkl, hk1])
    omega
  · -- iteration 2 would unlock after its `Sent` and before iteration 1 locks
    rcases hlock _ _ _ _ _ _ _ ⟨hL2', hL1'⟩ with (⟨-, u, hU⟩ | h12) | heq
    · obtain ⟨⟨⟨⟨⟨hu, -⟩, hu1⟩, -⟩, -⟩, -⟩ := hU
      obtain ⟨pK, σK, hsK, hK, hkl, hKu⟩ := unlock_sent hes hu
      have := eventSentabm_0_111111111111.unique_lock hes hl hK hK2 (by rw [hkl, hk2])
      omega
    · omega
    · omega
  · -- one lock step: one lock value, one iteration
    subst heq
    have := eventSeqSentabseq_0_1111111111.unique_lock hes hl hH1 hH2 (lock_same hes hL1 hL2)
    omega

/-! ### `B`'s iterations -/

/-- **`B`'s `Seq_Recv` step comes after its lock** `Lock_1('1', l, <b, a>)`. -/
theorem seqRecv_lock {pG : List (Entry Fact Action)} {σG : eventSeqRecvabseq_0_11111211111.Vars} {hsG : List Nat}
    (hG : StepAt rules es pG eventSeqRecvabseq_0_11111211111 σG hsG) :
    ∃ t, t < pG.length ∧
      ActionAt (build es) t (LAction.user (Action.Lock_1 (pub "1") σG.«lock.1» ⟪σG.«b.1», σG.«a.1»⟫)) ∧
      ActionAt (build es) t (LAction.user (Action.Lock (pub "1") σG.«lock.1» ⟪σG.«b.1», σG.«a.1»⟫)) := by
  sapic_back hG => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  have a1 := act_of_step trace_disjoint h3
    (a := Action.Lock_1 (pub "1") (lockba_0_11111211.«lock.1» (freshVec p3.length lockba_0_11111211.nFresh))
      ⟪σ3.«b.1», σ3.«a.1»⟫) (by simp [lockba_0_11111211])
  have a2 := act_of_step trace_disjoint h3
    (a := Action.Lock (pub "1") (lockba_0_11111211.«lock.1» (freshVec p3.length lockba_0_11111211.nFresh))
      ⟪σ3.«b.1», σ3.«a.1»⟫) (by simp [lockba_0_11111211])
  simp only [e3, e2, e1] at a1 a2
  refine ⟨_, ?_, a1, a2⟩
  simp only [eventSeqRecvabseq_0_11111211111, ifxmacmacMHSHseqmpadkSign_0_1111121111,
    inrMHSHsencseqmpadxmackEnc_0_111112111, lockba_0_11111211] at l1 l2 l3 ⊢
  omega

/-- **`B`'s unlock comes after its `Recv`**: a step that logs `Unlock_1('1', l, x)` consumed the
    state stored by a `Recv` step with lock value `l`. -/
theorem unlock_recv {u : Nat} {p l x : Bytes}
    (hU : ActionAt (build es) u (LAction.user (Action.Unlock_1 p l x))) :
    ∃ pK σK hsK, StepAt rules es pK eventRecvabm_0_111112111111 σK hsK ∧ σK.«lock.1» = l ∧ pK.length < u := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  sapic_cases hU' hmU
  simp only [unlockba_0_1111121111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Unlock_1.injEq] at hmU
  obtain ⟨-, rfl, -⟩ := hmU
  sapic_back hU' => p1 σ1 hs1 h1 e1 l1
  refine ⟨p1, σ1, hs1, h1, by simp only [e1], ?_⟩
  simp only [unlockba_0_1111121111111, eventRecvabm_0_111112111111] at l1 ⊢
  omega

/-- **`B`'s `Recv` step comes after the `Seq_Recv` step of its iteration**, whose stored state it
    consumes. -/
theorem recv_seqRecv {pK : List (Entry Fact Action)} {σK : eventRecvabm_0_111112111111.Vars}
    {hsK : List Nat} (hK : StepAt rules es pK eventRecvabm_0_111112111111 σK hsK) :
    ∃ pG σG hsG, StepAt rules es pG eventSeqRecvabseq_0_11111211111 σG hsG ∧ σG.«lock.1» = σK.«lock.1» ∧
      σG.«a.1» = σK.«a.1» ∧ σG.«b.1» = σK.«b.1» ∧ σG.«m.2» = σK.«m.2» ∧ pG.length < pK.length ∧
      (eventRecvabm_0_111112111111.instAt σK hsK pK.length).linear[0]? =
        some (pG.length + eventSeqRecvabseq_0_11111211111.nFresh + 1 + 0) := by
  obtain ⟨u, hu, hstu, hlu⟩ := prem0_linear hK rfl
  obtain ⟨pG, σG, hsG, hG, rfl, eG⟩ := origin_State_111112111111 hes hstu
  obtain ⟨-, -, -, -, -, h5, h6, -, -, h9, -, -, h12, -⟩ := eG
  refine ⟨pG, σG, hsG, hG, h9, h5, h6, h12, ?_, hlu⟩
  simp only [eventSeqRecvabseq_0_11111211111] at hu
  omega

/-- Two lock actions of `B` at one event are those of one `lockba` step: the same lock value. -/
theorem lock_same_b {t : Nat} {l l' x x' : Bytes}
    (h1 : ActionAt (build es) t (LAction.user (Action.Lock_1 (pub "1") l x)))
    (h2 : ActionAt (build es) t (LAction.user (Action.Lock (pub "1") l' x'))) : l = l' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hmS⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  sapic_cases hS hmS
  simp only [lockba_0_11111211, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Lock_1.injEq, Action.Lock.injEq] at hmS hm2
  rw [hmS.2.1, hm2.2.1]

/-- **The lock argument for `B`**: of two iterations for the same `a`, `b`, the one whose `Seq_Recv`
    comes first also logs its `Recv` first. -/
theorem b_order (hl : LinearE es) (hlock : locking_1 (build es))
    {pG1 pG2 : List (Entry Fact Action)} {σG1 σG2 : eventSeqRecvabseq_0_11111211111.Vars} {hsG1 hsG2 : List Nat}
    (hG1 : StepAt rules es pG1 eventSeqRecvabseq_0_11111211111 σG1 hsG1)
    (hG2 : StepAt rules es pG2 eventSeqRecvabseq_0_11111211111 σG2 hsG2)
    {pK1 pK2 : List (Entry Fact Action)} {σK1 σK2 : eventRecvabm_0_111112111111.Vars} {hsK1 hsK2 : List Nat}
    (hK1 : StepAt rules es pK1 eventRecvabm_0_111112111111 σK1 hsK1)
    (hK2 : StepAt rules es pK2 eventRecvabm_0_111112111111 σK2 hsK2)
    (hk1 : σK1.«lock.1» = σG1.«lock.1») (hk2 : σK2.«lock.1» = σG2.«lock.1»)
    (ha : σG1.«a.1» = σG2.«a.1») (hb : σG1.«b.1» = σG2.«b.1»)
    (hlt : pG1.length < pG2.length) : pK1.length < pK2.length := by
  -- each `Recv` step comes after the `Seq_Recv` step of its iteration
  have after : ∀ {pG : List (Entry Fact Action)} {σG : eventSeqRecvabseq_0_11111211111.Vars} {hsG : List Nat}
      {pK : List (Entry Fact Action)} {σK : eventRecvabm_0_111112111111.Vars} {hsK : List Nat},
      StepAt rules es pG eventSeqRecvabseq_0_11111211111 σG hsG →
      StepAt rules es pK eventRecvabm_0_111112111111 σK hsK → σK.«lock.1» = σG.«lock.1» → pG.length < pK.length := by
    intro pG σG hsG pK σK hsK hG hK hk
    obtain ⟨pG', σG', hsG', hG', e1, -, -, -, hlt', -⟩ := recv_seqRecv hes hK
    have := eventSeqRecvabseq_0_11111211111.«unique_lock.1» hes hl hG hG' (by rw [e1, hk])
    omega
  have hK1a := after hG1 hK1 hk1
  have hK2a := after hG2 hK2 hk2
  obtain ⟨t1, ht1, hL1, hL1'⟩ := seqRecv_lock hes hG1
  obtain ⟨t2, ht2, hL2', hL2⟩ := seqRecv_lock hes hG2
  rw [← ha, ← hb] at hL2 hL2'
  rcases hlock _ _ _ _ _ _ _ ⟨hL1, hL2⟩ with (⟨-, u, hU⟩ | h21) | heq
  · -- iteration 1 unlocks after its `Recv` and before iteration 2 locks
    obtain ⟨⟨⟨⟨⟨hu, -⟩, hu2⟩, -⟩, -⟩, -⟩ := hU
    obtain ⟨pK, σK, hsK, hK, hkl, hKu⟩ := unlock_recv hes hu
    have := eventRecvabm_0_111112111111.«unique_lock.1» hes hl hK hK1 (by rw [hkl, hk1])
    omega
  · -- iteration 2 would unlock after its `Recv` and before iteration 1 locks
    rcases hlock _ _ _ _ _ _ _ ⟨hL2', hL1'⟩ with (⟨-, u, hU⟩ | h12) | heq
    · obtain ⟨⟨⟨⟨⟨hu, -⟩, hu1⟩, -⟩, -⟩, -⟩ := hU
      obtain ⟨pK, σK, hsK, hK, hkl, hKu⟩ := unlock_recv hes hu
      have := eventRecvabm_0_111112111111.«unique_lock.1» hes hl hK hK2 (by rw [hkl, hk2])
      omega
    · omega
    · omega
  · -- one lock step: one lock value, one iteration
    subst heq
    have := eventSeqRecvabseq_0_11111211111.«unique_lock.1» hes hl hG1 hG2 (lock_same_b hes hL1 hL2)
    omega

/-! ### From the actions to the steps -/

/-- **A `Sent(a, b, m)`**: its step, and the `Seq_Sent(a, b, seq)` step of its iteration (same lock
    value), whose fresh value is `m` and whose event is right after it. -/
theorem sent_full {a b m : Bytes} {k : Nat} (hk : ActionAt (build es) k (LAction.user (Action.Sent a b m))) :
    ∃ pH σH hsH pK σK hsK, StepAt rules es pH eventSeqSentabseq_0_1111111111 σH hsH ∧
      StepAt rules es pK eventSentabm_0_111111111111 σK hsK ∧ k = pK.length ∧ σK.lock = σH.lock ∧
      σH.«a.1» = a ∧ σH.«b.1» = b ∧ m = freshAt pH.length ∧
      (eventSentabm_0_111111111111.instAt σK hsK pK.length).linear[0]? =
        some (pH.length + eventSeqSentabseq_0_1111111111.nFresh + 1 + 0) ∧
      ActionAt (build es) (pH.length + 1) (LAction.user (Action.Seq_Sent a b σH.«seq.1»)) := by
  obtain ⟨pK, r, σK, hsK, hK, rfl, hm⟩ := step_of trace_disjoint hes hk
  sapic_cases hK hm
  simp only [eventSentabm_0_111111111111, List.mem_singleton, Action.Sent.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  obtain ⟨pH, σH, hsH, hH, e1, e2, e3, -, e5, -, hlu⟩ := sent_seqSent hes hK
  have hm : eventSeqSentabseq_0_1111111111.«m.1» (freshVec pH.length eventSeqSentabseq_0_1111111111.nFresh) =
      freshAt pH.length := freshVec_get pH.length 1 0 (by decide)
  have hact := act_of_step trace_disjoint hH (a := Action.Seq_Sent σH.«a.1» σH.«b.1» σH.«seq.1»)
    (by simp [eventSeqSentabseq_0_1111111111])
  rw [e2, e3] at hact
  exact ⟨pH, σH, hsH, pK, σK, hsK, hH, hK, by simp [eventSentabm_0_111111111111], e1.symm, e2, e3,
    by rw [← e5, hm], hlu, hact⟩

/-- **A `Recv(a, b, t)`**: its step, and the `Seq_Recv(a, b, seq)` step of its iteration (same lock
    value), whose stored state says that `t` is the fresh value of a step that logged
    `Seq_Sent(a, b, seq)` (`seqAt`, from the invariant of `SapicROpcUaAuthProofs`). -/
theorem recv_full {trP : ProofTrace} (htr : trP.erase = build es) (hinv : trP.Invariant) {a b t : Bytes} {i : Nat}
    (hi : ActionAt (build es) i (LAction.user (Action.Recv a b t))) :
    ∃ pG σG hsG pR σR hsR, StepAt rules es pG eventSeqRecvabseq_0_11111211111 σG hsG ∧
      StepAt rules es pR eventRecvabm_0_111112111111 σR hsR ∧ i = pR.length ∧ σR.«lock.1» = σG.«lock.1» ∧
      σG.«a.1» = a ∧ σG.«b.1» = b ∧
      (eventRecvabm_0_111112111111.instAt σR hsR pR.length).linear[0]? =
        some (pG.length + eventSeqRecvabseq_0_11111211111.nFresh + 1 + 0) ∧
      ActionAt (build es) pG.length (LAction.user (Action.Seq_Recv a b σG.«seq.2»)) ∧
      seqAt a b σG.«seq.2» t (build es) := by
  obtain ⟨pR, r, σR, hsR, hR, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hR hm
  simp only [eventRecvabm_0_111112111111, List.mem_singleton, Action.Recv.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  obtain ⟨pG, σG, hsG, hG, e1, e2, e3, e4, -, hlu⟩ := recv_seqRecv hes hR
  obtain ⟨u', -, hstu', -⟩ := prem0_linear hG rfl
  have hat : (trP.erase.at? u' : Option (StE Fact)) = some ⟨LFact.user (Fact.State_11111211111 σG.prog_1
      σG.prog_11111211 σG.prog_1111121111 σG.«MH.1» σG.«SH.1» σG.«a.1» σG.«b.1» σG.«kEnc.1» σG.«kSign.1»
      σG.«lock.1» σG.«pad.1» σG.«xmac.1» σG.«m.2» σG.«seq.2»)⟩ := by
    rw [htr, at?_build_st (hd := trace_disjoint), hstu']; rfl
  obtain ⟨-, hsq⟩ := stored_inv hinv hat
  have hsq' := seqAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP u')) hsq
  rw [htr] at hsq'
  have hact := act_of_step trace_disjoint hG (a := Action.Seq_Recv σG.«a.1» σG.«b.1» σG.«seq.2»)
    (by simp [eventSeqRecvabseq_0_11111211111])
  rw [e2, e3] at hact hsq'
  rw [e4] at hsq'
  exact ⟨pG, σG, hsG, pR, σR, hsR, hG, hR, by simp [eventRecvabm_0_111112111111], e1.symm, e2, e3, hlu,
    by simpa [eventSeqRecvabseq_0_11111211111] using hact, hsq'⟩

omit hes in
/-- The `Seq_Sent` logged right after the fresh value `t` names the sequence number of that step. -/
theorem seqSent_seq {pH : List (Entry Fact Action)} {σH : eventSeqSentabseq_0_1111111111.Vars} {hsH : List Nat}
    (hH : StepAt rules es pH eventSeqSentabseq_0_1111111111 σH hsH) {a b seq : Bytes}
    (h : ActionAt (build es) (pH.length + 1) (LAction.user (Action.Seq_Sent a b seq))) : seq = σH.«seq.1» := by
  have := act_in_inst trace_disjoint hH (a := Action.Seq_Sent a b seq) h
  simp only [eventSeqSentabseq_0_1111111111, List.mem_singleton, Action.Seq_Sent.injEq] at this
  exact this.2.2

end Steps

end OrderKit

open OrderKit

/-! ## The lemmas -/

/-- **`order`**: two messages received from `A` by `B` in one order were sent in that order. -/
theorem order_proof : order := by
  intro tr h hlin hr A B m m2 i j ⟨⟨hi, hj⟩, hij⟩
  obtain ⟨k1, ⟨hk1, -⟩, hno⟩ := all_received_were_sent_injective_proof tr h hlin hr A B m i hi
  have hne : m ≠ m2 := by rintro rfl; exact hno ⟨A, B, j, hj, by omega⟩
  obtain ⟨k2, hk2, -⟩ := all_received_were_sent_proof tr h hlin hr A B m2 j hj
  obtain ⟨hAinc, -, hBinc, -, -, -, -, hlock0, hlock1, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨trP, htrP, hinv⟩ := reachable_invariantF rules rules_ok _ h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- `B`'s iterations: their `Seq_Recv(A, B, s1)`, `Seq_Recv(A, B, s2)` come in the order of the `Recv`
  obtain ⟨pG1, σG1, hsG1, pR1, σR1, hsR1, hG1, hR1, rfl, eL1, ea1, eb1, hlu1, hS1, q1, hq1, hss1⟩ :=
    recv_full hes htrP hinv hi
  obtain ⟨pG2, σG2, hsG2, pR2, σR2, hsR2, hG2, hR2, rfl, eL2, ea2, eb2, hlu2, hS2, q2, hq2, hss2⟩ :=
    recv_full hes htrP hinv hj
  have hG : pG1.length < pG2.length := by
    rcases Nat.lt_trichotomy pG1.length pG2.length with h12 | heq | h21
    · exact h12
    · exfalso
      rw [heq] at hlu1
      have := consumed_once hl hR1 hR2 hlu1 hlu2
      simp only [eventRecvabm_0_111112111111] at this
      omega
    · exfalso
      have := b_order hes hl hlock1 hG2 hG1 hR2 hR1 eL2 eL1 (by rw [ea1, ea2]) (by rw [eb1, eb2]) h21
      omega
  obtain ⟨d, hd, hs2⟩ := hBinc A B σG1.«seq.2» hG1.wf.2.2.2.2.2.2.2.2.2.2.2.2.2 σG2.«seq.2» _ _ ⟨⟨hS1, hS2⟩, hG⟩
  -- `A`'s iterations of `m` and `m2`, with the sequence numbers `s1`, `s2`
  obtain ⟨pH1, σH1, hsH1, pK1, σK1, hsK1, hH1, hK1, rfl, eLk1, eHa1, eHb1, hm1, -, hSS1⟩ := sent_full hes hk1
  obtain ⟨pH2, σH2, hsH2, pK2, σK2, hsK2, hH2, hK2, rfl, eLk2, eHa2, eHb2, hm2, -, hSS2⟩ := sent_full hes hk2
  obtain rfl := freshAt_inj (hq1.symm.trans hm1)
  obtain rfl := freshAt_inj (hq2.symm.trans hm2)
  have e1 := seqSent_seq hH1 hss1
  have e2 := seqSent_seq hH2 hss2
  rcases Nat.lt_trichotomy pH1.length pH2.length with h12 | heq | h21
  · exact ⟨_, _, ⟨hk1, hk2⟩,
      a_order hes hl hlock0 hH1 hH2 hK1 hK2 eLk1 eLk2 (by rw [eHa1, eHa2]) (by rw [eHb1, eHb2]) h12⟩
  · exact (hne (by rw [hq1, hq2, heq])).elim
  · -- `A`'s iteration of `m2` first: `s1 = d' + s2 = d' + (d + s1)`
    exfalso
    obtain ⟨d', hd', hs1⟩ := hAinc A B σG2.«seq.2» (by rw [e2]; exact hH2.wf.2.2.2.2.2.2.2.2) σG1.«seq.2» _ _
      ⟨⟨hss2, hss1⟩, by omega⟩
    rw [hs2] at hs1
    exact no_grow2 hG1.wf.2.2.2.2.2.2.2.2.2.2.2.2.2 hd hd' hs1

/-- **`delivery_order`**: two messages sent by `A` to `B` in one order are received in that order. -/
theorem delivery_order_proof : delivery_order := by
  intro tr h hlin hr A B m m2 i j ⟨⟨hi, hj⟩, hij⟩
  obtain ⟨k, hk, -⟩ := delivery_wo_order_proof tr h hlin hr A B m i hi
  obtain ⟨l, hl', -⟩ := delivery_wo_order_proof tr h hlin hr A B m2 j hj
  obtain ⟨hAinc, -, hBinc, -, -, -, -, hlock0, hlock1, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨trP, htrP, hinv⟩ := reachable_invariantF rules rules_ok _ h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- `A`'s iterations: their `Seq_Sent(A, B, s1)`, `Seq_Sent(A, B, s2)` come in the order of the `Sent`
  obtain ⟨pH1, σH1, hsH1, pK1, σK1, hsK1, hH1, hK1, rfl, eLk1, eHa1, eHb1, hm1, hlu1, hSS1⟩ := sent_full hes hi
  obtain ⟨pH2, σH2, hsH2, pK2, σK2, hsK2, hH2, hK2, rfl, eLk2, eHa2, eHb2, hm2, hlu2, hSS2⟩ := sent_full hes hj
  have hH : pH1.length < pH2.length := by
    rcases Nat.lt_trichotomy pH1.length pH2.length with h12 | heq | h21
    · exact h12
    · exfalso
      rw [heq] at hlu1
      have := consumed_once hl hK1 hK2 hlu1 hlu2
      simp only [eventSentabm_0_111111111111] at this
      omega
    · exfalso
      have := a_order hes hl hlock0 hH2 hH1 hK2 hK1 eLk2 eLk1 (by rw [eHa1, eHa2]) (by rw [eHb1, eHb2]) h21
      omega
  obtain ⟨d, hd, hs2⟩ := hAinc A B σH1.«seq.1» hH1.wf.2.2.2.2.2.2.2.2 σH2.«seq.1» _ _
    ⟨⟨hSS1, hSS2⟩, by omega⟩
  -- `B`'s iterations of `m` and `m2` receive the sequence numbers `s1`, `s2`
  obtain ⟨pG1, σG1, hsG1, pR1, σR1, hsR1, hG1, hR1, rfl, eL1, ea1, eb1, -, hS1, q1, hq1, hss1⟩ :=
    recv_full hes htrP hinv hk
  obtain ⟨pG2, σG2, hsG2, pR2, σR2, hsR2, hG2, hR2, rfl, eL2, ea2, eb2, -, hS2, q2, hq2, hss2⟩ :=
    recv_full hes htrP hinv hl'
  obtain rfl := freshAt_inj (hq1.symm.trans hm1)
  obtain rfl := freshAt_inj (hq2.symm.trans hm2)
  have e1 := seqSent_seq hH1 hss1
  have e2 := seqSent_seq hH2 hss2
  rw [e1] at hS1
  rw [e2] at hS2
  rcases Nat.lt_trichotomy pG1.length pG2.length with h12 | heq | h21
  · exact ⟨_, _, ⟨hk, hl'⟩,
      b_order hes hl hlock1 hG1 hG2 hR1 hR2 eL1 eL2 (by rw [ea1, ea2]) (by rw [eb1, eb2]) h12⟩
  · -- one `Seq_Recv` step: `s1 = s2 = d + s1`
    exfalso
    rw [heq] at hS1
    have := act_in_inst trace_disjoint hG2 (a := Action.Seq_Recv A B σH1.«seq.1») (by simpa [eventSeqRecvabseq_0_11111211111] using hS1)
    have h2 := act_in_inst trace_disjoint hG2 (a := Action.Seq_Recv A B σH2.«seq.1») (by simpa [eventSeqRecvabseq_0_11111211111] using hS2)
    simp only [eventSeqRecvabseq_0_11111211111, List.mem_singleton, Action.Seq_Recv.injEq] at this h2
    rw [← this.2.2] at h2
    rw [h2.2.2] at hs2
    exact no_grow hH1.wf.2.2.2.2.2.2.2.2 hd hs2
  · -- `B`'s iteration of `m2` first: `s1 = d' + s2 = d' + (d + s1)`
    exfalso
    obtain ⟨d', hd', hs1⟩ := hBinc A B σH2.«seq.1» hH2.wf.2.2.2.2.2.2.2.2 σH1.«seq.1» _ _ ⟨⟨hS2, hS1⟩, h21⟩
    rw [hs2] at hs1
    exact no_grow2 hH1.wf.2.2.2.2.2.2.2.2 hd hd' hs1

end OPC_UA_Secure_Communication
