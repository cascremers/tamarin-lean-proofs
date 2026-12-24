/-
  Design document §14 item 31 (D70): `timelinessA` of
  `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_timelinessB.spthy` (the contract signing
  protocol of Garay, Jakobsson and MacKenzie with private contract signatures, a judge, a TTP per
  session and reliable channels),
  on Tamarin's translation of the processes, without hypotheses (no labels: the proof follows the
  steps back with the origin lemmas and uses the restrictions).

  Each session (`in(c, <A, B, <'TTP', TTP>, TEXT>)`) has its own A, B, judge and TTP. A's run is
  identified by its fresh `prog_111` (`startA_same`). Its progress restriction (`ProgressFrom_111`)
  gives one of five ends (`a_cases`): `EndA4` after `ContractA` (twice), A's resolve request (twice,
  the second after a fake `pcs`), or A's abort request, both sent on the reliable channel.
  * `resilient` gives each `Send(mid, m)` a later `Receive(mid, m)`. Of the 16 receive rules, only the
    TTP's for the same contract match A's requests (`recv_MR`, `recv_MB`): the term equations are split
    by `msg_simp`, and a corrupt party's receive asks for a public name where the request has the pair
    `<'TTP', TTP>`. A's abort request is signed with `sk('A')`, so `A = 'A'`.
  * The receiving TTP step's progress restriction gives its answer (the answering step is the receiving
    one, by its fresh progress value): B's signature (`convertpcs` evaluated, `conv_eval`) or the abort
    token (`ttp_res1`, `ttp_res2`, `ttp_abort1`, `ttp_abort2`).
  * The answer is received by an A run with `sida`, or by a corrupt party `A` (`corrupt_back`: its
    `Corrupt(A)`), or, for the abort token, by a B run whose fresh `sidb` would be A's fresh `sida`,
    which the origin of fresh values excludes (`recv_M2`, `recv_MK`, `sidb_ne1`, `sidb_ne2`). The
    receiving A run's progress restriction gives `ContractA` or `AbortA` for the same `A`, `B`,
    contract and `sida` (`a_rcv1`, `a_rcv2`, `a_rcv3`, `a_rcvK`).
  In this model A's second resolve request carries `fakepcs(…)`, which no receive pattern matches
  (`recv_MRf`); the TTP logs `AtriesResolve` before its answer and B logs `Bstarted`, one more step
  back in `ttp_res1`, `sidb_ne1` and `sidb_ne2`.
-/
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.SapicGjmTimelinessBKit
import TamarinDyLean.ProtocolProofs.BlindSig

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace GJMLocks

attribute [local simp] Init MessageID_rule Par Rep_01 Rep_11 in_c_A_B_TTP_TTP_TEXT_11 event_TTP_TTP_TTP_111 Par1111 Par11111 Par111111 new_sida1111111 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 out_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_111111111 in_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111111111 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A111111111111 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111111111111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111111111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida1111111111111111 Zero11111111111111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111111111112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida11111111111112111 Zero111111111111121111 in_c_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2_111111111121 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A1111111111211 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B111111111121111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111211111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida11111111112111111 Zero111111111121111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2__111111111121112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida11111111112111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida111111111121112111 Zero1111111111211121111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__111111111122 in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 event_AbortA_A_B_A_B_TEXT_TTP_TTP_sida111111111122111 event_EndA1_A_B_A_B_TEXT_TTP_TTP_sida1111111111221111 Zero11111111112211111 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111122121 event_EndA2_A_B_A_B_TEXT_TTP_TTP_sida1111111111221211 Zero11111111112212111 in_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_11111121 new_sidb111111211 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111121111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111211111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111121111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111211111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112111111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111121111111111 Zero111111211111111111 out_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111121111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121111 Zero1111112111111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121211 Zero1111112111111212111 in_c_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1_11111122 new_sidb111111221 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111122111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111221111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111122111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111221111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112211111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111122111111111 Zero111111221111111111 out_r_TTP_TTP_sidb_aenc_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111122111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121111 Zero1111112211111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121211 Zero1111112211111212111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121 lock_A_B_TEXT_TTP_TTP_11111211 out_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111 event_AbortCert_A_B_A_B_TEXT_TTP_TTP_1111121111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111 out_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111111 Zero1111121111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221 lock_A_B_TEXT_TTP_TTP_111112211 event_AtriesResolve_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_1111122111 out_r_A_sida_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111 out_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111122111111 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111221111111 Zero111112211111111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222 lock_A_B_TEXT_TTP_TTP_111112221 out_r_B_sidb_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__1111122211 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111222111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111111 Zero111112221111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111121 Zero111112221111211 Par11112 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A_sign_A_B_TEXT_TTP_TTP_2_sk_B_111121 event_ContractJudge_A_B_A_B_TEXT_TTP_TTP_1111211 Zero11112111 in_c_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP_111122 event_AbortJudge_A_B_A_B_TEXT_TTP_TTP_1111221 Zero11112211 Rep_02 Rep_12 in_c_corrupt_x_21 event_Corrupt_x211 out_c_sk_x2111 Rep_021111 Rep_121111 in_r_x_sid_m_211111 Zero2111111

-- uniqueness of the receiving steps by their fresh progress values (D82, D216)
#tamarin_origin_kit in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221.unique_prog_111112211
  in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112.unique_prog_11111222111121
  in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121.unique_prog_11111211
  in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111.unique_prog_11111222111111
  in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121.unique_prog_1111111111111211
  in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121.unique_prog_11111111112111211
  in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212.unique_prog_111111111122121
  in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211.unique_prog_111111111122111

/-! ## Messages -/

/-- The contract `<A, B, TEXT, 'TTP', TTP>`. -/
abbrev ct (A B TEXT TTP : Bytes) : Bytes := ⟪A, B, TEXT, pub "TTP", TTP⟫

/-- A's resolve request to the TTP. -/
abbrev MR (A B TEXT TTP sida : Bytes) : Bytes :=
  ⟪⟪pub "TTP", TTP⟫, sida, sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, pub "1"⟫, sk(A)),
    pcs(sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, pub "2"⟫, sk(B)), pk(A), pk(⟪pub "TTP", TTP⟫))⟫

/-- A's resolve request to the TTP with a fake `pcs` (this model's second resolve request). -/
abbrev MRf (A B TEXT TTP sida : Bytes) : Bytes :=
  ⟪⟪pub "TTP", TTP⟫, sida, sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, pub "1"⟫, sk(A)),
    fakepcs(pk(B), sk(A), pk(⟪pub "TTP", TTP⟫), ⟪⟪A, B, TEXT, pub "TTP", TTP⟫, pub "2"⟫)⟫

/-- A's abort request to the TTP (signed with `sk('A')` in this model). -/
abbrev MB (A B TEXT TTP sida : Bytes) : Bytes :=
  ⟪⟪pub "TTP", TTP⟫, sida, sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, A, B, pub "abort"⟫, sk(pub "A"))⟫

/-- The TTP's resolution to A: B's signature of the contract. -/
abbrev M2 (A B TEXT TTP sida : Bytes) : Bytes :=
  ⟪A, sida, sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, pub "2"⟫, sk(B))⟫

/-- The TTP's abort token to A. -/
abbrev MK (A B TEXT TTP sida : Bytes) : Bytes :=
  ⟪A, sida, sign_u(sign_u(⟪⟪A, B, TEXT, pub "TTP", TTP⟫, A, B, pub "abort"⟫, sk(A)), sk(⟪pub "TTP", TTP⟫))⟫

/-- `app` builds a node, unless an equation rewrites at the root. -/
theorem app_cases (f : String) (args : List Bytes) :
    (Tamarin.app sig f args = node f args ∧ ∀ r ∈ sig.rules, r.rewrite? f args = none) ∨
      ∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args) := by
  unfold Tamarin.app
  have h1 : sig.multiset = false := rfl
  have h2 : sig.dh = false := rfl
  have h4 : sig.xor = false := rfl
  simp only [h1, h2, h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl ⟨by simp [Semantics.Signature.acSym?, show sig.ac = [] from rfl], List.findSome?_eq_none_iff.1 hfs⟩
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

/-- The equation with `convertpcs` at its root. -/
def convL : Semantics.EquationTerm := .app "convertpcs" [.app "sk" [.var 0], .app "pcs" [.app "sign_u" [.var 1, .app "sk" [.var 2]],
  .app "pk" [.var 3], .app "pk" [.var 0]]]
def convR : Semantics.EquationTerm := .app "sign_u" [.var 1, .app "sk" [.var 2]]

/-- An equation with root `g` is the one given, right-hand side included. -/
def rootIs2 (g : String) (L R : Semantics.EquationTerm) (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app h _ => h != g || (Semantics.EquationTerm.beq rr.lhs L && Semantics.EquationTerm.beq rr.rhs R)
  | .var _ => true

theorem conv_root2 : sig.rules.all (rootIs2 "convertpcs" convL convR) = true := by decide
theorem conv_mem : (sig.rules.any fun rr => Semantics.EquationTerm.beq rr.lhs convL && Semantics.EquationTerm.beq rr.rhs convR) = true := by decide

/-- **The TTP's conversion** of a private contract signature for its key. -/
theorem conv_eval (t c s v : Bytes) :
    convertpcs(sk(t), pcs(sign_u(c, sk(s)), pk(v), pk(t))) = sign_u(c, sk(s)) := by
  simp only [hsk, hpk, hsign, hpcs]
  rcases app_cases "convertpcs" [node "sk" [t], node "pcs" [node "sign_u" [c, node "sk" [s]], node "pk" [v],
      node "pk" [t]]] with ⟨-, hnone⟩ | ⟨rr, hr, hrw⟩
  · exfalso
    obtain ⟨rr, hr, hb⟩ := List.any_eq_true.1 conv_mem
    simp only [Bool.and_eq_true] at hb
    have h := hnone rr hr
    rcases rr with ⟨lhs, rhs⟩
    simp only at hb
    rw [Semantics.EquationTerm.eq_of_beq hb.1, Semantics.EquationTerm.eq_of_beq hb.2] at h
    simp [Semantics.RRule.rewrite?, convL, convR, matchEquationTerms, matchEquationTerm, node_view, List.lookup] at h
  · have h := List.all_eq_true.1 conv_root2 rr hr
    rcases rr with ⟨lhs, rhs⟩
    cases lhs using Semantics.EquationTerm.cases with
    | var n => simp [Semantics.RRule.rewrite?] at hrw
    | app g ps =>
      have hg := (rewrite_sound hrw).1
      subst hg
      simp only [rootIs2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
      have hL := Semantics.EquationTerm.eq_of_beq h.1
      have hR : rhs = convR := Semantics.EquationTerm.eq_of_beq h.2
      subst hR
      simp only [convL, Semantics.Term.app.injEq, true_and] at hL
      subst hL
      obtain ⟨-, σ, hargs, hres⟩ := rewrite_sound hrw
      simp only [convR, instEquationTerms, instEquationTerm, List.cons.injEq] at hargs hres
      obtain ⟨-, h1, -⟩ := hargs
      obtain ⟨-, hl1⟩ := node_inj h1
      simp only [List.cons.injEq] at hl1
      obtain ⟨-, hl2⟩ := node_inj hl1.1
      simp only [List.cons.injEq, and_true] at hl2
      obtain ⟨-, hl3⟩ := node_inj hl2.2
      simp only [List.cons.injEq, and_true] at hl3
      rw [hres, ← hl2.1, ← hl3]

section Steps

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)

/-! ## A's run -/

include hes in
/-- **A's run starts with `ProgressFrom_111`**: back from `StartA` to the input of the session's
    parameters. -/
theorem startA_from {p0 : List (Entry Fact Action)} {σ0 : event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.Vars}
    {hs0 : List Nat} (h0 : StepAt rules es p0 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 σ0 hs0) :
    ∃ k, ActionAt (build es) k (LAction.user (Action.ProgressFrom_111 σ0.prog_111)) := by
  back h0 => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  have hk := act_of_step trace_disjoint h6 (List.mem_cons_self ..)
  simp only [e1, e2, e3, e4, e5, e6] at hk
  exact ⟨_, hk⟩

include hes hl in
/-- Two `StartA` steps of one run (the same `prog_111`) are one: they read the same state. -/
theorem startA_same {p p' : List (Entry Fact Action)} {σ σ' : event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 σ hs)
    (h' : StepAt rules es p' event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 σ' hs')
    (he : σ'.prog_111 = σ.prog_111) :
    σ'.A = σ.A ∧ σ'.B = σ.B ∧ σ'.TEXT = σ.TEXT ∧ σ'.TTP = σ.TTP ∧ σ'.sida = σ.sida := by
  obtain ⟨u, -, hu⟩ := prem0_stored h rfl
  obtain ⟨u', -, hu'⟩ := prem0_stored h' rfl
  simp only [event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111, Prem.fact] at hu hu'
  rw [he] at hu'
  obtain rfl := same_State_11111111_5 hes hl hu hu'
  rw [hu] at hu'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.State_11111111.injEq] at hu'
  exact ⟨hu'.1.symm, hu'.2.1.symm, hu'.2.2.1.symm, hu'.2.2.2.1.symm, hu'.2.2.2.2.2.2.symm⟩

include hes hl in
/-- **Where A's run ends** (the progress restriction from `ProgressFrom_111`): A logs `ContractA` after
    the optimistic exchange (with `pcs` or a fake one), or sends a resolve request or an abort request to
    the TTP on the reliable channel. -/
theorem a_cases (P111 : progress_111_to_11111111111111111_or_111111111121111111_or_111111111111121_or_1111111111211121_or_1111111111221 (build es))
    {p0 : List (Entry Fact Action)} {σ0 : event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.Vars}
    {hs0 : List Nat} (h0 : StepAt rules es p0 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 σ0 hs0) :
    (∃ j, ActionAt (build es) j (LAction.user (Action.ContractA σ0.A σ0.B (ct σ0.A σ0.B σ0.TEXT σ0.TTP) σ0.sida))) ∨
    (∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (MR σ0.A σ0.B σ0.TEXT σ0.TTP σ0.sida)))) ∨
    (∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (MRf σ0.A σ0.B σ0.TEXT σ0.TTP σ0.sida)))) ∨
    (∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (MB σ0.A σ0.B σ0.TEXT σ0.TTP σ0.sida)))) := by
  obtain ⟨k, hk⟩ := startA_from hes h0
  rcases P111 _ _ hk with ((((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩)
  · -- `EndA4` after the optimistic exchange
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
    rule_cases mem_rules hE.mem at hm
    simp at hm
    back hE => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    back h4 => p5 σ5 hs5 h5 e5 l5
    back h5 => p6 σ6 hs6 h6 e6 l6
    have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3, k4, k5⟩ := startA_same hes hl h0 h6 (by simp only [e1, e2, e3, e4, e5, e6]; exact hm.symm)
    simp only [e2, e3, e4, e5, e6] at k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5] at hc
    exact .inl ⟨_, hc⟩
  · -- `EndA4` after the optimistic exchange with a fake `pcs`
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
    rule_cases mem_rules hE.mem at hm
    simp at hm
    back hE => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    back h4 => p5 σ5 hs5 h5 e5 l5
    back h5 => p6 σ6 hs6 h6 e6 l6
    have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3, k4, k5⟩ := startA_same hes hl h0 h6 (by simp only [e1, e2, e3, e4, e5, e6]; exact hm.symm)
    simp only [e2, e3, e4, e5, e6] at k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5] at hc
    exact .inl ⟨_, hc⟩
  · -- the resolve request
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
    rule_cases mem_rules hE.mem at hm
    simp at hm
    back1 hE => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3, k4, k5⟩ := startA_same hes hl h0 h4 (by simp only [e1, e2, e3, e4]; exact hm.symm)
    simp only [e1, e2, e3, e4] at k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5] at hc
    exact .inr (.inl ⟨_, _, hc⟩)
  · -- the resolve request with a fake `pcs`
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
    rule_cases mem_rules hE.mem at hm
    simp at hm
    back1 hE => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3, k4, k5⟩ := startA_same hes hl h0 h4 (by simp only [e1, e2, e3, e4]; exact hm.symm)
    simp only [e1, e2, e3, e4] at k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5] at hc
    exact .inr (.inr (.inl ⟨_, _, hc⟩))
  · -- the abort request
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
    rule_cases mem_rules hE.mem at hm
    simp at hm
    back1 hE => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3, k4, k5⟩ := startA_same hes hl h0 h2 (by simp only [e1, e2]; exact hm.symm)
    simp only [e1, e2] at k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5] at hc
    exact .inr (.inr (.inr ⟨_, _, hc⟩))

/-! ## Who receives a message on the reliable channel -/

include hes in
/-- **A's resolve request is received by the TTP** of a session for the same contract, in its first
    state or after B's resolve request. -/
theorem recv_MR {j : Nat} {mid A B TEXT TTP sida : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Receive mid (MR A B TEXT TTP sida)))) :
    (∃ p σ hs, StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  have hw := hS.wf
  rule_cases mem_rules hS.mem at hm
  all_goals simp at hm hw
  all_goals msg_simp at hm
  · obtain ⟨-, h1, h2, ⟨⟨h3, h4, h5, -⟩, -⟩, -⟩ := hm
    exact .inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h1.symm, h2.symm⟩
  · obtain ⟨-, h1, h2, ⟨⟨h3, h4, h5, -⟩, -⟩, -⟩ := hm
    exact .inr ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h1.symm, h2.symm⟩
  · obtain ⟨-, hx, -⟩ := hm
    exact absurd hw.1 (by rw [← hx, isPub_node]; decide)

include hes in
/-- **A's resolve request with a fake `pcs` is received by nobody**: no receive pattern matches it
    (the TTP's patterns ask for `pcs`), so `resilient` excludes it. -/
theorem recv_MRf {j : Nat} {mid A B TEXT TTP sida : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Receive mid (MRf A B TEXT TTP sida)))) : False := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  have hw := hS.wf
  rule_cases mem_rules hS.mem at hm
  all_goals simp at hm hw
  all_goals msg_simp at hm
  all_goals (obtain ⟨-, hx, -⟩ := hm; exact absurd hw.1 (by rw [← hx, isPub_node]; decide))

include hes in
/-- **A's abort request is received by the TTP** of a session for the same contract (in its first state
    or after B's resolve request), whose `A` is `'A'` (the request is signed with `sk('A')`). -/
theorem recv_MB {j : Nat} {mid A B TEXT TTP sida : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Receive mid (MB A B TEXT TTP sida)))) :
    A = pub "A" ∧
    ((∃ p σ hs, StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida)) := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  have hw := hS.wf
  rule_cases mem_rules hS.mem at hm
  all_goals simp at hm hw
  all_goals msg_simp at hm
  · obtain ⟨-, h1, h2, ⟨⟨h3, h4, h5, -⟩, -⟩, h6⟩ := hm
    exact ⟨h3.trans h6.symm, .inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h1.symm, h2.symm⟩⟩
  · obtain ⟨-, h1, h2, ⟨⟨h3, h4, h5, -⟩, -⟩, h6⟩ := hm
    exact ⟨h3.trans h6.symm, .inr ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h1.symm, h2.symm⟩⟩
  · obtain ⟨-, hx, -⟩ := hm
    exact absurd hw.1 (by rw [← hx, isPub_node]; decide)

include hes in
/-- **The TTP's resolution to A is received by A** (a run with `sida`, in one of its three states that
    wait for B's signature) **or by a corrupt party** `A`. -/
theorem recv_M2 {j : Nat} {mid A B TEXT TTP sida : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Receive mid (M2 A B TEXT TTP sida)))) :
    (∃ p σ hs, StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_x_sid_m_211111 σ hs ∧ σ.x = A) := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  have hw := hS.wf
  rule_cases mem_rules hS.mem at hm
  all_goals simp at hm hw
  all_goals msg_simp at hm
  · obtain ⟨-, -, h2, ⟨h3, h4, h5, h6⟩, -⟩ := hm
    exact .inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h6.symm, h2.symm⟩
  · obtain ⟨-, -, h2, ⟨h3, h4, h5, h6⟩, -⟩ := hm
    exact .inr (.inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h6.symm, h2.symm⟩)
  · obtain ⟨-, -, h2, ⟨h3, h4, h5, h6⟩, -⟩ := hm
    exact .inr (.inr (.inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h6.symm, h2.symm⟩))
  · obtain ⟨-, hx, -⟩ := hm
    exact .inr (.inr (.inr ⟨_, _, _, hS, hx.symm⟩))

include hes in
/-- **The TTP's abort token to A is received by A** (a run with `sida` waiting after its abort request),
    **by a corrupt party** `A`, or by B (a run of B with `sidb = sida`). -/
theorem recv_MK {j : Nat} {mid A B TEXT TTP sida : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Receive mid (MK A B TEXT TTP sida)))) :
    (∃ p σ hs, StepAt rules es p in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 σ hs ∧
       σ.A = A ∧ σ.B = B ∧ σ.TEXT = TEXT ∧ σ.TTP = TTP ∧ σ.sida = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_x_sid_m_211111 σ hs ∧ σ.x = A) ∨
    (∃ p σ hs, StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 σ hs ∧
       σ.sidb = sida) ∨
    (∃ p σ hs, StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 σ hs ∧
       σ.sidb = sida) := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  have hw := hS.wf
  rule_cases mem_rules hS.mem at hm
  all_goals simp at hm hw
  all_goals msg_simp at hm
  · obtain ⟨-, -, h2, ⟨⟨⟨h3, h4, h5, h6⟩, -⟩, -⟩, -⟩ := hm
    exact .inl ⟨_, _, _, hS, h3.symm, h4.symm, h5.symm, h6.symm, h2.symm⟩
  · obtain ⟨-, -, h2, -⟩ := hm
    exact .inr (.inr (.inl ⟨_, _, _, hS, h2.symm⟩))
  · obtain ⟨-, -, h2, -⟩ := hm
    exact .inr (.inr (.inr ⟨_, _, _, hS, h2.symm⟩))
  · obtain ⟨-, hx, -⟩ := hm
    exact .inr (.inl ⟨_, _, _, hS, hx.symm⟩)

/-! ## The TTP answers -/

include hes hl in
/-- **The TTP answers A's resolve request** (in its first state): its progress restriction gives the
    output after the lock, B's signature (the conversion of `pcs`) to A. -/
theorem ttp_res1 (P : progress_111112211_to_111112211111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221.Vars}
    {hs : List Nat}
    (hR : StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221 σ hs) :
    ∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (M2 σ.A σ.B σ.TEXT σ.TTP σ.sida))) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back1 hE => p0 σ0 hs0 h0 e0 l0
  back h0 => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hp := in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221.unique_prog_111112211
    hes hl h2 hR (by simp only [e0, e1, e2]; exact hm.symm)
  have ec := h2.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a0, b0, c0, d0, -, -, -, -, s0⟩ := e0
  obtain ⟨a1, b1, c1, d1, -, -, -, -, s1⟩ := e1
  obtain ⟨a2, b2, c2, d2, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := ec
  rw [← a0, ← b0, ← c0, ← d0, ← s0, ← a1, ← b1, ← c1, ← d1, ← s1, ← a2, ← b2, ← c2, ← d2, ← s2, a3, b3, c3, d3, s3,
    conv_eval] at hc
  exact ⟨_, _, hc⟩

include hes hl in
/-- **A receives B's signature** (after its resolve request): its progress restriction gives `EndA3`,
    after `ContractA`. -/
theorem a_rcv1 (P : progress_1111111111111211_to_111111111111121111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ContractA σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sida)) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back hE => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hp := in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121.unique_prog_1111111111111211
    hes hl h2 hR (by simp only [e1, e2]; exact hm.symm)
  have ec := h2.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a2, b2, c2, d2, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := ec
  rw [← a2, ← b2, ← c2, ← d2, ← s2, a3, b3, c3, d3, s3] at hc
  exact ⟨_, hc⟩

include hes hl in
/-- **The TTP answers A's resolve request** (after B's resolve request): B's signature to A. -/
theorem ttp_res2 (P : progress_11111222111121_to_111112221111211 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112.Vars}
    {hs : List Nat}
    (hR : StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112 σ hs) :
    ∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (M2 σ.A σ.B σ.TEXT σ.TTP σ.sida))) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back1 hE => p1 σ1 hs1 h1 e1 l1
  have hp := in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112.unique_prog_11111222111121
    hes hl h1 hR (by simp only [e1]; exact hm.symm)
  have ec := h1.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a1, b1, c1, d1, -, -, -, -, -, s1, -⟩ := e1
  obtain ⟨a3, b3, c3, d3, -, -, -, -, -, s3, -⟩ := ec
  rw [← a1, ← b1, ← c1, ← d1, ← s1, a3, b3, c3, d3, s3] at hc
  exact ⟨_, _, hc⟩

include hes hl in
/-- **The TTP answers A's abort request** (in its first state): after its lock, the abort token to A. -/
theorem ttp_abort1 (P : progress_11111211_to_11111211111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121 σ hs) :
    ∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (MK σ.A σ.B σ.TEXT σ.TTP σ.sida))) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back hE => p1 σ1 hs1 h1 e1 l1
  back1 h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  have hp := in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121.unique_prog_11111211
    hes hl h3 hR (by simp only [e1, e2, e3]; exact hm.symm)
  have ec := h3.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint h1 (List.mem_cons_self ..)
  obtain ⟨a2, b2, c2, d2, -, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := e3
  obtain ⟨a4, b4, c4, d4, -, -, -, s4⟩ := ec
  rw [← a2, ← b2, ← c2, ← d2, ← s2, ← a3, ← b3, ← c3, ← d3, ← s3, a4, b4, c4, d4, s4] at hc
  exact ⟨_, _, hc⟩

include hes hl in
/-- **The TTP answers A's abort request** (after B's resolve request): B's signature to A. -/
theorem ttp_abort2 (P : progress_11111222111111_to_111112221111111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111 σ hs) :
    ∃ i mid, ActionAt (build es) i (LAction.user (Action.Send mid (M2 σ.A σ.B σ.TEXT σ.TTP σ.sida))) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back1 hE => p1 σ1 hs1 h1 e1 l1
  have hp := in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111.unique_prog_11111222111111
    hes hl h1 hR (by simp only [e1]; exact hm.symm)
  have ec := h1.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint hE (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a1, b1, c1, d1, -, -, -, -, -, s1, -⟩ := e1
  obtain ⟨a3, b3, c3, d3, -, -, -, -, -, s3, -⟩ := ec
  rw [← a1, ← b1, ← c1, ← d1, ← s1, a3, b3, c3, d3, s3] at hc
  exact ⟨_, _, hc⟩

include hes hl in
/-- **A receives B's signature** (after its resolve request with a fake `pcs`): `ContractA`. -/
theorem a_rcv2 (P : progress_11111111112111211_to_1111111111211121111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ContractA σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sida)) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back hE => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hp := in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121.unique_prog_11111111112111211
    hes hl h2 hR (by simp only [e1, e2]; exact hm.symm)
  have ec := h2.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a2, b2, c2, d2, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := ec
  rw [← a2, ← b2, ← c2, ← d2, ← s2, a3, b3, c3, d3, s3] at hc
  exact ⟨_, hc⟩

include hes hl in
/-- **A receives B's signature** (after its abort request): `ContractA`. -/
theorem a_rcv3 (P : progress_111111111122121_to_11111111112212111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ContractA σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sida)) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back hE => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hp := in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212.unique_prog_111111111122121
    hes hl h2 hR (by simp only [e1, e2]; exact hm.symm)
  have ec := h2.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a2, b2, c2, d2, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := ec
  rw [← a2, ← b2, ← c2, ← d2, ← s2, a3, b3, c3, d3, s3] at hc
  exact ⟨_, hc⟩

include hes hl in
/-- **A receives the abort token** (after its abort request): `AbortA`. -/
theorem a_rcvK (P : progress_111111111122111_to_11111111112211111 (build es)) {p : List (Entry Fact Action)}
    {σ : in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.AbortA σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sida)) := by
  have hf := act_of_step trace_disjoint hR (List.mem_cons_self ..)
  obtain ⟨t, ht⟩ := P _ _ hf
  obtain ⟨pE, rE, σE, hsE, hE, rfl, hm⟩ := step_of trace_disjoint hes ht
  rule_cases mem_rules hE.mem at hm
  simp at hm
  back hE => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hp := in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211.unique_prog_111111111122111
    hes hl h2 hR (by simp only [e1, e2]; exact hm.symm)
  have ec := h2.conc_eq hR hp 0 (by simp) (by simp)
  simp at ec
  have hc := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a2, b2, c2, d2, -, -, -, s2⟩ := e2
  obtain ⟨a3, b3, c3, d3, -, -, -, s3⟩ := ec
  rw [← a2, ← b2, ← c2, ← d2, ← s2, a3, b3, c3, d3, s3] at hc
  exact ⟨_, hc⟩

include hes in
/-- **A corrupt party's receive** comes after its `Corrupt(x)` event. -/
theorem corrupt_back {p : List (Entry Fact Action)} {σ : in_r_x_sid_m_211111.Vars} {hs : List Nat}
    (hR : StepAt rules es p in_r_x_sid_m_211111 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.Corrupt σ.x)) := by
  back hR => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  have hc := act_of_step trace_disjoint h4 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [e1, e2, e3, e4] at hc
  exact ⟨_, hc⟩

/-! ## Fresh session identifiers -/

include hes in
/-- A's `sida` is the fresh value of a `new sida` step. -/
theorem sida_fresh {p0 : List (Entry Fact Action)} {σ0 : event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.Vars}
    {hs0 : List Nat} (h0 : StepAt rules es p0 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 σ0 hs0) :
    ∃ p σ hs, StepAt rules es p new_sida1111111 σ hs ∧
      new_sida1111111.sida (freshVec p.length new_sida1111111.nFresh) = σ0.sida := by
  back h0 => p1 σ1 hs1 h1 e1 l1
  exact ⟨_, _, _, h1, e1.2.2.2.2.2.2⟩

include hes in
/-- **B's `sidb` is not A's `sida`** (B's run with `pcs`): the fresh values of different rules differ. -/
theorem sidb_ne1 {p : List (Entry Fact Action)}
    {σ : in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211.Vars} {hs : List Nat}
    (hB : StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 σ hs)
    {pA : List (Entry Fact Action)} {σA : new_sida1111111.Vars} {hsA : List Nat}
    (hA : StepAt rules es pA new_sida1111111 σA hsA) :
    σ.sidb ≠ new_sida1111111.sida (freshVec pA.length new_sida1111111.nFresh) := by
  back hB => p1 σ1 hs1 h1 e1 l1
  back1 h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  intro he
  have k : new_sidb111111211.sidb (freshVec p5.length new_sidb111111211.nFresh) = σ.sidb := by
    simp only [e5, e4, e3, e2, e1]
  exact fresh_ne' rule_names_nodup h5 hA (by decide) (i := 0) (j := 0) (by decide) (by decide) (k.trans he)

include hes in
/-- **B's `sidb` is not A's `sida`** (B's run with a fake `pcs`). -/
theorem sidb_ne2 {p : List (Entry Fact Action)}
    {σ : in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211.Vars} {hs : List Nat}
    (hB : StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 σ hs)
    {pA : List (Entry Fact Action)} {σA : new_sida1111111.Vars} {hsA : List Nat}
    (hA : StepAt rules es pA new_sida1111111 σA hsA) :
    σ.sidb ≠ new_sida1111111.sida (freshVec pA.length new_sida1111111.nFresh) := by
  back hB => p1 σ1 hs1 h1 e1 l1
  back1 h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  intro he
  have k : new_sidb111111221.sidb (freshVec p5.length new_sidb111111221.nFresh) = σ.sidb := by
    simp only [e5, e4, e3, e2, e1]
  exact fresh_ne' rule_names_nodup h5 hA (by decide) (i := 0) (j := 0) (by decide) (by decide) (k.trans he)

end Steps

/-! ## The lemma -/

/-- **`timelinessA`**: after `StartA(A, B, t, sida)`, A logs `ContractA` or `AbortA` for the same run, or
    `A` is corrupt. By the progress restriction of A's run (`a_cases`), A completes the optimistic
    exchange (`ContractA`) or sends a resolve or abort request to the TTP. The reliable channel
    (`resilient`) delivers the request to a TTP of a session for the same contract (`recv_MR`,
    `recv_MB`), whose progress restriction makes it answer: B's signature, or the abort token
    (`ttp_res1`, `ttp_res2`, `ttp_abort1`, `ttp_abort2`). The channel delivers the answer to A's run with
    `sida` (B's runs have other fresh `sidb`), whose progress restriction gives `ContractA` or `AbortA`
    (`a_rcv1`, `a_rcv2`, `a_rcv3`, `a_rcvK`), or to a corrupt party `A` (`corrupt_back`). -/
theorem timelinessA_proof : timelinessA := by
  intro tr h hlin hr i a b t sida hS
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨-, -, -, -, -, P6, -, -, P9, P10, P11, P12, -, P14, -, -, P17, -, -, P21, -, -, -, -, -, -, P111, -, -, -,
    Hres, -⟩ := hr
  obtain ⟨p0, r0, σ0, hs0, h0, rfl, hm⟩ := step_of trace_disjoint hes hS
  rule_cases mem_rules h0.mem at hm
  simp at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  -- B's signature sent to A: `ContractA`, or `A` is corrupt
  have fin2 : ∀ {i : Nat} {mid A B TEXT TTP s : Bytes},
      ActionAt (build es) i (LAction.user (Action.Send mid (M2 A B TEXT TTP s))) →
      (∃ j, ActionAt (build es) j (LAction.user (Action.ContractA A B (ct A B TEXT TTP) s))) ∨
        ∃ j, ActionAt (build es) j (LAction.user (Action.Corrupt A)) := by
    intro i mid A B TEXT TTP s hsnd
    obtain ⟨j, hj, -⟩ := Hres _ _ _ hsnd
    rcases recv_M2 hes hj with ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩ | ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩ |
        ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩ | ⟨p, σ, hs, hR, k1⟩
    · have hc := a_rcv1 hes hl P12 hR
      rw [k1, k2, k3, k4, k5] at hc
      exact .inl hc
    · have hc := a_rcv2 hes hl P11 hR
      rw [k1, k2, k3, k4, k5] at hc
      exact .inl hc
    · have hc := a_rcv3 hes hl P6 hR
      rw [k1, k2, k3, k4, k5] at hc
      exact .inl hc
    · have hc := corrupt_back hes hR
      rw [k1] at hc
      exact .inr hc
  rcases a_cases hes hl P111 h0 with hC | ⟨i1, mid, hsnd⟩ | ⟨i1, mid, hsnd⟩ | ⟨i1, mid, hsnd⟩
  · exact .inl (.inl hC)
  · -- the resolve request
    obtain ⟨j, hj, -⟩ := Hres _ _ _ hsnd
    rcases recv_MR hes hj with ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩ | ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩
    · obtain ⟨i2, mid2, hs2⟩ := ttp_res1 hes hl P10 hR
      rw [k1, k2, k3, k4, k5] at hs2
      rcases fin2 hs2 with hC | hC
      · exact .inl (.inl hC)
      · exact .inr hC
    · obtain ⟨i2, mid2, hs2⟩ := ttp_res2 hes hl P9 hR
      rw [k1, k2, k3, k4, k5] at hs2
      rcases fin2 hs2 with hC | hC
      · exact .inl (.inl hC)
      · exact .inr hC
  · -- the resolve request with a fake `pcs`: nobody receives it
    obtain ⟨j, hj, -⟩ := Hres _ _ _ hsnd
    exact (recv_MRf hes hj).elim
  · -- the abort request
    obtain ⟨j, hj, -⟩ := Hres _ _ _ hsnd
    obtain ⟨-, hrcv⟩ := recv_MB hes hj
    rcases hrcv with ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩ | ⟨p, σ, hs, hR, k1, k2, k3, k4, k5⟩
    · obtain ⟨i2, mid2, hs2⟩ := ttp_abort1 hes hl P14 hR
      rw [k1, k2, k3, k4, k5] at hs2
      obtain ⟨j2, hj2, -⟩ := Hres _ _ _ hs2
      obtain ⟨pA, σA, hsA, hA, hfr⟩ := sida_fresh hes h0
      rcases recv_MK hes hj2 with ⟨p', σ', hs', hR', k1', k2', k3', k4', k5'⟩ | ⟨p', σ', hs', hR', k1'⟩ |
          ⟨p', σ', hs', hR', k1'⟩ | ⟨p', σ', hs', hR', k1'⟩
      · have hc := a_rcvK hes hl P17 hR'
        rw [k1', k2', k3', k4', k5'] at hc
        exact .inl (.inr hc)
      · have hc := corrupt_back hes hR'
        rw [k1'] at hc
        exact .inr hc
      · exact absurd (k1'.trans hfr.symm) (sidb_ne1 hes hR' hA)
      · exact absurd (k1'.trans hfr.symm) (sidb_ne2 hes hR' hA)
    · obtain ⟨i2, mid2, hs2⟩ := ttp_abort2 hes hl P21 hR
      rw [k1, k2, k3, k4, k5] at hs2
      rcases fin2 hs2 with hC | hC
      · exact .inl (.inl hC)
      · exact .inr hC

end GJMLocks
