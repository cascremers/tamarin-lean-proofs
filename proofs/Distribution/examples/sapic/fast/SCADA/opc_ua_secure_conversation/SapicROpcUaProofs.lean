/-
  Design document §14 item 31, §16 (D70): `delivery_wo_order` of
  `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` (OPC UA Secure Conversation, with
  Tamarin's `reliable-channel` and `translation-progress`), on Tamarin's translation of the
  processes, without hypotheses.

  The lemma is a liveness property, which holds by the restrictions of the translation:
  - `Sent(a, b, m)` is logged by `A` after its input of `seq` (`ProgressFrom_1111111111(prog)`), so
    by the progress restriction `A` reaches its `unlock` with the same `prog`, and thus its output
    on the reliable channel `'r'`: `Send(mid, <MH, SH, senc(<seq, m, pad, mac(…, kSign)>, kEnc)>)`
    (the `prog` values are fresh, so the steps with the same `prog` are one session: the origin
    kit's `R.unique_prog_…`);
  - the restriction `reliable` gives `Receive(mid, …)` of the same message later: a step of `B`'s
    input, whose `kEnc` is `A`'s. `kEnc` is a fresh value of the step `p_1_` that starts the
    session, so `A` and `B` are of one session: same `a`, `b` and `kSign`;
  - `B`'s input logs `ProgressFrom_1111121111(prog')`: by the progress restriction, `B` either
    reaches its `unlock` after `event Recv(a, b, m)`, or the `else` of the MAC check, which the
    restriction `predicate_not_eq` excludes, as the MAC is `A`'s.
-/
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace OPC_UA_Secure_Communication

#tamarin_disjointness

#sapic_origin_kit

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
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_1 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_1 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_11111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_11111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111121111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111211111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111121111111 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))


theorem senc_node (xs : List Bytes) : app sig "senc" xs = node "senc" xs := by
  with_unfolding_all rfl

theorem mac_node (xs : List Bytes) : app sig "mac" xs = node "mac" xs := by
  with_unfolding_all rfl

theorem node_eq_iff {f g : String} {xs ys : List Bytes} : node f xs = node g ys ↔ f = g ∧ xs = ys :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem pair_node' (xs : List Bytes) : app sig "pair" xs = node "pair" xs := by
  with_unfolding_all rfl

section Sessions

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `A`'s output step comes from the step `p_1_` that started its session. -/
theorem a_session {pO : List (Entry Fact Action)} {σO : outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111.Vars}
    {hsO : List Nat} (hO : StepAt rules es pO outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111 σO hsO) :
    ∃ pP σP hsP, StepAt rules es pP p_1_ σP hsP ∧
      p_1_.«a.1» (freshVec pP.length p_1_.nFresh) = σO.«a.1» ∧
      p_1_.«b.1» (freshVec pP.length p_1_.nFresh) = σO.«b.1» ∧
      p_1_.«kEnc.1» (freshVec pP.length p_1_.nFresh) = σO.«kEnc.1» ∧
      p_1_.«kSign.1» (freshVec pP.length p_1_.nFresh) = σO.«kSign.1» := by
  obtain ⟨u, -, hstu, -⟩ := prem1_linear hO rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111111111111 hes hstu
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  sapic_back h3 => p4 σ4 hs4 h4 e4 l4
  sapic_back h4 => p5 σ5 hs5 h5 e5 l5
  sapic_back h5 => p6 σ6 hs6 h6 e6 l6
  sapic_back h6 => p7 σ7 hs7 h7 e7 l7
  exact ⟨p7, σ7, hs7, h7, by simp only [e7, e6, e5, e4, e3, e2, e1, and_self]⟩

/-- `B`'s input step comes from the step `p_1_` that started its session. -/
theorem b_session {pR : List (Entry Fact Action)} {σR : inrMHSHsencseqmpadxmackEnc_0_111112111.Vars}
    {hsR : List Nat} (hR : StepAt rules es pR inrMHSHsencseqmpadxmackEnc_0_111112111 σR hsR) :
    ∃ pP σP hsP, StepAt rules es pP p_1_ σP hsP ∧
      p_1_.«a.1» (freshVec pP.length p_1_.nFresh) = σR.«a.1» ∧
      p_1_.«b.1» (freshVec pP.length p_1_.nFresh) = σR.«b.1» ∧
      p_1_.«kEnc.1» (freshVec pP.length p_1_.nFresh) = σR.«kEnc.1» ∧
      p_1_.«kSign.1» (freshVec pP.length p_1_.nFresh) = σR.«kSign.1» := by
  sapic_back hR => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  sapic_back h3 => p4 σ4 hs4 h4 e4 l4
  exact ⟨p4, σ4, hs4, h4, by simp only [e4, e3, e2, e1, and_self]⟩

end Sessions

/-- **One session per `kEnc`**: `kEnc` is a fresh value of `p_1_`, which also generates `a`, `b` and
    `kSign`. -/
theorem same_session {es : List (Entry Fact Action)} {p p' : List (Entry Fact Action)} {σ σ' : p_1_.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p p_1_ σ hs) (h' : StepAt rules es p' p_1_ σ' hs')
    (hk : p_1_.«kEnc.1» (freshVec p.length p_1_.nFresh) = p_1_.«kEnc.1» (freshVec p'.length p_1_.nFresh)) :
    p.length = p'.length := by
  have e1 := freshVec_get p.length p_1_.nFresh 4 (by decide)
  have e2 := freshVec_get p'.length p_1_.nFresh 4 (by decide)
  have hk' : freshValue (p.length + 4) 32 = freshValue (p'.length + 4) 32 := by
    rw [← e1, ← e2]; exact hk
  exact (h.fresh_unique rule_names_nodup h' (by decide) (by decide) hk').1

theorem delivery_wo_order_proof : delivery_wo_order := by
  intro tr h hlin hr A B m i hi
  obtain ⟨-, -, -, -, -, hneq, -, -, -, -, -, -, hprA, -, hprB, -, hrel, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- `Sent(a, b, m)`, after `A`'s input of `seq`
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventSentabm_0_111111111111, List.mem_singleton, Action.Sent.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  sapic_back hst => pQ σQ hsQ hQ eQ ltQ
  sapic_back hQ => pI σI hsI hI eI ltI
  -- progress: `A`'s unlock with the same `prog`
  obtain ⟨t, ht⟩ := hprA _ _ (act_of_step trace_disjoint hI
    (a := Action.ProgressFrom_1111111111 (incseq_0_111111111.prog_1111111111 (freshVec pI.length incseq_0_111111111.nFresh)))
    (by simp [incseq_0_111111111]))
  obtain ⟨pU, rU, σU, hsU, hU, rfl, hmU⟩ := step_of trace_disjoint hes ht
  sapic_cases hU hmU
  simp only [unlockab_0_11111111111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.ProgressTo_111111111111111.injEq] at hmU
  sapic_back hU => pO σO hsO hO eO ltO
  -- the output step follows our `Sent` step
  obtain ⟨u, hu, hstu, -⟩ := prem1_linear hO rfl
  obtain ⟨pS, σS, hsS, hS, rfl, eS⟩ := origin_State_1111111111111 hes hstu
  have hpS := eventSentabm_0_111111111111.unique_prog_1111111111 hes hl hst hS (by
    simp only [eS, eO]; rw [← hmU]; simp only [eI, eQ])
  have hc := hst.conc_eq hS hpS 0 (by simp [eventSentabm_0_111111111111]) (by simp [eventSentabm_0_111111111111])
  simp only [eventSentabm_0_111111111111, List.getElem_cons_zero, Fact.State_1111111111111.injEq] at hc
  -- `Send` on the reliable channel, and its `Receive` by `B`
  obtain ⟨j, hj, hlt⟩ := hrel _ _ _ (act_of_step trace_disjoint hO
    (a := Action.Send σO.mid_1111111111111 ⟪σO.MH, σO.SH,
      senc(⟪σO.«seq.1», σO.«m.1», σO.pad, mac(⟪σO.MH, σO.SH, σO.«seq.1», σO.«m.1», σO.pad⟫, σO.«kSign.1»)⟫,
        σO.«kEnc.1»)⟫) (by simp [outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111]))
  obtain ⟨pR, rR, σR, hsR, hR, rfl, hmR⟩ := step_of trace_disjoint hes hj
  sapic_cases hR hmR
  simp only [inrMHSHsencseqmpadxmackEnc_0_111112111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
    false_or, Action.Receive.injEq] at hmR
  obtain ⟨-, hmsg⟩ := hmR
  simp only [Tamarin.tuple, pair_node', senc_node, mac_node, node_eq_iff, List.cons.injEq, and_true,
    true_and] at hmsg
  obtain ⟨hMH, hSH, ⟨hseq, hmm, hpad, hxmac⟩, hkEnc⟩ := hmsg
  -- `A` and `B` are of one session
  obtain ⟨pA, σA, hsA, hA, eAa, eAb, eAk, eAs⟩ := a_session hes hO
  obtain ⟨pB, σB, hsB, hB, eBa, eBb, eBk, eBs⟩ := b_session hes hR
  have hsame := same_session hA hB (by rw [eAk, eBk]; exact hkEnc)
  have ha : σO.«a.1» = σR.«a.1» := by rw [← eAa, ← eBa, hsame]
  have hb : σO.«b.1» = σR.«b.1» := by rw [← eAb, ← eBb, hsame]
  have hks : σO.«kSign.1» = σR.«kSign.1» := by rw [← eAs, ← eBs, hsame]
  -- `B`'s progress after its input
  rcases hprB _ _ (act_of_step trace_disjoint hR
    (a := Action.ProgressFrom_1111121111
      (inrMHSHsencseqmpadxmackEnc_0_111112111.prog_1111121111 (freshVec pR.length inrMHSHsencseqmpadxmackEnc_0_111112111.nFresh)))
    (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])) with ⟨t', ht'⟩ | ⟨t', ht'⟩
  · -- `B`'s unlock after `event Recv(a, b, m)`
    obtain ⟨pV, rV, σV, hsV, hV, rfl, hmV⟩ := step_of trace_disjoint hes ht'
    sapic_cases hV hmV
    simp only [unlockba_0_1111121111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Action.ProgressTo_11111211111111.injEq] at hmV
    sapic_back hV => pRv σRv hsRv hRv eRv lt1
    sapic_back hRv => pSR σSR hsSR hSR eSR lt2
    sapic_back hSR => pX σX hsX hX eX lt3
    sapic_back hX => pR' σR' hsR' hR' eR' lt4
    have hpR := inrMHSHsencseqmpadxmackEnc_0_111112111.unique_prog_1111121111 hes hl hR hR' (by
      rw [hmV]; simp only [eR', eX, eSR, eRv])
    have hcR := hR.conc_eq hR' hpR 0 (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])
      (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])
    simp only [inrMHSHsencseqmpadxmackEnc_0_111112111, List.getElem_cons_zero, Fact.State_1111121111.injEq] at hcR
    have aR := act_of_step trace_disjoint hRv (a := Action.Recv σRv.«a.1» σRv.«b.1» σRv.«m.2»)
      (by simp [eventRecvabm_0_111112111111])
    refine ⟨pRv.length + eventRecvabm_0_111112111111.nFresh, ?_, ?_⟩
    · have e1 : σRv.«a.1» = σ.«a.1» := by simp only [hc, eS, ha, hcR, eR', eX, eSR, eRv]
      have e2 : σRv.«b.1» = σ.«b.1» := by simp only [hc, eS, hb, hcR, eR', eX, eSR, eRv]
      have e3 : σRv.«m.2» = σ.«m.1» := by simp only [hc, eS, hmm, hcR, eR', eX, eSR, eRv]
      rw [← e1, ← e2, ← e3]
      exact aR
    · simp only [outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111] at hlt
      omega
  · -- the `else` of the MAC check: excluded, as the MAC is `A`'s
    exfalso
    obtain ⟨pE, rE, σE, hsE, hE, rfl, hmE⟩ := step_of trace_disjoint hes ht'
    sapic_cases hE hmE
    simp only [ifxmacmacMHSHseqmpadkSign_1_1111121111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      false_or, Action.ProgressTo_11111211112.injEq] at hmE
    sapic_back hE => pR' σR' hsR' hR' eR' lt1
    have hpR := inrMHSHsencseqmpadxmackEnc_0_111112111.unique_prog_1111121111 hes hl hR hR' (by
      rw [hmE]; simp only [eR'])
    have hcR := hR.conc_eq hR' hpR 0 (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])
      (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])
    simp only [inrMHSHsencseqmpadxmackEnc_0_111112111, List.getElem_cons_zero, Fact.State_1111121111.injEq] at hcR
    have hn := hneq _ _ _ (act_of_step trace_disjoint hE
      (a := Action.Pred_Not_Eq σE.«xmac.1» mac(⟪σE.«MH.1», σE.«SH.1», σE.«seq.2», σE.«m.2», σE.«pad.1»⟫, σE.«kSign.1»))
      (by simp [ifxmacmacMHSHseqmpadkSign_1_1111121111]))
    simp only [Tamarin.tuple, pair_node', mac_node] at hn
    simp only [hMH, hSH, hseq, hmm, hpad, hks, hcR, eR'] at hxmac
    exact hn hxmac.symm

end OPC_UA_Secure_Communication
