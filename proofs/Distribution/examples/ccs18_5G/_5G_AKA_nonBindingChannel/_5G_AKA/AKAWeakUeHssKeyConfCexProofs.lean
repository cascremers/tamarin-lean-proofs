/-
  Counterexample to `weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev`
  of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy`.

  Extends the 10-step counterexample trace of `Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKAWeakUeHssCexProofs` by two steps:
  since the attacker already revealed `~k` and recovered `~sqn_root`, it computes `K_seaf` and sends
  `f1(K_seaf, 'SEAF')`, causing the UE to fire `ue_key_confirmation` and emit `CommitConf` to the HSS
  without any HSS `Running` action.
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKAWeakUeHssCexProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

namespace WeakUeHssKeyConfCex

open WeakUeHssCex

private def sqnHSSGT : GTerm :=
  .app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]]

private def snidGT : GTerm :=
  .app "pair" [.pub "5G", .pub "?idSN"]

private def kSeafGT : GTerm :=
  .app "KDF" [
    .app "KDF" [
      .app "pair" [.app "f3" [.fresh 9, .pub "?RAND"], .app "f4" [.fresh 9, .pub "?RAND"]],
      .app "pair" [snidGT, .app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], sqnHSSGT]]
    ],
    snidGT
  ]

private def sqnRootDeriv : Deriv :=
  .elem (.app "xor" [.app "fst" [.sent 31], .app "f5_star" [.sent 21, .pub "?RAND.1"]]) (.fresh 10)

private def sqnHSSDeriv : Deriv :=
  .app "union" [sqnRootDeriv, .app "union" [.pub "?dif", .pub "1"]]

private def snidDeriv : Deriv :=
  .app "pair" [.pub "5G", .pub "?idSN"]

private def kSeafDeriv : Deriv :=
  .app "KDF" [
    .app "KDF" [
      .app "pair" [.app "f3" [.sent 21, .pub "?RAND"], .app "f4" [.sent 21, .pub "?RAND"]],
      .app "pair" [snidDeriv, .app "xor" [.app "f5" [.sent 21, .pub "?RAND"], sqnHSSDeriv]]
    ],
    snidDeriv
  ]

def i11 : transition.Input := ⟨.isend, (.app "f1" [kSeafGT, .pub "SEAF"] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition :=
  reachable_step r10 i11 (Deriv.sound sig s10 (.app "f1" [kSeafDeriv, .pub "SEAF"]) _ (by native_decide))

def i12 : transition.Input := ⟨.rule ⟨23, by decide⟩,
  (({ tid := (.fresh 16 : GTerm).eval sig,
      supi := (.fresh 8 : GTerm).eval sig,
      idHN := (.fresh 3 : GTerm).eval sig,
      k := (.fresh 9 : GTerm).eval sig,
      sqn_root := (.fresh 10 : GTerm).eval sig,
      idSN := (.pub "?idSN" : GTerm).eval sig,
      K_seaf := kSeafGT.eval sig } : ue_key_confirmation.Vars), [35, 39])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition :=
  reachable_step r11 i12 (⟨
    (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true),
    (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true),
    (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true),
    (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true),
    (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true),
    GTerm.isNormal_eval sig (.pub "?idSN") (by native_decide),
    GTerm.isNormal_eval sig kSeafGT (by native_decide)⟩)

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear Action s12 := linear_of_nodup s12 (by native_decide)

theorem restrictions_hold : Restrictions s12 := by
  refine ⟨?_, ?_, trivial⟩
  · intro HN1 HN2 supi i j ⟨hi, hj⟩
    rw [actionAt_iff] at hi hj
    have hall : (actionsOf (A := Action) s12).all (fun p => (actionsOf (A := Action) s12).all (fun q =>
        match p.2, q.2 with
        | .user (.Subscribe s h), .user (.Subscribe s' h') =>
          !(decide (s = s')) || (decide (p.1 = q.1) && decide (h = h'))
        | _, _ => true)) = true := by native_decide
    have := List.all_eq_true.1 (List.all_eq_true.1 hall _ hi) _ hj
    simpa using this
  · intro x _ y i hi ⟨z, _, hz⟩
    rw [actionAt_iff] at hi
    have hall : (actionsOf (A := Action) s12).all (fun p => match p.2 with
        | .user (.Greater_Or_Equal_Than x y) => decide (x = X0 ∧ y = Y0)
        | _ => true) = true := by native_decide
    have := List.all_eq_true.1 hall _ hi
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    unfold Tamarin.app at hz
    simp only [sig_multiset, Bool.true_and, decide_true, ↓reduceIte] at hz
    exact mkUnion_ne_of_length (by native_decide) (by native_decide) hz

end WeakUeHssKeyConfCex

open WeakUeHssKeyConfCex

/-- **Counterexample to `weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev`**:
    on the 12-step trace `s12`, the restrictions hold and the formula fails. -/
theorem weakagreement_ue_hss_keyConf_refuted :
    ¬ weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h =>
  TamarinDyLean.ev_false (actAt_iff s12) (by native_decide)
    ((weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep_iff s12).1
      (h s12 reachable linear restrictions_hold))

end «5G_aka»
