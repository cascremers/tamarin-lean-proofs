/-
  Counterexample to `weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` for the
  first printed variant (20 copies) of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/`.
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

namespace NCPrintedWeakUeHssCex

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨5, by decide⟩, ((⟨⟩ : init_homeNet.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (trivial)
def i3 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ idHN := (.fresh 3 : GTerm).eval sig, sk_HN := (.fresh 2 : GTerm).eval sig } : add_subscription.Vars), [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨(by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 2 : GTerm).eval sig) = true)⟩)
def i4 : transition.Input := ⟨.rule ⟨12, by decide⟩, (({ supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, pk_HN := (.app "pk" [.fresh 2] : GTerm).eval sig } : ue_send_attachReq.Vars), [12, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨(by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 2]) (by native_decide)⟩)
def i5 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig } : reveal_Ltk_Sym.Vars), [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨(by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "?RAND.1", .app "pair" [.app "pair" [.app "zero" [], .app "f1" [.fresh 9, .app "pair" [.app "f5" [.fresh 9, .pub "?RAND.1"], .pub "?RAND.1"]]], .app "pair" [.pub "5G", .pub "?idSN.1"]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "?RAND.1", .app "pair" [.app "pair" [.app "zero" [], .app "f1" [.sent 21, .app "pair" [.app "f5" [.sent 21, .pub "?RAND.1"], .pub "?RAND.1"]]], .app "pair" [.pub "5G", .pub "?idSN.1"]]]) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨12, by decide⟩, (({ supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, pk_HN := (.app "pk" [.fresh 2] : GTerm).eval sig } : ue_send_attachReq.Vars), [12, 6])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 2]) (by native_decide)⟩)
def i8 : transition.Input := ⟨.rule ⟨17, by decide⟩, (({ tid := (.fresh 25 : GTerm).eval sig, supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, SqnUE := (.app "union" [.fresh 10, .pub "1"] : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig, RAND := (.pub "?RAND.1" : GTerm).eval sig, SqnHSS := (.app "f5" [.fresh 9, .pub "?RAND.1"] : GTerm).eval sig, idSN := (.pub "?idSN.1" : GTerm).eval sig } : ue_receive_authReq_fail_freshness_send_sync_failure.Vars), [27, 13, 23, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isFresh ((.fresh 25 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 10, .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.pub "?RAND.1") (by native_decide), GTerm.isNormal_eval sig (.app "f5" [.fresh 9, .pub "?RAND.1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "?idSN.1") (by native_decide)⟩)
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], .app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]]], .app "f1" [.fresh 9, .app "pair" [.app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]], .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.sent 21, .pub "?RAND"], .app "union" [.elem (.app "xor" [.app "fst" [.sent 31], .app "f5_star" [.sent 21, .pub "?RAND.1"]]) (.fresh 10), .app "union" [.pub "?dif", .pub "1"]]], .app "f1" [.sent 21, .app "pair" [.app "union" [.elem (.app "xor" [.app "fst" [.sent 31], .app "f5_star" [.sent 21, .pub "?RAND.1"]]) (.fresh 10), .app "union" [.pub "?dif", .pub "1"]], .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]]) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨16, by decide⟩, (({ tid := (.fresh 16 : GTerm).eval sig, supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, SqnUE := (.app "union" [.fresh 10, .pub "1"] : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig, RAND := (.pub "?RAND" : GTerm).eval sig, dif := (.pub "?dif" : GTerm).eval sig, idSN := (.pub "?idSN" : GTerm).eval sig } : ue_receive_authReq_freshness_success_send_authResp.Vars), [18, 30, 33])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 10, .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.pub "?RAND") (by native_decide), GTerm.isNormal_eval sig (.pub "?dif") (by native_decide), GTerm.isNormal_eval sig (.pub "?idSN") (by native_decide)⟩)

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

theorem mkUnion_ne_of_length {x y z : Bytes} (hx : 2 ≤ (unionArgs x).length)
    (hy : (unionArgs y).length < (unionArgs x).length) : mkUnion [x, z] ≠ y := by
  intro h
  have hlen : (unionArgs x).length ≤
      (([x, z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt)).length := by
    rw [List.length_mergeSort]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  unfold mkUnion at h
  generalize ([x, z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = L at h hlen
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · have := congrArg unionArgs h
    rw [unionArgs_union] at this
    rw [← this] at hy
    simp only [List.length_cons] at hy hlen
    omega

def X0 : Bytes := (.app "union" [.fresh 10, .pub "1"] : GTerm).eval sig
def Y0 : Bytes := (.app "f5" [.fresh 9, .pub "?RAND.1"] : GTerm).eval sig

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

end NCPrintedWeakUeHssCex

open NCPrintedWeakUeHssCex

theorem weakagreement_ue_hss_refuted :
    ¬ weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h =>
  TamarinDyLean.ev_false (actAt_iff s12) (by native_decide)
    ((weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep_iff s12).1
      (h s12 reachable linear restrictions_hold))

end «5G_aka»
