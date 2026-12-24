/-
  Shared 10-step and 12-step counterexample traces for
  `weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` and
  `weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` in
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.ccs18_5G.Shared.AkaMultisetLength
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.ACMultiset

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

namespace ACWeakUeHssCex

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
def i8 : transition.Input := ⟨.rule ⟨17, by decide⟩, (({ tid := (.fresh 25 : GTerm).eval sig, supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, SqnUE := (.app "add" [.fresh 10, .pub "1"] : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig, RAND := (.pub "?RAND.1" : GTerm).eval sig, SqnHSS := (.app "f5" [.fresh 9, .pub "?RAND.1"] : GTerm).eval sig, idSN := (.pub "?idSN.1" : GTerm).eval sig } : ue_receive_authReq_fail_freshness_send_sync_failure.Vars), [27, 13, 23, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isFresh ((.fresh 25 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "add" [.fresh 10, .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.pub "?RAND.1") (by native_decide), GTerm.isNormal_eval sig (.app "f5" [.fresh 9, .pub "?RAND.1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "?idSN.1") (by native_decide)⟩)

def sqnHSSGT : GTerm :=
  .app "add" [.fresh 10, .app "add" [.pub "?dif", .pub "1"]]

def sqnHSSDeriv : Deriv :=
  .app "add" [.app "xor" [.app "fst" [.sent 31], .app "f5_star" [.sent 21, .pub "?RAND.1"]], .pub "?dif"]

def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], sqnHSSGT], .app "f1" [.fresh 9, .app "pair" [sqnHSSGT, .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.sent 21, .pub "?RAND"], sqnHSSDeriv], .app "f1" [.sent 21, .app "pair" [sqnHSSDeriv, .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]]) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨16, by decide⟩, (({ tid := (.fresh 16 : GTerm).eval sig, supi := (.fresh 8 : GTerm).eval sig, idHN := (.fresh 3 : GTerm).eval sig, k := (.fresh 9 : GTerm).eval sig, sqn_root := (.fresh 10 : GTerm).eval sig, SqnUE := (.app "add" [.fresh 10, .pub "1"] : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig, RAND := (.pub "?RAND" : GTerm).eval sig, dif := (.pub "?dif" : GTerm).eval sig, idSN := (.pub "?idSN" : GTerm).eval sig } : ue_receive_authReq_freshness_success_send_authResp.Vars), [18, 30, 33])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "add" [.fresh 10, .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.pub "?RAND") (by native_decide), GTerm.isNormal_eval sig (.pub "?dif") (by native_decide), GTerm.isNormal_eval sig (.pub "?idSN") (by native_decide)⟩)

theorem reachable10 : s10.Reachable transition := r10
theorem linear10 : Linear Action s10 := linear_of_nodup s10 (by native_decide)

def X0 : Bytes := (.app "add" [.fresh 10, .pub "1"] : GTerm).eval sig
def Y0 : Bytes := (.app "f5" [.fresh 9, .pub "?RAND.1"] : GTerm).eval sig

theorem restrictions10 : Restrictions s10 := by
  refine ⟨?_, ?_, trivial⟩
  · intro HN1 HN2 supi i j ⟨hi, hj⟩
    rw [actionAt_iff] at hi hj
    have hall : (actionsOf (A := Action) s10).all (fun p => (actionsOf (A := Action) s10).all (fun q =>
        match p.2, q.2 with
        | .user (.Subscribe s h), .user (.Subscribe s' h') =>
          !(decide (s = s')) || (decide (p.1 = q.1) && decide (h = h'))
        | _, _ => true)) = true := by native_decide
    have := List.all_eq_true.1 (List.all_eq_true.1 hall _ hi) _ hj
    simpa using this
  · intro x _ y i hi ⟨z, _, hz⟩
    rw [actionAt_iff] at hi
    have hall : (actionsOf (A := Action) s10).all (fun p => match p.2 with
        | .user (.Greater_Or_Equal_Than x y) => decide (x = X0 ∧ y = Y0)
        | _ => true) = true := by native_decide
    have := List.all_eq_true.1 hall _ hi
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    have app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
      app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args
    rw [app_add] at hz
    exact mkUnionN_ne_of_length (u := "add") (x := X0) (y := Y0) (z := z)
      (by native_decide) (by native_decide) hz

def snidGT : GTerm := .app "pair" [.pub "5G", .pub "?idSN"]

def kSeafGT : GTerm :=
  .app "KDF" [
    .app "KDF" [
      .app "pair" [.app "f3" [.fresh 9, .pub "?RAND"], .app "f4" [.fresh 9, .pub "?RAND"]],
      .app "pair" [snidGT, .app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], sqnHSSGT]]
    ],
    snidGT
  ]

def snidDeriv : Deriv := .app "pair" [.pub "5G", .pub "?idSN"]

def kSeafDeriv : Deriv :=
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

theorem reachable12 : s12.Reachable transition := r12
theorem linear12 : Linear Action s12 := linear_of_nodup s12 (by native_decide)

theorem restrictions12 : Restrictions s12 := by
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
    have app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
      app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args
    rw [app_add] at hz
    exact mkUnionN_ne_of_length (u := "add") (x := X0) (y := Y0) (z := z)
      (by native_decide) (by native_decide) hz

end ACWeakUeHssCex

end «5G_aka»
