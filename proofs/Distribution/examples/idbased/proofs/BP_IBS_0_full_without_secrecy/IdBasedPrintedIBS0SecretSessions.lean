import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.IdBasedPrintedIBS0Origin

run_cmd IdBasedProofCommands.inTheory "BP_IBS_0__BPIBS_0_ORACLE_auth_4005" "IdBasedIBS4Exponent.lean" IBSProofInputs.ibs4Exponent
run_cmd IdBasedProofCommands.inTheory "BP_IBS_0__BPIBS_0_ORACLE_auth_4005" "IdBasedIBS4ExponentFlow.lean" IBSProofInputs.ibs4ExponentFlow
run_cmd IdBasedProofCommands.inTheory "BP_IBS_0__BPIBS_0_ORACLE_auth_4005" "IdBasedIBS4ResponseShare.lean" IBSProofInputs.ibs4ResponseShare
run_cmd IdBasedProofCommands.inTheory "BP_IBS_0__BPIBS_0_ORACLE_auth_4005" "IdBasedIBS4SecrecyDegree.lean" IBSProofInputs.ibs4SecrecyDegree

namespace BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Signature.Secrecy
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-! ## Pair-shape observation model for untagged BP_IBS signatures -/

def shapeOp (f : FunctionSymbolName) (xs : List (List Bool → Bool)) : List Bool → Bool :=
  match f.text, xs with
  | "pair", [a, b] => fun | [] => false | false :: p => a p | true :: p => b p
  | "fst", [a] => fun p => a (false :: p)
  | "snd", [a] => fun p => a (true :: p)
  | "mult", [a, b] => fun p => a p ^^ b p
  | "inv", [a] => a
  | "exp", [a, _] => a
  | "pmult", [_, b] => b
  | _, _ => fun _ => false

def shapeModel : EquationModel FV PV (List Bool → Bool) where
  fresh _ := fun p => p == []
  pub _ := fun p => p == []
  app := shapeOp

theorem shapeRespects : shapeModel.Respects E := by
  intro e mem σ
  repeat' first
    | exact (List.not_mem_nil mem).elim
    | obtain rfl | mem := List.mem_cons.mp mem
  all_goals first | rfl | funext p
  all_goals first
    | rfl
    | exact (Bool.xor_assoc ..).symm
    | exact Bool.xor_assoc ..
    | exact Bool.xor_comm ..
    | exact Bool.xor_false ..
    | exact Bool.false_xor ..
    | exact Bool.xor_self ..

abbrev shape : C → List Bool → Bool := shapeModel.onClass shapeRespects

def msgHeight : M → Nat
  | .fresh _ => 1
  | .pub _ => 1
  | .app _ xs => 1 + listHeight xs
where
  listHeight : List M → Nat
    | [] => 0
    | x :: xs => max (msgHeight x) (listHeight xs)

theorem mem_le_listHeight {x : M} {xs : List M} (hx : x ∈ xs) : msgHeight x ≤ msgHeight.listHeight xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

theorem shapeOp_bound (s : String) (xs : List M)
    (ih : ∀ a ∈ xs, ∀ q, msgHeight a ≤ q.length → shapeModel.eval a q = false) :
    ∀ p, 1 + msgHeight.listHeight xs ≤ p.length →
      shapeOp (FunctionSymbolName.mk s) (xs.map shapeModel.eval) p = false := by
  intro p hp
  cases xs with
  | nil => simp [shapeOp]
  | cons xa xs =>
    cases xs with
    | nil =>
      have hlen : 1 + msgHeight xa ≤ p.length := by simpa [msgHeight.listHeight] using hp
      by_cases h1 : s = "fst"
      · subst h1; exact ih xa (.head _) (false :: p) (by simp; omega)
      · by_cases h2 : s = "snd"
        · subst h2; exact ih xa (.head _) (true :: p) (by simp; omega)
        · by_cases h3 : s = "inv"
          · subst h3; exact ih xa (.head _) p (by omega)
          · unfold shapeOp; simp [h1, h2, h3]
    | cons xb xs =>
      cases xs with
      | nil =>
        have hlen : 1 + max (msgHeight xa) (msgHeight xb) ≤ p.length := by
          simpa [msgHeight.listHeight] using hp
        by_cases h1 : s = "pair"
        · subst h1
          cases p with
          | nil => simp at hlen
          | cons bit q =>
            cases bit
            · exact ih xa (.head _) q (by simp at hlen; omega)
            · exact ih xb (.tail _ (.head _)) q (by simp at hlen; omega)
        · by_cases h2 : s = "mult"
          · subst h2
            change (shapeModel.eval xa p ^^ shapeModel.eval xb p) = false
            rw [ih xa (.head _) p (by omega), ih xb (.tail _ (.head _)) p (by omega)]; rfl
          · by_cases h3 : s = "exp"
            · subst h3; exact ih xa (.head _) p (by omega)
            · by_cases h4 : s = "pmult"
              · subst h4; exact ih xb (.tail _ (.head _)) p (by omega)
              · unfold shapeOp; simp [h1, h2, h3, h4]
      | cons xc xs =>
        simp [shapeOp]

theorem shape_eval_bound (t : M) : ∀ p, msgHeight t ≤ p.length → shapeModel.eval t p = false := by
  induction t using Msg.ind with
  | hfresh _ =>
    intro p hp; cases p with | nil => simp [msgHeight] at hp | cons _ _ => rfl
  | hpub _ =>
    intro p hp; cases p with | nil => simp [msgHeight] at hp | cons _ _ => rfl
  | happ f xs ih =>
    intro p hp
    change shapeOp f (shapeModel.evalList xs) p = false
    rw [EquationModel.evalList_eq_map]
    have hf : FunctionSymbolName.mk f.text = f := by cases f; rfl
    rw [← hf]
    exact shapeOp_bound f.text xs ih p hp

theorem notPairShare {a b x : M} (h : cls (share x) = cls (pair a b)) : False := by
  have obs : true = false := congrFun (congrArg shape h) []
  exact Bool.noConfusion obs

theorem pigeonhole : ∀ L (g : Nat → Nat), (∀ k, g k < L) → ∃ a b, a < b ∧ g a = g b
  | 0, g, h => (Nat.not_lt_zero _ (h 0)).elim
  | L + 1, g, h => by
      by_cases two : ∃ a b, a < b ∧ g a = L ∧ g b = L
      · obtain ⟨a, b, hlt, ha, hb⟩ := two; exact ⟨a, b, hlt, ha.trans hb.symm⟩
      · have bound : ∃ m, ∀ k, g (k + m) < L := by
          by_cases one : ∃ a, g a = L
          · obtain ⟨a, ha⟩ := one
            refine ⟨a + 1, fun k => ?_⟩
            have hlt := h (k + (a + 1))
            have hne : g (k + (a + 1)) ≠ L := fun heq => two ⟨a, k + (a + 1), by omega, ha, heq⟩
            omega
          · exact ⟨0, fun k => by have hlt := h k; have hne : g k ≠ L := fun heq => one ⟨k, heq⟩; simpa only [Nat.add_zero] using (show g k < L by omega)⟩
        obtain ⟨m, hm⟩ := bound
        obtain ⟨a, b, hlt, heq⟩ := pigeonhole L (fun k => g (k + m)) hm
        exact ⟨a + m, b + m, by omega, heq⟩

theorem iniShareShape {ex : Exe} (valid : Valid ex) {i σ} (f : Fire ex i R[8] σ) :
    shape (cls (V σ "ini_share")) [] = true := by
  obtain ⟨ep, found, δ, _, _, start, stateEq⟩ := f.origin valid R[8].premises[0] (.head _)
  change ep ∈ [(R[6], R[6].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have eq : cls (share (F δ "a")) = cls (V σ "ini_share") :=
    Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[6]?) stateEq)
  rw [← eq]; rfl

theorem respShareOfSame {ex : Exe} {i σ τ} (f : Fire ex i R[8] σ) (g : Fire ex i R[8] τ) :
    cls (V σ "resp_share") = cls (V τ "resp_share") := by
  have prem := congrArg (fun gr : GroundRuleInstance FV PV E => gr.premises[1]?.bind (·.args[0]?))
    (f.same.symm.trans g.same)
  have eq : cls (pair (V σ "Resp") (pair (V σ "resp_share") (V σ "signature"))) =
      cls (pair (V τ "Resp") (pair (V τ "resp_share") (V τ "signature"))) := Option.some.inj prem
  exact (fields (fields eq).2).1

def HonestKey (ex : Exe) (k : C) :=
  ∃ i σ j τ, Fire ex i R[8] σ ∧ Fire ex j R[7] τ ∧
    cls (share (F τ "b")) = cls (V σ "resp_share") ∧ cls (V τ "ini_share") = cls (V σ "ini_share") ∧
    (cls (kI σ) = k ∨ cls (kR τ) = k)

theorem signedReply {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[8] σ)
    (nu : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id)) (nm : NoMaster ex) :
    ∃ j τ, Fire ex j R[7] τ ∧ cls (share (F τ "b")) = cls (V σ "resp_share") ∧
      cls (V τ "ini_share") = cls (V σ "ini_share") := by
  apply Classical.byContradiction
  intro noReply
  have stepNext : ∀ (p : Σ j, { τ : GS // Fire ex j R[8] τ ∧
      (j = i ∧ cls (V τ "resp_share") = cls (V σ "resp_share") ∧ cls (V τ "ini_share") = cls (V σ "ini_share") ∨
       ∃ u v : M, cls (V τ "resp_share") = cls (pair u v)) }),
      Σ j', { τ' : GS // Fire ex j' R[8] τ' ∧
        cls (V τ' "resp_share") = cls (pair (V p.2.1 "ini_share") (V p.2.1 "resp_share")) } := by
    intro ⟨j, τ, g, hcond⟩
    have hver := verified8 valid adm θ sorts g (nu _ (g.sorted ⟨"Resp", .msg⟩)) nm
    have hex : ∃ j' τ', Fire ex j' R[8] τ' ∧
        cls (V τ' "resp_share") = cls (pair (V τ "ini_share") (V τ "resp_share")) := by
      rcases hver with ⟨j', τ', g', _, payload⟩ | ⟨j', τ', g', _, payload⟩
      · exact ⟨j', τ', g', payload⟩
      · have inside := fields payload
        rcases hcond with ⟨_, hresp, hini⟩ | ⟨u, v, hp⟩
        · exact (noReply ⟨j', τ', g', inside.2.trans hresp, inside.1.trans hini⟩).elim
        · exact (notPairShare (inside.2.trans hp)).elim
    exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec⟩
  let Node := Σ j, { τ : GS // Fire ex j R[8] τ ∧
      (j = i ∧ cls (V τ "resp_share") = cls (V σ "resp_share") ∧ cls (V τ "ini_share") = cls (V σ "ini_share") ∨
       ∃ u v : M, cls (V τ "resp_share") = cls (pair u v)) }
  let chain : Nat → Node := Nat.rec
    ⟨i, σ, f, .inl ⟨rfl, rfl, rfl⟩⟩
    (fun _ prev =>
      let next := stepNext prev
      ⟨next.1, next.2.1, next.2.2.1, .inr ⟨_, _, next.2.2.2⟩⟩)
  have chainEq : ∀ k, cls (V (chain (k + 1)).2.1 "resp_share") =
      cls (pair (V (chain k).2.1 "ini_share") (V (chain k).2.1 "resp_share")) := fun k =>
    (stepNext (chain k)).2.2.2
  have shift : ∀ k d p,
      shape (cls (V (chain (k + d)).2.1 "resp_share")) (List.replicate d true ++ p) =
      shape (cls (V (chain k).2.1 "resp_share")) p := by
    intro k d
    induction d with
    | zero => intro p; rfl
    | succ d ih =>
      intro p
      have hrep : List.replicate (d + 1) true ++ p = true :: (List.replicate d true ++ p) := rfl
      rw [hrep]
      have hstep : shape (cls (V (chain (k + (d + 1))).2.1 "resp_share")) (true :: (List.replicate d true ++ p)) =
          shape (cls (V (chain (k + d)).2.1 "resp_share")) (List.replicate d true ++ p) := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, chainEq (k + d)]; rfl
      exact hstep.trans (ih p)
  have hitFalse : ∀ k, shape (cls (V (chain (k + 1)).2.1 "resp_share")) [false] = true := by
    intro k
    rw [chainEq k]
    exact iniShareShape valid (chain k).2.2.1
  obtain ⟨a, b, hlt, heq⟩ := pigeonhole ex.seq.length (fun k => (chain k).1) (fun k => (chain k).2.2.1.within)
  have sameResp : cls (V (chain a).2.1 "resp_share") = cls (V (chain b).2.1 "resp_share") := by
    have fb : Fire ex (chain a).1 R[8] (chain b).2.1 := by rw [heq]; exact (chain b).2.2.1
    exact respShareOfSame (chain a).2.2.1 fb
  let d := b - a
  have hd : 0 < d := by omega
  have hab : a + d = b := by omega
  have period : ∀ p,
      shape (cls (V (chain a).2.1 "resp_share")) (List.replicate d true ++ p) =
      shape (cls (V (chain a).2.1 "resp_share")) p := fun p =>
    calc shape (cls (V (chain a).2.1 "resp_share")) (List.replicate d true ++ p)
        = shape (cls (V (chain (a + d)).2.1 "resp_share")) (List.replicate d true ++ p) := by rw [hab, sameResp]
      _ = shape (cls (V (chain a).2.1 "resp_share")) p := shift a d p
  have base : shape (cls (V (chain a).2.1 "resp_share")) (List.replicate (d - 1) true ++ [false]) = true := by
    rw [sameResp, show b = (a + 1) + (d - 1) by omega]
    exact (shift (a + 1) (d - 1) [false]).trans (hitFalse a)
  have repAdd : ∀ x y : Nat, List.replicate (x + y) true = List.replicate x true ++ List.replicate y true := by
    intro x y
    induction x with
    | zero => simp
    | succ x ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  have iter : ∀ m,
      shape (cls (V (chain a).2.1 "resp_share")) (List.replicate (m * d + (d - 1)) true ++ [false]) = true := by
    intro m
    induction m with
    | zero => simpa using base
    | succ m ih =>
      have hcat : List.replicate ((m + 1) * d + (d - 1)) true ++ [false] =
          List.replicate d true ++ (List.replicate (m * d + (d - 1)) true ++ [false]) := by
        rw [← List.append_assoc, ← repAdd]
        congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hcat, period]
      exact ih
  let m := msgHeight (V (chain a).2.1 "resp_share")
  have htrue := iter m
  have hfalse : shape (cls (V (chain a).2.1 "resp_share"))
      (List.replicate (m * d + (d - 1)) true ++ [false]) = false :=
    shape_eval_bound (V (chain a).2.1 "resp_share") _ (by
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      have : m ≤ m * d := Nat.le_mul_of_pos_right m hd
      omega)
  exact Bool.noConfusion (htrue.symm.trans hfalse)

theorem honestI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[8] σ)
    (nu : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id)) (nm : NoMaster ex) : HonestKey ex (cls (kI σ)) := by
  obtain ⟨j, τ, g, reply, offer⟩ := signedReply valid adm θ sorts f nu nm
  exact ⟨i, σ, j, τ, f, g, reply, offer, Or.inl rfl⟩

theorem honestR {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[9] σ)
    (nu : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id)) (nm : NoMaster ex) : HonestKey ex (cls (V σ "key")) := by
  obtain ⟨ep, found, ρ, k, _, resp, stateEq⟩ := f.origin valid R[9].premises[0] (.head _)
  change ep ∈ [(R[7], R[7].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have respShare : cls (share (F ρ "b")) = cls (V σ "resp_share") :=
    Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[6]?) stateEq)
  have key : cls (kR ρ) = cls (V σ "key") :=
    Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[9]?) stateEq)
  rcases verified9 valid adm θ sorts f (nu _ (f.sorted ⟨"Ini", .msg⟩)) nm with ⟨l, υ, init, _, payload⟩ | ⟨l, υ, _, _, payload⟩
  · have echo : cls (V υ "resp_share") = cls (V σ "resp_share") := payload
    obtain ⟨j, τ, g, reply, offer⟩ := signedReply valid adm θ sorts init nu nm
    obtain rfl := sameResponse valid g resp (reply.trans (echo.trans respShare.symm))
    have same := g.same.symm.trans resp.same
    have st := congrArg (fun gr : GroundRuleInstance FV PV E => gr.conclusions[1]?.bind (·.args[9]?)) same
    have eq : cls (kR τ) = cls (kR ρ) := Option.some.inj st
    exact ⟨l, υ, j, τ, init, g, reply, offer, Or.inr (eq.trans key)⟩
  · exact (notPairShare (respShare.trans payload.symm)).elim

theorem negativeIndex {ex : Exe} (valid : Valid ex) (noAuthority : NoAuthority ex)
    {k : C} (honest : HonestKey ex k) : has ex k (-1) := by
  obtain ⟨i, σ, j, τ, init, resp, reply, offer, key⟩ := honest
  have a := init.premise_invariant valid (tracked ex) (trackedStep valid noAuthority) R[8].premises[0] (.head _)
  have b := resp.premise_invariant valid (tracked ex) (trackedStep valid noAuthority) R[7].premises[0] (.head _)
  change has ex (cls (V σ "Auth_pk")) 0 ∧ has ex (cls (V σ "ini_share")) 0 ∧ weight ex (cls (F σ "a")) = -1 at a
  change _ ∧ has ex (cls (V τ "Auth_pk")) 0 ∧ _ at b
  have fb : weight ex (cls (F τ "b")) = -1 := freshWeight valid resp "b" (.tail _ (.head _))
  rcases key with rfl | rfl
  · exact hiddenKey a.2.2 a.1 (reply ▸ shareHas fb)
  · exact hiddenKey fb b.2.1 (offer.symm ▸ a.2.1)

theorem labelsDiffer : cls (lit "R") ≠ cls (lit "KEY") := by
  let w : Target := ⟨cls (lit ""), cls (lit ""), fun _ => false⟩
  intro eq
  have bad : false = true := congrArg (hint w) eq
  contradiction

theorem honestSecret {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a k : M} {t : Rat}
    (secret : ex.trace.actionOccursAt ⟨"Secret", false, [cls (lit "KEY"), cls a, cls k]⟩ t)
    (nu : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id)) (nm : NoMaster ex) : HonestKey ex (cls k) := by
  obtain ⟨ep, found, σ, i, f, _, seen⟩ := Execution.fired_of_action (T := deep) valid secret
  first
    | change ep ∈ [(R[6], R[6].actions[1]), (R[7], R[7].actions[5]), (R[8], R[8].actions[4]), (R[9], R[9].actions[1])] at found
    | change ep ∈ [(R[6], R[6].actions[1]), (R[7], R[7].actions[4]), (R[8], R[8].actions[3]), (R[9], R[9].actions[1])] at found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · exact (labelsDiffer (List.cons.inj (congrArg Fact.args seen)).1).elim
  · exact (labelsDiffer (List.cons.inj (congrArg Fact.args seen)).1).elim
  · have key : cls (kI σ) = cls k := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen)
    exact key ▸ honestI valid adm θ sorts f nu nm
  · have key : cls (V σ "key") = cls k := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen)
    exact key ▸ honestR valid adm θ sorts f nu nm

end
end BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Signature.Secrecy
