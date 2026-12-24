import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessDisclosure

namespace TESLA_Scheme2_lossless.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def publicFact {ctx} (w : Window ctx) (_ : Nat) (f : GFact FV PV E) : Prop :=
  match f.name,f.args.map view with
  | "In",[m] | "Out",[m] | "K",[m] => Safe w m
  | _,_ => True

theorem publicStep {ctx} (w : Window ctx) {i j r σ} (f : Fired ctx.ex i r σ) (early : i < w.received)
    (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, publicFact w i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (_ : i < j) : publicFact w j (c.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24],freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hc).elim
    | obtain rfl | hc := List.mem_cons.mp hc
    | exact True.intro
  · -- Reveal_Ltk
    obtain ⟨_,τ,g,_,eq⟩ := (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.head _))
    change Safe w (X σ "ltk")
    change X σ "ltk" = F τ "ltk" at eq
    rw [eq]
    exact freshSafe w g (fresh τ "ltk") (.head _) (freshIsAtom g _) (by change some "Ltk" ≠ some "Gen"; decide +kernel)
  · -- Sender0
    obtain ⟨e,lt,_,top⟩ := (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.head _))
    have ok : Safe w e.top := topSafe w e (Nat.lt_trans lt early)
    change X σ "kZero" = e.top at top
    rw [← top] at ok
    exact ⟨⟨(pre _ (.tail _ (.tail _ (.head _)))),ok⟩,True.intro⟩
  · -- Receiver0a
    exact ⟨publicSafe w f "S",freshSafe w f (fresh σ "nR") (.head _) (freshIsAtom f _) (by change some "Receiver0b" ≠ some "Gen"; decide +kernel)⟩
  · -- Sender1
    refine ⟨freshSafe w f (msg σ "mOne") (.tail _ (.tail _ (.head _))) (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.tail _ (.tail _ (.head _)))) (by change some "SenderN" ≠ some "Gen"; decide +kernel),?_⟩
    apply recordFirst w (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.head _)) (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.tail _ (.head _)))
    refine ⟨i,Nat.lt_trans early w.before,?_⟩
    change ctx.ex.trace.actionOccursAt ⟨"Sent",false,[Q (message (X σ "S")),Q (message (v (R[8].actions[0].args[1].inst σ)))]⟩ _
    rw [messageClass,messageClass]
    exact (f.firingAt ctx.valid).action R[8].actions[0] (.head _)
  · -- SenderN
    refine ⟨?_,freshSafe w f (msg σ "mN") (.tail _ (.tail _ (.head _))) (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.tail _ (.tail _ (.head _)))) (by change some "SenderN" ≠ some "Gen"; decide +kernel),?_⟩
    · apply disclosedSafe w (current := X σ "kNp") (s := X σ "S") (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.head _)) early
      change ctx.ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X σ "kNp"))]⟩ _
      rw [messageClass]
      exact (f.firingAt ctx.valid).action R[9].actions[0] (.head _)
    · apply recordNext w (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.head _)) (historyPremise ctx f (Nat.le_of_lt (Nat.lt_trans early w.before)) _ (.tail _ (.head _)))
      refine ⟨i,Nat.lt_trans early w.before,?_⟩
      change ctx.ex.trace.actionOccursAt ⟨"Sent",false,[Q (message (X σ "S")),Q (message (v (R[9].actions[1].args[1].inst σ)))]⟩ _
      rw [messageClass,messageClass]
      exact (f.firingAt ctx.valid).action R[9].actions[1] (.tail _ (.head _))
  · -- Out
    exact (pre _ (.head _))
  · -- In
    exact (pre _ (.head _))
  · -- FreshK
    exact freshSafe w f (fresh σ "x") (.head _) (freshIsAtom f _) (by change some "K" ≠ some "Gen"; decide +kernel)
  · -- PubK
    exact publicSafe w f "x"
  · -- App_pair
    exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · -- App_fst
    exact (safeProjections (a := X σ "x1") (pre _ (.head _))).1
  · -- App_snd
    exact (safeProjections (a := X σ "x1") (pre _ (.head _))).2
  · -- App_verify
    exact safeVerify w _ _ _
  · -- App_MAC
    exact publicMac (k := X σ "x1") (pre _ (.head _)) _
  · -- App_f
    exact safeLink (a := X σ "x1") (pre _ (.head _))

end TESLA_Scheme2_lossless.Auth
