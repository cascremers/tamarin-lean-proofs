import Distribution.examples.loops.TESLA_Scheme2.TeslaBeforeDisclosure

namespace TESLA_Scheme2.Auth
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
  · -- Sender0
    obtain ⟨e,lt,_,top⟩ := (historyPremise ctx f _ (.head _))
    have ok : Safe w e.top := topSafe w e (Nat.lt_trans lt early)
    change X σ "kZero" = e.top at top
    rw [← top] at ok
    exact ⟨⟨(pre _ (.tail _ (.tail _ (.head _)))),ok⟩,True.intro⟩
  · -- Receiver0a
    exact ⟨publicSafe w f "S",freshSafe w f (fresh σ "nR") (.head _) (freshIsAtom f _) (by change some "Receiver0b" ≠ some "Gen"; decide +kernel)⟩
  · -- Sender
    apply disclosedSafe w (current := X σ "kNp") (historyPremise ctx f _ (.head _)) early
    change event ctx.ex "Expired" [X σ "kNp"] _
    simp only [event,List.map_cons,List.map_nil,messageClass]
    exact (f.firingAt ctx.valid).action R[7].actions[0] (.head _)
  · -- Sender
    refine ⟨freshSafe w f (msg σ "mN") (.tail _ (.tail _ (.head _))) (historyPremise ctx f _ (.tail _ (.tail _ (.head _)))) (by change some "Sender" ≠ some "Gen"; decide +kernel),?_⟩
    intro _
    refine ⟨i,Nat.lt_trans early w.before,?_⟩
    change event ctx.ex "Sent" [.pair (X σ "mN") (.mac (X σ "kN") (X σ "mN"))] _
    change ctx.ex.trace.actionOccursAt ⟨"Sent",false,[Q (message (v (R[7].actions[1].args[0].inst σ)))]⟩ _
    rw [messageClass]
    exact (f.firingAt ctx.valid).action R[7].actions[1] (.tail _ (.head _))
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

end TESLA_Scheme2.Auth
