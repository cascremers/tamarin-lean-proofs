import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Sessions
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4ExponentFlow
import TamarinDyLean.ProtocolProofs.LinearStages

namespace BP_IBS_4.Signature.Exponent
open Tamarin.Semantics
noncomputable section

def weight (tag : Nat) (x : C) := (view tag x []).scalar
def supports (tag : Nat) (x : C) (n : Int) := (view tag x []).point n = true

theorem weightFresh (tag x : Nat) : weight tag (cls (.fresh x)) = if x = tag then 1 else 0 := rfl
theorem supportedShare (tag : Nat) (x : C) (n : Int) :
    supports tag (pmQ x base) n ↔ n = weight tag x := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  change supports tag (pmQ (cls x) (cls (lit "P"))) n ↔ n = weight tag (cls x)
  simp only [pmQ,binaryClass]
  change ((n - weight tag (cls x)) == 0) = true ↔ _
  rw [beq_iff_eq]; omega

theorem keyIndex (tag : Nat) (a m other : C) (n : Int) :
    supports tag (derived a (pmQ m base) other) n ↔
      ∃ j, supports tag other j ∧ weight tag a + weight tag m + j = n := by
  classical
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨m,rfl⟩ := Quotient.exists_rep m
  obtain ⟨other,rfl⟩ := Quotient.exists_rep other
  change supports tag (derived (cls a) (pmQ (cls m) (cls (lit "P"))) (cls other)) n ↔ _
  simp only [derived,pmQ,emQ,binaryClass,unaryClass]
  change decide (∃ i j : Int, ((i - weight tag (cls a) - weight tag (cls m)) == 0) = true ∧
    supports tag (cls other) j ∧ i+j=n) = true ↔
      ∃ j, supports tag (cls other) j ∧ weight tag (cls a) + weight tag (cls m) + j = n
  simp only [decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨i,j,h,s,e⟩
    exact ⟨j,s,by omega⟩
  · rintro ⟨j,s,e⟩
    exact ⟨weight tag (cls a) + weight tag (cls m),j,by omega,s,e⟩

theorem authorityOfI {ex : Exe} (valid : Valid ex) {i σ} (f : Fire ex i R[8] σ) :
    Auth ex (cls (V σ "Auth_pk")) := by
  have h := Execution.Fired.premise_invariant (T := deep) valid (session ex) sessionStep f R[8].premises[0] (.head _)
  change Auth ex (cls (V σ "Auth_pk")) ∧ _ at h
  exact h.1

theorem stateStart {ex : Exe} (valid : Valid ex) {i σ} (f : Fire ex i R[8] σ) :
    ∃ j τ, Fire ex j R[6] τ ∧ cls (F τ "a") = cls (F σ "a") := by
  obtain ⟨ep,found,τ,j,_,g,e⟩ := f.origin valid R[8].premises[0] (.head _)
  change ep ∈ [(R[6],R[6].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,g,Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[7]?) e)⟩

theorem uniqueI {ex : Exe} (valid : Valid ex) {i j σ τ} (f : Fire ex i R[8] σ) (g : Fire ex j R[8] τ)
    (same : cls (F σ "a") = cls (F τ "a")) : i = j := by
  let x := cls (F τ "a")
  have once := LinearStages.fresh (T := deep) valid (by decide +kernel) x
  have one : LinearStages.Single ex "St_Ini_1" (fun args => args[7]? = some x) := by
    apply LinearStages.transfer (T := deep) valid once
    intro ep found j ρ fire hit
    change ep ∈ [(R[6],R[6].conclusions[1])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide,R[6].premises[0],.head _,rfl,rfl,congrArg ([·]) (Option.some.inj hit)⟩
  exact LinearStages.unique (T := deep) one f g (p := R[8].premises[0]) (q := R[8].premises[0])
    (.head _) (.head _) rfl rfl rfl rfl (congrArg some same) rfl

theorem replyClean {ex : Exe} {tag : Nat} (valid : Valid ex) (own : Ephemeral ex tag)
    {i σ} (f : Fire ex i R[8] σ) : Clean tag (cls (V σ "resp_share")) := by
  have safe := f.premise_invariant valid (safeFact tag) (flowStep valid own) R[8].premises[1] (.tail _ (.head _))
  exact fun p => safe (true :: false :: p)

end
end BP_IBS_4.Signature.Exponent
