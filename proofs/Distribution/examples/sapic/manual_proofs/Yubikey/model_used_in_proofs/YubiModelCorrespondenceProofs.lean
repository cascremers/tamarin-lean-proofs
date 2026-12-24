import ProofReuse.YubiKey.ModelCorrespondence
import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.Theory
import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.YubiModelProofs

run_cmd SharedProofCommands.check "YubiOwner.lean" (ProofReuse.YubiKey.ModelCorrespondence.YubiOwner)
run_cmd SharedProofCommands.check "YubiMarks.lean" (ProofReuse.YubiKey.ModelCorrespondence.YubiMarks)
run_cmd SharedProofCommands.check "YubiPress.lean" (ProofReuse.YubiKey.ModelCorrespondence.YubiPress)


namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev D := T.protocolAndDeductionRules.drop T.rules.length

namespace Target

def firstArg (p : F) := p.args[0]?.getD (cls (lit ""))

/-- Until a matching press, the selected key and ciphertext are absent
from every public field. Check deduction and device outputs separately. -/
theorem network {d : Target} (valid : Valid d.ex) {p limit} (owner : Owner d.ex p d.k)
    (quiet : ¬ Press d.ex p d.k d.t (time limit)) {i r σ} (f : Fire d.ex i r σ)
    (a : Fact TheoryTerm) (mem : a ∈ r.premises) (kind : a.name ∈ ["In","Out","K"])
    (bound : i < limit) : d.Clear (firstArg (a.inst E σ)) := by
  induction i using Nat.strongRecOn generalizing r σ a with
  | ind i ih =>
    obtain ⟨ep,found,τ,j,lt,g,same⟩ := f.origin valid a mem
    rw [← same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with h | h | h <;> rw [h] at found
    · change ep ∈ [(D[1],D[1].conclusions[0])] at found
      obtain rfl := List.mem_singleton.mp found
      exact ih j lt g D[1].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound)
    · change ep ∈ [(r31,r31.conclusions[1]),(r48,r48.conclusions[1])] at found
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl
      · exact public_id valid g
      · exact issued_packet valid owner quiet (Nat.lt_trans lt bound) g
    · change ep ∈ [(D[0],D[0].conclusions[0]),
        (D[2],D[2].conclusions[0]),
        (D[3],D[3].conclusions[0]),
        (D[4],D[4].conclusions[0]),
        (D[5],D[5].conclusions[0]),
        (D[6],D[6].conclusions[0]),
        (D[7],D[7].conclusions[0]),
        (D[8],D[8].conclusions[0]),
        (D[9],D[9].conclusions[0]),
        (D[10],D[10].conclusions[0]),
        (D[11],D[11].conclusions[0]),
        (D[12],D[12].conclusions[0])] at found
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (ih j lt g D[0].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
      · exact d.fresh (independent valid g ⟨"x",.fresh⟩ (.head _) (by decide))
      · obtain ⟨a,ha⟩ := g.sorted ⟨"x",.pub⟩
        change d.Clear (cls (τ ⟨"x",.pub⟩))
        rw [ha]
        exact fun _ => rfl
      · exact d.make_pair (x := v τ "x1") (y := v τ "x2")
          (ih j lt g D[4].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
          (ih j lt g D[4].premises[1] (.tail _ (.head _)) (by decide) (Nat.lt_trans lt bound))
      · exact fun path => (ih j lt g D[5].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound)) (false::path)
      · exact fun path => (ih j lt g D[6].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound)) (true::path)
      · exact d.encrypt (x := v τ "x1") (k := v τ "x2")
          (ih j lt g D[7].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
          (ih j lt g D[7].premises[1] (.tail _ (.head _)) (by decide) (Nat.lt_trans lt bound))
      · exact d.decrypt (x := v τ "x1") (k := v τ "x2")
          (ih j lt g D[8].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
          (ih j lt g D[8].premises[1] (.tail _ (.head _)) (by decide) (Nat.lt_trans lt bound))
      · exact d.join (x := v τ "x1") (y := v τ "x2")
          (ih j lt g D[9].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
          (ih j lt g D[9].premises[1] (.tail _ (.head _)) (by decide) (Nat.lt_trans lt bound))
      · exact (ih j lt g D[10].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
      · exact (ih j lt g D[11].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))
      · exact d.split_join (x := v τ "x") (y := v τ "y") (ih j lt g D[12].premises[0] (.head _) (by decide) (Nat.lt_trans lt bound))

end Target

theorem correspondence {ex : X} (valid : Valid ex) (adm : Admits ex)
    {p k t u} (seen : Occ ex "Login" [p,k,t] u) : Press ex p k t u := by
  obtain ⟨i,σ,f,rfl,rfl,rfl,rfl⟩ := login_origin valid seen
  obtain ⟨_,_,a⟩ := registered valid adm f
  have owner := initial_owner valid a
  obtain ⟨j,τ,lt,g,hk,ht⟩ := server_input valid f
  let d : Target := ⟨ex,key σ,tc σ⟩
  apply Classical.byContradiction
  intro quiet
  have clear := Target.network (d := d) valid owner quiet g r3.premises[1]
    (.tail _ (.head _)) (by decide) lt
  have owned := owner.registered valid
  rw [← hk] at owned
  exact d.detected τ owned hk ht clear

end Yubikey.Counter

namespace Yubikey
open Tamarin.Semantics Counter

theorem one_count_foreach_login_proof : one_count_foreach_login := by
  intro tr adm θ _ t k _ p _ x _ login
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact correspondence (ex := ex) (p := cls p) (k := cls k) (t := cls x) valid adm.2 login

theorem injective_correspondance_proof : injective_correspondance := by
  intro tr adm θ _ t k _ p _ x _ login
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact ⟨correspondence (ex := ex) (p := cls p) (k := cls k) (t := cls x) valid adm.2 login,
    fun _ other => unique (ex := ex) (p := cls p) (k := cls k) (a := cls x) valid adm.2 other login⟩

#tamarin_check_axioms one_count_foreach_login_proof
#tamarin_check_axioms injective_correspondance_proof

end Yubikey
