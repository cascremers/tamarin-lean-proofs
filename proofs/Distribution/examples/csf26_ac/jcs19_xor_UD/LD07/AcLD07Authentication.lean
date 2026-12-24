import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.BeyondACXorLD07
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.ACProofSetup
import ProofReuse.LD07.Authentication

open DY Tamarin
open Tamarin.Notation

namespace LD07.AcAuthentication

run_cmd AcLD07Shared.reuse "#tamarin_proof_traces" "#tamarin_proof_invariant"

#tamarin_proof_invariant_ac
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] :=
  TamarinDyLean.app_of_freeSym sig (by decide) _

run_cmd AcLD07Shared.reuse "theorem pub_label" "/-! ## Sums"

theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a,b] :=
  app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) _

private theorem unit_arity : ∀ n, sig.hasSym "zeroo" n = true → n = 0 := by
  intro n h
  have all : (sig.funs.all fun s => s.name != "zeroo" || s.arity == 0) = true := by decide
  obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp h
  have bound := List.all_eq_true.mp all s hs
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  simp [eq.1,eq.2] at bound
  exact bound

theorem good (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : XGoodU b :=
  isNormal_xgoodU hd sig_multiset sig_dh sig_xor sig_ac (by decide) unit_arity (by decide) h

theorem atom (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : b.view? AppF = none :=
  view_none_of_fresh hd h

private theorem sumComponent {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ xorArgsU b, a.Invariant tr := by
  rw [← acArgs_xorr]
  exact acArgs_Invariant h

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xorr(a,b)).Invariant tr := by
  rw [xor2, ← mkAC_xorr]
  exact mkAC_Invariant (by decide) rfl rfl (by intro e h; cases h; exact ⟨by decide,rfl,rfl⟩)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl | rfl) <;> assumption)

theorem xor_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xorr(a,b)).Publishable tr := by
  rw [xor2, ← mkAC_xorr]
  exact mkAC_publishable (by decide) rfl rfl (by intro e h; cases h; exact ⟨by decide,rfl,rfl⟩)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl | rfl) <;> assumption)

/-- Each component of a public sum is public under this model's labels. -/
theorem even_of_pub {tr : ProofTrace} {v k : Bytes} (hv : v.Publishable tr) (hk : ltk k tr) :
    (xorArgsU v).count k % 2 = 0 := by
  have absent : k ∉ xorArgsU v := by
    rw [← acArgs_xorr]
    intro mem
    exact ltk_not_pub hk (acArgs_publishable (s := xorrSym) (by decide) rfl rfl hv _ mem)
  simp [List.count_eq_zero.mpr absent]

run_cmd AcLD07Shared.reuse "theorem count3" "/-- **The core"

run_cmd AcLD07Shared.reuse "theorem timed_response_of_hash" "/-- **`alive_tag`"

end LD07.AcAuthentication
