import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.SignatureExecution
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.PeerCredentials
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.TranscriptTerms
import TamarinDyLean.ProtocolProofs.VerifiedSignature

namespace spdm_kex.ResponseSignatures
open Tamarin.Semantics GroundExecution Certificates SignatureOccurrence
open RootProtection (T E cls)
open PeerCredentials (row)
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev block (a b c d e : Message) := pair a (pair b (pair c (pair d e)))
private abbrev sites := obligations rules
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

private theorem parts {a b c d} (eq : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) eq

private theorem finishNe (v d trans cert a b c x y : Message) :
    cls (.app "h" [pair v (pair d (pair trans (.app "h" [cert])))]) ≠
    cls (.app "h" [block a b c x y]) := by
  intro eq
  have inside := hash_injective (by decide +kernel) eq
  exact hash_ne_pair (by decide +kernel) cert x y (parts (parts (parts inside).2).2).2

theorem originIn {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i t ep τ tag j oid pk} {a b c d e : Message}
    (honest : ex.trace.actionOccursAt (row "Honest" [oid,cls (.fresh tag),pk]) j)
    (member : ep ∈ sites) (lt : t < i) (fire : Execution.Fired T ex t ep.1 τ)
    (hit : value (exactPair (cls (.app "h" [block a b c d e])) (cls (.fresh tag))) τ ep.2 ≠ Exposure.clear) :
    ∃ σ u, u < i ∧ Execution.Fired T ex u R[16] σ ∧ cls (σ ⟨"ltkR",.fresh⟩) = cls (.fresh tag) ∧
      cls (TranscriptTerms.signedR.inst σ) = cls (block a b c d e) := by
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[3],sites[5],sites[5],sites[7]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact ⟨τ,t,lt,fire,(exact_hit hit).2,hash_injective (by decide +kernel) (exact_hit hit).1⟩
  · exact (finishNe _ _ _ _ _ _ _ _ _ (exact_hit hit).1).elim
  · exact (PeerCredentials.excluded honest (fire.firingAt valid) (exact_hit hit).2).elim

theorem checked (adm : T.IsAdmissibleTrace tr) {t r σ} (fire : FiringAt T tr t r σ)
    (a : Fact TheoryTerm) (mem : a ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 10) (by decide)) θ b.sorted
  have seen := fire.action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) t seen)

end spdm_kex.ResponseSignatures
