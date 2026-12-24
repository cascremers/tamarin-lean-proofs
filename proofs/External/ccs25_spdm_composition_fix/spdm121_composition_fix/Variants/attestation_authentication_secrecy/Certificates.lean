import TamarinDyLean.Replay.Kernel
import TamarinDyLean.ProtocolProofs.GroundBindings
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.RootProtection
import TamarinDyLean.ProtocolProofs.SignedPayload
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace composition_spdm_fix.Certificates
open Tamarin.Semantics GroundExecution SignatureOccurrence
open RootProtection (T E cls)
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private abbrev sites := obligations rules

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def Issued (tr : Trace FV PV E) (i : Rat) (oid pk : Q E) :=
  ∃ ltk : Message, ltk.Built T.sig ∧ ∃ j, j < i ∧
    (tr.actionOccursAt ⟨"Honest",false,[oid,cls ltk,pk]⟩ j ∨
     tr.actionOccursAt ⟨"Attacker",false,[oid,cls ltk,pk]⟩ j)

private theorem hashNotCertificate (n : Nat) (pk tree : Message) :
    cls (.app "h" [tree]) ≠ cls (.app "pair" [.fresh n,pk]) := by
  intro same
  have eq := congrArg (fun x => (Exposure.model n).onClass
    (Exposure.respects (E := E) (by decide +kernel) n) x [false]) same
  change false = decide (n = n) at eq
  simp at eq

theorem issuedOfSite {tr : Trace FV PV E} {i u root tag t ep τ} {id : Nat} {pk : Message}
    (rootEq : root = cls (.fresh tag)) (created : tr.actionOccursAt ⟨"CreateRootCert",false,[root]⟩ u)
    (member : ep ∈ sites) (lt : t < i) (fire : FiringAt T tr t ep.1 τ)
    (hit : value (exactPair (cls (.app "pair" [.fresh id,pk])) root) τ ep.2 ≠ Exposure.clear) :
    Issued tr i (cls (.fresh id)) (cls pk) := by
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[4],sites[5],sites[5],sites[7],sites[7],sites[9],sites[9],sites[11],sites[11],sites[13]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨msg,_⟩ := exact_hit hit
    have parts := pairClassParts (E := E) (by decide +kernel) (by decide +kernel) msg
    change cls (τ ⟨"oid",.fresh⟩) = cls (.fresh id) ∧
      cls (.app "pk" [τ ⟨"ltk",.fresh⟩]) = cls pk at parts
    obtain ⟨n,eq⟩ := fire.sorted ⟨"ltk",.fresh⟩
    refine ⟨τ ⟨"ltk",.fresh⟩,eq ▸ (Value.fresh n).built,t,lt,Or.inl ?_⟩
    rw [← parts.1,← parts.2]
    exact fire.action R[4].actions[1] (List.getElem_mem ..)
  · have ⟨msg,_⟩ := exact_hit hit
    have parts := pairClassParts (E := E) (by decide +kernel) (by decide +kernel) msg
    change cls (τ ⟨"oid",.msg⟩) = cls (.fresh id) ∧
      cls (.app "pk" [τ ⟨"ltk",.fresh⟩]) = cls pk at parts
    obtain ⟨n,eq⟩ := fire.sorted ⟨"ltk",.fresh⟩
    refine ⟨τ ⟨"ltk",.fresh⟩,eq ▸ (Value.fresh n).built,t,lt,Or.inr ?_⟩
    rw [← parts.1,← parts.2]
    exact fire.action R[5].actions[0] (List.getElem_mem ..)
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · exact (hashNotCertificate id pk _ (exact_hit hit).1).elim
  · have eq := (exact_hit hit).2
    apply False.elim
    apply RootProtection.excluded rootEq created fire rules[78].premises[1] (List.getElem_mem ..)
    rw [← eq]
    exact List.mem_singleton_self _

/-- Reading a root-signed pair with a fresh device identifier recovers
the issuing event before this rule, for either certificate-receipt direction. -/
theorem issuedOfInput {tr : Trace FV PV E} {i r σ} (fire : FiringAt T tr i r σ)
    (network root : Fact TheoryTerm) (netPrem : network ∈ r.premises) (rootPrem : root ∈ r.premises)
    (rootName : root.name = "RootCert") (arg m k : TheoryTerm) (inNet : arg ∈ network.args)
    (visible : .signature m k ∈ (SignatureOccurrence.encode arg).fields)
    (rootArg : (root.inst E σ).args[0]? = some (cls (k.inst σ)))
    (id : Nat) (pk : Message) (payload : cls (m.inst σ) = cls (.app "pair" [.fresh id,pk])) :
    Issued tr i (cls (.fresh id)) (cls pk) := by
  let mark := exactPair (cls (.app "pair" [.fresh id,pk])) (cls (k.inst σ))
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have matched : mark (cls (m.inst σ)) (cls (k.inst σ)) = true := by
    classical
    simp [mark,exactPair,payload]
  obtain ⟨ep,hm,τ,t,lt,hf,hit⟩ := earlier mark ok fire network netPrem
    (dirty_signature ok σ inNet visible matched)
  obtain ⟨n,u,rootEq,event⟩ := RootProtection.rootSource fire root rootPrem rootName rootArg
  exact issuedOfSite rootEq event hm lt hf hit

end composition_spdm_fix.Certificates
