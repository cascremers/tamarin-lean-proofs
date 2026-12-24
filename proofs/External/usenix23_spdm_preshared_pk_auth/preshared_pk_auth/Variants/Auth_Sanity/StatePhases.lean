import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.SignedRecord
import TamarinDyLean.ProtocolProofs.ChannelOrigin

namespace spdm_pk_auth.StatePhases
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord TupleTags

theorem signature : TagSignature FV PV E := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a b eq
  exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eq))

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (col : Nat) (stage : String)
    (holds : (⟨col,[],stage⟩ : Tag).holds (p.inst E σ).args) :
    ∃ ep ∈ (T.producers p.name).filter (fun ep => (⟨col,[],stage⟩ : Tag).fits ep.2), ∃ τ j,
      j < i ∧ Execution.Fired T ex j ep.1 τ ∧ ep.2.inst E τ = p.inst E σ := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
  have fit := (⟨col,[],stage⟩ : Tag).fits_of_holds signature.fstEq signature.sndEq signature.literals ep.2 τ (eq ▸ holds)
  exact ⟨ep,List.mem_filter.mpr ⟨he,fit⟩,τ,j,lt,made,eq⟩

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) : a.args[i]? = b.args[i]? :=
  congrArg (fun p : GFact FV PV E => p.args[i]?) eq

end spdm_pk_auth.StatePhases
