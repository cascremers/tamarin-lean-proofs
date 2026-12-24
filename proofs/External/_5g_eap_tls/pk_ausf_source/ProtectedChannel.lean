import External._5g_eap_tls.pk_ausf_source.Trace
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace «5G_EAP_TLS».Channel
open Tamarin.Semantics TupleTags

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev sourceTheory := «5G_EAP_TLS».deep
abbrev E := sourceTheory.sig.equations
abbrev Q := MsgE FV PV E
abbrev M := Msg FV PV
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev lit (s : String) : M := .pub s.toUTF8

theorem litInj (a b : String) (h : cls (lit a) = cls (lit b)) : a = b := by
  apply String.toByteArray_inj.mp
  apply Classical.byContradiction
  intro ne
  exact distinctFreeMessages (lit a) (lit b) rfl rfl (fun eq => ne (Term.pub.inj eq)) h

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem fstPair (a b : M) : MsgE.applySym "fst" [cls (pair a b)] = cls a := left_pair (by decide +kernel) a b
theorem sndPair (a b : M) : MsgE.applySym "snd" [cls (pair a b)] = cls b := right_pair (by decide +kernel) a b

private theorem fits {ep : Rule × Fact TheoryTerm} {σ : GSubst FV PV} {args : List Q}
    (tags : List Tag) (same : (ep.2.inst E σ).args = args) (seen : ∀ tag ∈ tags, tag.holds args) :
    tags.all (fun tag => tag.fits ep.2) = true := by
  apply List.all_eq_true.mpr
  intro tag h
  exact tag.fits_of_holds (by decide +kernel) (by decide +kernel) litInj _ σ (same ▸ seen tag h)

theorem emission {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {t : Rat} {name : String} {args : List Q} (event : tr.actionOccursAt ⟨name,false,args⟩ t)
    (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds args) :
    ∃ ep ∈ (sourceTheory.emitters name).filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ σ, FiringAt sourceTheory tr t ep.1 σ ∧ (ep.2.inst E σ).args = args := by
  obtain ⟨ep,he,σ,fire,eq⟩ := Theory.firing_of_action valid event
  have same := congrArg (fun f : GFact FV PV E => f.args) eq
  exact ⟨ep,List.mem_filter.mpr ⟨he,fits tags same seen⟩,σ,fire,same⟩

/-- The secure receive and transport rules both copy every field. Thus the
original sender and receiver as well as the payload identify the earlier send. -/
theorem transmission {tr : Trace FV PV E} {t : Rat} {r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "In_S")
    (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds (p.inst E σ).args) :
    ∃ ep ∈ (sourceTheory.producers "Out_S").filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ τ u, u < t ∧ FiringAt sourceTheory tr u ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,he,τ,u,lt1,deliver,eq1⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(sourceTheory.rules[1],sourceTheory.rules[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,v,lt2,transport,eq2⟩ := deliver.origin sourceTheory.rules[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,π,w,lt3,send,eq3⟩ := transport.origin sourceTheory.rules[0].premises[0] (List.getElem_mem ..)
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have same : (ep.2.inst E π).args = (p.inst E σ).args := a3.trans (a2.trans a1)
  exact ⟨ep,List.mem_filter.mpr ⟨he,fits tags same seen⟩,π,w,Std.lt_trans lt3 (Std.lt_trans lt2 lt1),send,same⟩

end «5G_EAP_TLS».Channel
