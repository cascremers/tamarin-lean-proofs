import External.Shared.ProSeAKA.CompletionSignals
import TamarinDyLean.ProtocolProofs.LinearStages

namespace CorpusLarge.Prose.SinglePacket
open Tamarin.Semantics Derivation
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def packet (m : Variant) (tag : String) (key : m.Q) (xs : List m.Q) :=
  xs[0]? = some key ∧ ∃ body : M, xs[3]? = some (m.cls (pair (lit tag) body))

inductive Request | relay | home
def Request.tag : Request → String | .relay => "relaykeyrequest" | .home => "ProseAuthenticateRequest"

private theorem tagged {m : Variant} (tag : String) (ep : Rule × Fact TheoryTerm) (σ : GSubst FV PV)
    {key} (sel : packet m tag key (ep.2.inst m.equations σ).args) : TamarinDyLean.channelTagFits 3 tag ep = true := by
  obtain ⟨_,body,eq⟩ := sel
  cases m
  · exact TamarinDyLean.channelTagFits_of_arg CP_5G_Prose_authentication_protocol.Path.sessionSig (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) 3 tag body σ ep eq
  · exact TamarinDyLean.channelTagFits_of_arg UP_5G_Prose_authentication_protocol.Path.sessionSig (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) 3 tag body σ ep eq

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
private theorem send (req : Request) (key : m.Q) :
    LinearStages.Single ex "SndS" (packet m req.tag key) := by
  apply LinearStages.transfer valid (LinearStages.fresh valid (by cases m <;> decide +kernel) key)
  intro ep he i σ _ selected
  have candidate := List.mem_filter.mpr ⟨he,tagged req.tag ep σ selected⟩
  cases m <;> cases req
  · let r := Variant.cp.theory.rules[19]
    change ep ∈ [(r,r.conclusions[1])] at candidate
    obtain rfl := List.mem_singleton.mp candidate
    exact ⟨by decide +kernel,r.premises[0],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj selected.1)⟩
  · let r := Variant.cp.theory.rules[20]
    change ep ∈ [(r,r.conclusions[1])] at candidate
    obtain rfl := List.mem_singleton.mp candidate
    exact ⟨by decide +kernel,r.premises[1],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj selected.1)⟩
  · let r := Variant.up.theory.rules[19]
    change ep ∈ [(r,r.conclusions[1])] at candidate
    obtain rfl := List.mem_singleton.mp candidate
    exact ⟨by decide +kernel,r.premises[0],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj selected.1)⟩
  · let r := Variant.up.theory.rules[20]
    change ep ∈ [(r,r.conclusions[1])] at candidate
    obtain rfl := List.mem_singleton.mp candidate
    exact ⟨by decide +kernel,r.premises[1],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj selected.1)⟩

include valid in
theorem receive (clean : NoChannelLeak m ex) (req : Request) (key : m.Q) :
    LinearStages.Single ex "RcvS" (packet m req.tag key) := by
  let R := Variant.cp.theory.rules
  have bounded : LinearStages.Single ex "Sec" (packet m req.tag key) := by
    apply LinearStages.transfer valid (send valid req key)
    intro ep he i σ fire selected
    have candidates : m.theory.producers "Sec" = [(R[0],R[0].conclusions[0]),(R[2],R[2].conclusions[0])] := by cases m <;> rfl
    rw [candidates] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide +kernel,R[0].premises[0],List.getElem_mem ..,rfl,rfl,selected⟩
    · cases m <;> exact (clean ⟨σ ⟨"A",.msg⟩,fire.sorted ⟨"A",.msg⟩,_,(fire.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide +kernel))⟩).elim
  apply LinearStages.transfer valid bounded
  intro ep he i σ _ selected
  have candidates : m.theory.producers "RcvS" = [(R[1],R[1].conclusions[0])] := by cases m <;> rfl
  rw [candidates] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide +kernel,R[1].premises[0],List.getElem_mem ..,rfl,rfl,selected⟩

end CorpusLarge.Prose.SinglePacket
