import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.ReplaySetup
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.ProtocolProofs.ChannelTag

namespace CP_5G_Prose_authentication_protocol.Channel
open Tamarin.Semantics TamarinDyLean

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
abbrev E := CP_5G_Prose_authentication_protocol.deep.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

private theorem sigOK : SigOK CP_5G_Prose_authentication_protocol.deep.sig :=
  SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (parts_of_report Replay.fragment).1

theorem pairParts {a b c d : Msg FV PV} (h : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :
    cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

/-- Follow the receive, secure-channel, and send premises back through the
concrete firings. The source protocol's separate injection rule records the
whole payload at the point where it enters the channel. -/
theorem originFields {tr : Trace FV PV E} {t r θ} (h : FiringAt CP_5G_Prose_authentication_protocol.deep tr t r θ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "RcvS") (tag : String) (m : Msg FV PV)
    (payload : (p.inst E θ).args[3]? = some (cls (.app "pair" [.pub tag.toUTF8, m]))) :
    (∃ ep ∈ (CP_5G_Prose_authentication_protocol.deep.producers "SndS").filter (channelTagFits 3 tag), ∃ σ : GSubst FV PV,
      ∃ s, s < t ∧ FiringAt CP_5G_Prose_authentication_protocol.deep tr s ep.1 σ ∧
        (ep.2.inst E σ).args = (p.inst E θ).args ∧
        (ep.2.inst E σ).args[3]? = some (cls (.app "pair" [.pub tag.toUTF8, m]))) ∨
    (∃ s, tr.actionOccursAt ⟨"Injected", false, [cls (.app "pair" [.pub tag.toUTF8, m])]⟩ s ∧ s < t) := by
  obtain ⟨rc, hr, τ, t₁, lt₁, receive, eq₁⟩ := h.origin p hp
  rw [name] at hr
  change rc ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[1], CP_5G_Prose_authentication_protocol.deep.rules[1].conclusions[0])] at hr
  obtain rfl := List.mem_singleton.mp hr
  have payload₁ := (congrArg (fun a : GFact FV PV E => a.args[3]?) eq₁).trans payload
  obtain ⟨sec, hs, ρ, t₂, lt₂, secure, eq₂⟩ := receive.origin CP_5G_Prose_authentication_protocol.deep.rules[1].premises[0] (List.getElem_mem ..)
  change sec ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[0], CP_5G_Prose_authentication_protocol.deep.rules[0].conclusions[0]),
    (CP_5G_Prose_authentication_protocol.deep.rules[2], CP_5G_Prose_authentication_protocol.deep.rules[2].conclusions[0])] at hs
  have payload₂ := (congrArg (fun a : GFact FV PV E => a.args[3]?) eq₂).trans payload₁
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · obtain ⟨ep, he, σ, s, lt₃, send, eq₃⟩ := secure.origin CP_5G_Prose_authentication_protocol.deep.rules[0].premises[0] (List.getElem_mem ..)
    have sent := (congrArg (fun a : GFact FV PV E => a.args[3]?) eq₃).trans payload₂
    have a₁ := congrArg (fun f : GFact FV PV E => f.args) eq₁
    have a₂ := congrArg (fun f : GFact FV PV E => f.args) eq₂
    have a₃ := congrArg (fun f : GFact FV PV E => f.args) eq₃
    exact Or.inl ⟨ep, List.mem_filter.mpr ⟨he, channelTagFits_of_arg sigOK (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) 3 tag m σ ep sent⟩, σ, s,
      Std.lt_trans lt₃ (Std.lt_trans lt₂ lt₁), send,
      a₃.trans (a₂.trans a₁), sent⟩
  · have recorded := secure.action CP_5G_Prose_authentication_protocol.deep.rules[2].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Injected", false, [cls (ρ ⟨"x",.msg⟩)]⟩ t₂ at recorded
    change some (cls (ρ ⟨"x",.msg⟩)) = _ at payload₂
    rw [Option.some.inj payload₂] at recorded
    exact Or.inr ⟨t₂, recorded, Std.lt_trans lt₂ lt₁⟩

theorem origin {tr : Trace FV PV E} {t r θ} (h : FiringAt CP_5G_Prose_authentication_protocol.deep tr t r θ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "RcvS") (tag : String) (m : Msg FV PV)
    (payload : (p.inst E θ).args[3]? = some (cls (.app "pair" [.pub tag.toUTF8, m]))) :
    (∃ ep ∈ (CP_5G_Prose_authentication_protocol.deep.producers "SndS").filter (channelTagFits 3 tag), ∃ σ : GSubst FV PV,
      ∃ s, s < t ∧ FiringAt CP_5G_Prose_authentication_protocol.deep tr s ep.1 σ ∧
        (ep.2.inst E σ).args[3]? = some (cls (.app "pair" [.pub tag.toUTF8, m]))) ∨
    (∃ s, tr.actionOccursAt ⟨"Injected", false, [cls (.app "pair" [.pub tag.toUTF8, m])]⟩ s ∧ s < t) := by
  rcases originFields h p hp name tag m payload with ⟨ep,mem,σ,s,lt,fire,_,sent⟩ | injected
  · exact Or.inl ⟨ep,mem,σ,s,lt,fire,sent⟩
  · exact Or.inr injected

end CP_5G_Prose_authentication_protocol.Channel
