import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel
import TamarinDyLean.ProtocolProofs.ChannelOrigin

namespace CP_5G_Prose_authentication_protocol.Path
open Tamarin.Semantics TupleTags

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev sourceTheory := CP_5G_Prose_authentication_protocol.deep
abbrev E := sourceTheory.sig.equations
abbrev Q := MsgE FV PV E
abbrev M := Msg FV PV
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev lit (s : String) : M := .pub s.toUTF8

private theorem sigOK : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem signature : TagSignature FV PV E where
  fstEq := by decide +kernel
  sndEq := by decide +kernel
  literals := by
    intro a b h
    have raw := TamarinDyLean.freeMessage_injective sigOK (by decide)
      (a := lit a) (b := lit b) rfl rfl h
    exact String.toByteArray_inj.mp (Term.pub.inj raw)

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts signature.fstEq signature.sndEq h

theorem fstPair (a b : M) : MsgE.applySym "fst" [cls (pair a b)] = cls a := left_pair signature.fstEq a b
theorem sndPair (a b : M) : MsgE.applySym "snd" [cls (pair a b)] = cls b := right_pair signature.sndEq a b

def Revealed (tr : Trace FV PV E) : Prop :=
  ∃ x : M, x.Built sourceTheory.sig ∧ ∃ t, tr.actionOccursAt ⟨"Rev",false,[cls x,cls (lit "secureChannel")]⟩ t

private theorem transmissionOfTags {tr : Trace FV PV E} (clean : ¬ Revealed tr) {t : Rat} {r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "RcvS")
    (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds (p.inst E σ).args) :
    ∃ ep ∈ (sourceTheory.producers "SndS").filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ τ u, u < t ∧ FiringAt sourceTheory tr u ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  apply fire.channelOrigin p hp "Sec" "SndS" (by rw [name]; decide +kernel) _ signature tags seen
  intro ep he τ u carry
  change ep ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0]),
    (sourceTheory.rules[2],sourceTheory.rules[2].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · decide +kernel
  · exact (clean ⟨τ ⟨"A",.msg⟩,carry.sorted ⟨"A",.msg⟩,u,
      carry.action sourceTheory.rules[2].actions[0] (List.getElem_mem ..)⟩).elim

theorem transmission {tr : Trace FV PV E} (clean : ¬ Revealed tr) {t : Rat} {r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "RcvS") (tag : String) (body : M)
    (payload : (p.inst E σ).args[3]? = some (cls (pair (lit tag) body))) :
    ∃ ep ∈ (sourceTheory.producers "SndS").filter (TamarinDyLean.channelTagFits 3 tag),
      ∃ τ u, u < t ∧ FiringAt sourceTheory tr u ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,he,τ,u,earlier,send,same⟩ := transmissionOfTags clean fire p hp name [] (by simp)
  have field := (congrArg (fun xs : List Q => xs[3]?) same).trans payload
  exact ⟨ep,List.mem_filter.mpr ⟨(List.mem_filter.mp he).1,TamarinDyLean.channelTagFits_of_arg sigOK
    (by decide) (by decide) (by decide) signature.fstEq signature.sndEq 3 tag body τ ep field⟩,τ,u,earlier,send,same⟩

end CP_5G_Prose_authentication_protocol.Path
