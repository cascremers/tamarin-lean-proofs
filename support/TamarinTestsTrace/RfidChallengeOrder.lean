import TamarinDyLean.Traces.Origin

namespace Tamarin
open DY

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F] [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- A reader logs its challenge immediately after generating the nonce.
A tag response that already contains this nonce belongs to a later event. -/
theorem StepAt.challenge_before (hd : TraceDisjoint F A)
    {rules : List (Rule F A)} {es pre : List (Entry F A)} {r : Rule F A} {σ : r.Vars} {hs : List Nat}
    (st : StepAt rules es pre r σ hs) (single : r.nFresh = 1) {challenge tag : A} {j : Nat}
    (emit : challenge ∈ r.actions σ (freshVec pre.length r.nFresh))
    (different : tag ∉ r.actions σ (freshVec pre.length r.nFresh))
    (response : ActionAt (build es) j (.user tag)) (born : pre.length < j) :
    ∃ c, ActionAt (build es) c (.user challenge) ∧ c < j := by
  let c := pre.length + r.nFresh
  refine ⟨c,(actionAt_build hd es _ _).2 ⟨_,st.event,by simp [Rule.instAt,mkInstance,emit]⟩,?_⟩
  have ne : c ≠ j := by
    rintro rfl
    obtain ⟨ri,hit,mem⟩ := (actionAt_build hd es _ _).1 response
    rw [st.event] at hit
    cases hit
    exact different (by simpa [Rule.instAt,mkInstance] using mem)
  dsimp [c] at *
  omega

end Tamarin
