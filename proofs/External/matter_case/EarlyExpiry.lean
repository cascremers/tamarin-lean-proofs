import External.matter_case.case.Variants.LKGT.ExpirySession
import TamarinDyLean.ProtocolProofs.GroundRewrite

import TamarinDyLean.ProtocolProofs.GroundDependency

namespace MatterCASE.EarlyExpiry
open Tamarin.Semantics GroundExecution ExpirySession

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Apply the two ordinary expiry transitions immediately after both nodes
have been commissioned. The local clocks have not yet caught up. -/
def steps := witness.take 10 ++ witness.drop 27 ++ (witness.drop 10).take 17

private def allRules : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace steps) := by
  refine ⟨scenarioTraceWith rep steps (by decide +kernel) (by decide +kernel),?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep, MatterCASE.clock_after_expiry.deep,
    MatterCASE.check_with_own_clock.deep, MatterCASE.own_check_with_own_clock.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · intro θ _ x _ y _ t seen
    exact equality_of_rows allRules steps "Eq" (by decide +kernel) x y t seen
  · intro θ _ x _ i j ⟨a,b⟩
    let ok : TamarinDyLean.SigOK sourceTheory.sig :=
      .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
    exact (dependency_sound ok rfl rep steps "OnlyOnce" [0] [] true (by decide +kernel) a b rfl).1 rfl
  · intro θ _ v _ n _ k seen
    exact (absent (steps := steps) (by rfl) seen).elim
  · intro θ _ v _ n _ c k ⟨_,seen⟩
    exact (absent (steps := steps) (by rfl) seen).elim
  · intro θ _ n _ u k ⟨_,seen⟩
    exact (absent (steps := steps) (by rfl) seen).elim

def initiator := m2
def responder := m10
def fabric := m4
def initiatorPK := m21
def responderPK := m38
def sessionKey := m117
def data : Value sourceTheory.sig := .app "pair" [m21,.app "pair" [m38,.app "pair" [m35,m40] (by decide)] (by decide)] (by decide)
private abbrev event (n : String) (vs : List (Value sourceTheory.sig)) (i : Rat) :=
  (actionsTrace steps).actionOccursAt ⟨n,false,vs.map (fun v => Msg.cls _ v.term)⟩ i

theorem expiredI : event "NOC_Expired" [initiator] 11 :=
  hasAction_sound (i := 10) (rep := rep) («as» := steps) (name := "NOC_Expired")
    (args := [initiator.term]) (by decide +kernel)

theorem expiredR : event "NOC_Expired" [responder] 12 :=
  hasAction_sound (i := 11) (rep := rep) («as» := steps) (name := "NOC_Expired")
    (args := [responder.term]) (by decide +kernel)

theorem commitI : event "Commit_I" [initiator,responder,fabric,data] 26 :=
  hasAction_sound (i := 25) (rep := rep) («as» := steps) (name := "Commit_I")
    (args := [initiator.term,responder.term,fabric.term,data.term]) (by decide +kernel)

theorem commitR : event "Commit_R" [responder,initiator,fabric,initiatorPK,responderPK,sessionKey] 29 :=
  hasAction_sound (i := 28) (rep := rep) («as» := steps) (name := "Commit_R")
    (args := [responder.term,initiator.term,fabric.term,initiatorPK.term,responderPK.term,sessionKey.term]) (by decide +kernel)

end MatterCASE.EarlyExpiry
