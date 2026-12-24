import External.matter_case.case.Variants.LKGT.ExpirySession
import TamarinDyLean.ProtocolProofs.GroundDependency
import TamarinDyLean.ProtocolProofs.GroundRewrite
import TamarinDyLean.ProtocolProofs.GeneratorExponent

namespace MatterCASE.SessionDisclosures
open Tamarin.Semantics GroundExecution ExpirySession
abbrev T := sourceTheory
abbrev V := Value T.sig
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

abbrev initiator := m2
abbrev responder := m10
abbrev fabric := m4
abbrev initiatorPK := m21
abbrev responderPK := m38
abbrev shared := m39
abbrev sessionKey := m117

inductive Side | initiator | responder
  deriving DecidableEq

def disclosed : Side → V | .initiator => initiatorPK | .responder => responderPK
def retained : Side → V | .initiator => responderPK | .responder => initiatorPK

private def right (x : V) := construct T "snd" [x] (by simp only [List.length_cons,List.length_nil]; decide)
private def left (x : V) := construct T "fst" [x] (by simp only [List.length_cons,List.length_nil]; decide)

/-- Both variants use the source's release rule for exactly one participant. -/
private def release : Side → List (Application T)
  | .initiator =>
    [GroundBindings.protocolStep T 6 (by decide) {fresh := [("iEphsK",19)],messages := [("iNid",initiator),("iEphpK",initiatorPK)]},
     observe T m20, right m57, right m56, right m55, left m54, construct T "exp" [responderPK,m20] (by decide)]
  | .responder =>
    [GroundBindings.protocolStep T 7 (by decide) {fresh := [("rEphsK",28)],messages := [("rNid",responder),("rEphpK",responderPK)]},
     observe T m37, right m27, right m26, right m25, right m24, left m23, construct T "exp" [initiatorPK,m37] (by decide)]

private def releaseFabric : List (Application T) :=
  [GroundBindings.protocolStep T 5 (by decide) {messages := [("fid",fabric),("rootPk",m11),("ipk",m3)]},
   observe T m3, construct T "pair" [m65,m90] (by decide), construct T "pair" [m27,m113] (by decide),
   construct T "h" [m114] (by decide),construct T "pair" [m3,m115] (by decide),
   publicName T "SessionKeys", construct T "kdf" [shared,m116,m98] (by decide), send T sessionKey]

/-- The participants finish their ordinary run before either disclosure.
The shared-secret experiments leave the fabric key private. -/
def steps (s : Side) (withFabric : Bool) :=
  witness.take 27 ++ release s ++ [send T shared] ++ (if withFabric then releaseFabric else [])

private def allRules : Representatives T.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules T.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives
private theorem sigOK : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem admissible (s : Side) (f : Bool) : T.IsAdmissibleTrace (actionsTrace (steps s f)) := by
  refine ⟨scenarioTraceWith rep _ (by cases s <;> cases f <;> decide +kernel)
    (by cases s <;> cases f <;> decide +kernel),?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep, MatterCASE.clock_after_expiry.deep,
    MatterCASE.check_with_own_clock.deep, MatterCASE.own_check_with_own_clock.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · intro θ _ x _ y _ t seen
    exact equality_of_rows allRules _ "Eq" (by cases s <;> cases f <;> decide +kernel) x y t seen
  · intro θ _ x _ i j ⟨a,b⟩
    exact (dependency_sound sigOK rfl rep _ "OnlyOnce" [0] [] true
      (by cases s <;> cases f <;> decide +kernel) a b rfl).1 rfl
  · intro θ _ v _ n _ k seen
    exact (absent (steps := steps s f) (by cases s <;> cases f <;> rfl) seen).elim
  · intro θ _ v _ n _ c k ⟨_,seen⟩
    exact (absent (steps := steps s f) (by cases s <;> cases f <;> rfl) seen).elim
  · intro θ _ n _ u k ⟨_,seen⟩
    exact (absent (steps := steps s f) (by cases s <;> cases f <;> rfl) seen).elim

abbrev event (s : Side) (f : Bool) (n : String) (vs : List V) (i : Rat) :=
  (actionsTrace (steps s f)).actionOccursAt ⟨n,false,vs.map (fun v => cls v.term)⟩ i

theorem sharedI (s : Side) : event s false "SS_I" [initiator,responder,fabric,initiatorPK,responderPK,shared] 24 :=
  @hasAction_sound T rep (steps s false) 23 "SS_I" ([initiator,responder,fabric,initiatorPK,responderPK,shared].map Value.term) (by cases s <;> decide +kernel)
theorem sharedR (s : Side) : event s false "SS_R" [responder,initiator,fabric,initiatorPK,responderPK,shared] 27 :=
  @hasAction_sound T rep (steps s false) 26 "SS_R" ([responder,initiator,fabric,initiatorPK,responderPK,shared].map Value.term) (by cases s <;> decide +kernel)
theorem keyI (s : Side) : event s true "SK_I" [initiator,responder,fabric,initiatorPK,responderPK,sessionKey] 24 :=
  @hasAction_sound T rep (steps s true) 23 "SK_I" ([initiator,responder,fabric,initiatorPK,responderPK,sessionKey].map Value.term) (by cases s <;> decide +kernel)
theorem keyR (s : Side) : event s true "SK_R" [responder,initiator,fabric,initiatorPK,responderPK,sessionKey] 27 :=
  @hasAction_sound T rep (steps s true) 26 "SK_R" ([responder,initiator,fabric,initiatorPK,responderPK,sessionKey].map Value.term) (by cases s <;> decide +kernel)

theorem sharedKnown (s : Side) : ∃ t, event s false "K" [shared] t :=
  ⟨_, @hasAction_sound T rep (steps s false) ((steps s false).length - 1) "K" [shared.term]
    (by cases s <;> decide +kernel)⟩

theorem sessionKnown (s : Side) : ∃ t, event s true "K" [sessionKey] t :=
  ⟨_, @hasAction_sound T rep (steps s true) ((steps s true).length - 1) "K" [sessionKey.term]
    (by cases s <;> decide +kernel)⟩

theorem released (s : Side) (f : Bool) : event s f "Leak_Eph" [disclosed s] 28 :=
  @hasAction_sound T rep (steps s f) 27 "Leak_Eph" [(disclosed s).term]
    (by cases s <;> cases f <;> decide +kernel)

theorem fabricReleased (s : Side) : ∃ t, event s true "Leak_IPK" [fabric] t :=
  ⟨_, @hasAction_sound T rep (steps s true) (steps s false).length "Leak_IPK" [fabric.term]
    (by cases s <;> decide +kernel)⟩

private theorem distinctShares : cls initiatorPK.term ≠ cls responderPK.term := by
  intro same
  have eq := TamarinDyLean.public_generator_injective sigOK rfl (by decide) "g".toUTF8 m20.built m37.built same
  exact (by decide : (19 : Nat) ≠ 28) (TamarinDyLean.fresh_cls_inj sigOK eq)

theorem otherPrivate (s : Side) (f : Bool) : ¬ ∃ t, event s f "Leak_Eph" [retained s] t := by
  rintro ⟨t,seen⟩
  obtain ⟨r,used,_,eq⟩ := row_of_occurs seen
  have only : r ∈ [(28,[(disclosed s).term])] := by
    cases s <;> cases f <;> exact used
  obtain rfl := List.mem_singleton.mp only
  have same := (List.cons.inj eq).1
  cases s
  · exact distinctShares same
  · exact distinctShares same.symm

theorem fabricPrivate (s : Side) {x : Message} {t : Rat}
    (seen : (actionsTrace (steps s false)).actionOccursAt ⟨"Leak_IPK",false,[cls x]⟩ t) : False :=
  absent (steps := steps s false) (by cases s <;> rfl) seen

theorem nodePrivate (s : Side) (f : Bool) {x : Message} {t : Rat}
    (seen : (actionsTrace (steps s f)).actionOccursAt ⟨"Leak_NOsK",false,[cls x]⟩ t) : False :=
  absent (steps := steps s f) (by cases s <;> cases f <;> rfl) seen

end MatterCASE.SessionDisclosures
