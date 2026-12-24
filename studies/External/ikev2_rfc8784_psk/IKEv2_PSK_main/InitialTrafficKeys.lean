import External.ikev2_rfc8784_psk.IKEv2_PSK_main.IKE_SA_existence
import TamarinDyLean.ProtocolProofs.GroundDependency

namespace IKEv2PSK_main.InitialTrafficKeys
open Tamarin.Semantics GroundExecution
abbrev T := IKEv2PSK_main.deep
abbrev V := Value T.sig
abbrev rep := IKE_SA_existence.rep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def pair (a b : V) : V := .app "pair" [a,b] (by simp only [List.length_cons,List.length_nil]; decide)
private def power (a b : V) : V := .app "exp" [a,b] (by simp only [List.length_cons,List.length_nil]; decide)
private def prf (a b : V) : V := .app "prf" [a,b] (by simp only [List.length_cons,List.length_nil]; decide)
private def selected (v : V) (s : String) : V := .app "select" [v,.pub s] (by simp only [List.length_cons,List.length_nil]; decide)
private def hash (v : V) : V := .app "h" [v] (by simp only [List.length_cons,List.length_nil]; decide)

private def tuple (head : V) : List V → V
  | [] => head
  | x :: xs => pair head (tuple x xs)

/-- Each component of a transmitted tuple is available by the pairing equations. -/
private def readTuple (head : V) : List V → List (Application T)
  | [] => []
  | next :: rest =>
    let record := pair head (tuple next rest)
    [construct T "fst" [record] (by simp only [List.length_cons,List.length_nil]; decide),construct T "snd" [record] (by simp only [List.length_cons,List.length_nil]; decide)] ++ readTuple next rest

def initiator : V := .pub "$I"
def responder : V := .pub "$R"
private def ni : V := .fresh 15
private def nr : V := .fresh 24
private def si : V := .fresh 16
private def sr : V := .fresh 25
private def ei : V := .fresh 17
private def er : V := .fresh 26
private def shareI := power (.pub "g") ei
private def shareR := power (.pub "g") er
private def shared := power shareI er
private def seed := prf (pair ni nr) shared
private def context := pair ni (pair nr (pair si sr))
private def material := pair seed context

def traffic (label : String) := hash (selected material label)
def preshared (label : String) := prf (.fresh 10) (pair (traffic label) (.pub "0x01"))

private def labels (label : String) : List (Application T) :=
  [publicName T label, construct T "select" [material,.pub label] (by simp only [List.length_cons,List.length_nil]; decide),
   construct T "h" [selected material label] (by simp only [List.length_cons,List.length_nil]; decide),send T (traffic label)]

/-- Use the completed exchange from the source executability proof. The
responder then exercises the model's explicit post-quantum DH release rule. -/
def steps := IKE_SA_existence.witness ++
  [GroundBindings.protocolStep T 0 (by decide) {publicNames := [("I","$R")],messages := [("k",er)]},
   observe T er] ++
  readTuple si [.pub "IKE_SA_INIT",.pub "msg1",.pub "flag_i",shareI,ni,.pub "USE_PPK"] ++
  readTuple si [sr,.pub "IKE_SA_INIT",.pub "msg1",.pub "flag_r",shareR,nr,.pub "USE_PPK"] ++
  [construct T "exp" [shareI,er] (by decide),
   construct T "pair" [ni,nr] (by decide), construct T "prf" [pair ni nr,shared] (by decide),
   construct T "pair" [si,sr] (by decide),construct T "pair" [nr,pair si sr] (by decide),
   construct T "pair" [ni,pair nr (pair si sr)] (by decide),construct T "pair" [seed,context] (by decide)] ++
  labels "ai" ++ labels "ar" ++ labels "er"

private theorem signatureOK : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem admissible : T.IsAdmissibleTrace (actionsTrace steps) := by
  refine ⟨scenarioTraceWith rep steps (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [UniqueID.deep, UniqueID2.deep, UniquePSK.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · intro θ _ id _ a _ b _ i j ⟨first,second⟩
    have dep := dependency_sound signatureOK (by decide) rep steps "UniqueID" [0] [1] false
      (by decide +kernel) first second rfl
    exact Msg.cls_eq_iff.mp (List.cons.inj dep.2).1
  · intro θ _ id _ id' _ a _ i j ⟨first,second⟩
    have dep := dependency_sound signatureOK (by decide) rep steps "UniqueID" [1] [0] false
      (by decide +kernel) first second rfl
    exact Msg.cls_eq_iff.mp (List.cons.inj dep.2).1
  · intro θ _ a _ b _ p _ p' _ i j ⟨first,second⟩
    have dep := dependency_sound signatureOK (by decide) rep steps "UniquePSK" [0,1] [2] false
      (by decide +kernel) first second rfl
    exact Msg.cls_eq_iff.mp (List.cons.inj dep.2).1

def fields : List V := [initiator,responder,preshared "d",traffic "ai",traffic "ar",
  traffic "ei",traffic "er",preshared "pi",preshared "pr"]

theorem made : (actionsTrace steps).actionOccursAt ⟨"KeysMade",false,(fields.map Value.term).map (Msg.cls _)⟩ 30 :=
  @hasAction_sound T rep steps 29 "KeysMade" (fields.map Value.term) (by decide +kernel)

abbrev observed (label : String) := ∃ j, (actionsTrace steps).actionOccursAt
  ⟨"K",false,[Msg.cls T.sig.equations (traffic label).term]⟩ j

theorem observedAI : observed "ai" := ⟨_, @hasAction_sound T rep steps (steps.length - 9)
  "K" [(traffic "ai").term] (by decide +kernel)⟩
theorem observedAR : observed "ar" := ⟨_, @hasAction_sound T rep steps (steps.length - 5)
  "K" [(traffic "ar").term] (by decide +kernel)⟩
theorem observedER : observed "er" := ⟨_, @hasAction_sound T rep steps (steps.length - 1)
  "K" [(traffic "er").term] (by decide +kernel)⟩

end IKEv2PSK_main.InitialTrafficKeys
