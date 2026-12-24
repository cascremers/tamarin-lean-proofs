import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.can_reach_fin_resp
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundDependency

namespace spdm_kex.ResponderSession
open Tamarin.Semantics GroundExecution
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
abbrev T := spdm_kex.deep
abbrev V := Value T.sig
abbrev paired := can_reach_fin_resp.witness
abbrev rep := can_reach_fin_resp.rep

private def binding (i : Nat) (name : String) (hi : i < paired.length := by decide) : V :=
  ⟨paired[i].subst ⟨name,.msg⟩,paired[i].sorted ⟨name,.msg⟩⟩

private def part (v : V) (n : Nat) := (v.children (by decide))[n]?.getD (.pub "")
private def rest (v : V) : Nat → V | 0 => v | n+1 => rest (part v 1) n
private def element (v : V) (n : Nat) := part (rest v n) 0

/-- Projections of the returned fields in the negotiated SPDM response. -/
private def readResponse (v : V) : Nat → List (Application T)
  | 0 => []
  | n+1 => [construct T "fst" [v] (by simp only [List.length_cons,List.length_nil]; decide +kernel),construct T "snd" [v] (by simp only [List.length_cons,List.length_nil]; decide +kernel)] ++ readResponse (part v 1) n

private def cert := binding 70 "x"
private def request := binding 79 "x"
private def response := binding 85 "x"
private def finish := binding 89 "x"
private def shared := part (binding 91 "handshake_secret") 0

/-- One responder-authenticated handshake with a separate requester. The requester
uses its own nonce, DH exponent and session identifier, the responder certificate,
and the signed response. No requester-role instrumentation is needed. -/
def steps : List (Application T) :=
  let parameters := paired.take 53
  let negotiation := (paired.drop 58).take 10
  let certificate := [observe T cert,construct T "snd" [cert] (by decide +kernel)]
  let locals := localNonce T 89 ++ localNonce T 90 ++ localNonce T 91
  let requester := assemble (T := T) (by decide) [] request ++ [send T request]
  let keyExchange := (paired.drop 80).take 5
  let returned := readResponse response 7
  let deriveShared := construct T "exp" [element response 5,.fresh 90] (by decide +kernel)
  let inputs := [request,response,part cert 1,element response 2,element response 4,element response 5,
    element response 6,rest response 7,shared]
  parameters ++ negotiation ++ certificate ++ locals ++ requester ++ keyExchange ++ returned ++ [deriveShared] ++
    assemble (T := T) (by decide) (inputs.map (·.term)) finish ++ [send T finish,paired[90],paired[91]]

abbrev trace := actionsTrace steps
abbrev row (n : String) (xs : List (MsgE FV PV T.sig.equations)) : GFact FV PV T.sig.equations := ⟨n,false,xs⟩

theorem single (name : String) (pos : Nat) (checked : positions steps name = [pos]) {i j xs ys}
    (one : trace.actionOccursAt (row name xs) i) (two : trace.actionOccursAt (row name ys) j) : i = j := by
  obtain ⟨t,ht,rfl⟩ := position_of_occurs one
  obtain ⟨u,hu,rfl⟩ := position_of_occurs two
  change t ∈ positions steps name at ht
  change u ∈ positions steps name at hu
  rw [checked,List.mem_singleton] at ht hu
  rw [ht,hu]

private theorem sigOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem admissible : T.IsAdmissibleTrace trace := by
  refine ⟨scenarioTraceWith rep steps (by decide +kernel) (by decide +kernel),?_⟩
  intro r hr
  change r ∈ [spdm_kex.OneSharedPK.deep,spdm_kex.OneCertificate.deep,spdm_kex.SingleRootCert.deep,
    spdm_kex.ResUniqueThreadsInit.deep,spdm_kex.ResUniqueThreadsResp.deep,spdm_kex.resetGetVersionInit.deep,
    spdm_kex.updateKey.deep,spdm_kex.singleKeyUpdate.deep,spdm_kex.rep_endSession.deep,
    spdm_kex.init_endSession.deep,spdm_kex.equality.deep,spdm_kex.inequality.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ _ _ _ _ _ _ _ ⟨x,_⟩
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ _ _ _ _ ⟨x,y⟩
    exact single "OneCert" 62 (by decide +kernel) x y
  · intro θ _ _ _ ⟨x,y⟩
    exact single "RootOnce" 60 (by decide +kernel) x y
  · intro θ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,_⟩
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,y⟩
    have cols := (dependency_sound sigOK (by decide) rep steps "CurrentThreadR" [] [1,2] false (by decide +kernel) x y rfl).2
    exact ⟨Msg.cls_eq_iff.mp (List.cons.inj (List.cons.inj cols).2).1,Msg.cls_eq_iff.mp (List.cons.inj cols).1⟩
  · intro θ _ _ _ _ _ _ _ _ _ _ _ ⟨x,_⟩
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ _ _ _ _ _ _ _ _ _ _ _ k ⟨current,_⟩
    exact (absent (steps := steps) (by rfl) current).elim
  · intro θ _ _ _ _ _ _ _ _ _ ⟨x,_⟩
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ _ _ _ _ _ _ _ _ _ x
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ _ _ _ _ _ _ _ _ _ x
    exact (absent (steps := steps) (by rfl) x).elim
  · intro θ _ x _ y _ t seen
    exact equality_of_rows rep steps "Eq" (by decide +kernel) x y t seen
  · intro θ _ _ _ _ _ _ x
    exact (absent (steps := steps) (by rfl) x).elim

end spdm_kex.ResponderSession
