import External._5g_eap_tls.pk_ausf_source.SessionPaths
import TamarinDyLean.ProtocolProofs.LinearStages

namespace «5G_EAP_TLS».SessionKeyBudget
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel
abbrev T := sourceTheory
abbrev R := T.rules
abbrev Exe := Execution FV PV E
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev prf (a b c : M) : M := .app "PRF" [a,b,c]
abbrev kdf (k sn : M) : M := .app "KDF" [pair k sn]
abbrev srcTag : Tag := ⟨3,[.left],"authReq_succ"⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Schedule where
  client : M
  prekey : M
  server : M
  network : M
  builtServer : server.Built T.sig
  builtInput : (pair (prf client prekey server) network).Built T.sig

abbrev Schedule.session (s : Schedule) := prf s.client s.prekey s.server
abbrev Schedule.key (s : Schedule) := kdf s.session s.network
abbrev At (i : Nat) (key : Q) (xs : List Q) := xs[i]? = some key

def Packet (key : Q) (xs : List Q) : Prop :=
  srcTag.holds xs ∧ (xs[3]?).map (field [.right,.right,.right,.right]) = some key

abbrev success (id sub key : M) := pair (lit "authReq_succ") (pair (lit "Success") (pair id (pair sub key)))

theorem packet {xs : List Q} {id sub key : M} (h : xs[3]? = some (cls (success id sub key))) :
    Packet (cls key) xs := by
  constructor
  · change (xs[3]?).map (field [.left]) = _
    rw [h]; simp only [Option.map_some,success,field,fstPair]
    rfl
  · rw [h]; simp only [Option.map_some,success,field,sndPair]

private theorem packetKey {xs : List Q} {id sub key : M} {x} (h : xs[3]? = some (cls (success id sub key)))
    (hit : Packet x xs) : cls key = x := by
  have eq := hit.2
  rw [h] at eq
  simpa only [Option.map_some,success,field,sndPair,Option.some.injEq] using eq

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem authState (s : Schedule) : LinearStages.Single ex "St_4_AUSF" (At 13 (cls s.session)) := by
  have initial := LinearStages.fresh valid (by decide +kernel) (cls s.server)
  have started : LinearStages.Single ex "St_3_AUSF" (At 6 (cls s.server)) := by
    apply LinearStages.transfer valid initial
    intro ep he i σ fire hit
    change ep ∈ [(R[20],R[20].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide, R[20].premises[1],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj hit)⟩
  apply LinearStages.transfer valid started
  intro ep he i σ fire hit
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (prf (v σ "Rue1") (v σ "Rprekey") (v σ "Rausf")) = cls s.session := Option.some.inj hit
  have nonce := TamarinDyLean.free_application_argument sessionSig (f := "PRF")
    (xs := [v σ "Rue1",v σ "Rprekey",v σ "Rausf"]) (ys := [s.client,s.prekey,s.server])
    (by decide) (by decide : T.sig.hasSym "PRF" 3 = true) (by decide : T.sig.hasSym "PRF" 3 = true) same 2 rfl rfl (T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"Rausf",.msg⟩) (by decide)) s.builtServer
  exact ⟨by decide,R[24].premises[0],List.getElem_mem ..,rfl,rfl,congrArg some nonce⟩

theorem sessionField {s : Schedule} {k sn : M} (built : (pair k sn).Built T.sig)
    (same : cls (kdf k sn) = cls s.key) : cls k = cls s.session := by
  exact (parts (TamarinDyLean.free_application_argument sessionSig (f := "KDF")
    (xs := [pair k sn]) (ys := [pair s.session s.network]) (by decide) (by decide : T.sig.hasSym "KDF" 1 = true) (by decide : T.sig.hasSym "KDF" 1 = true)
    same 0 rfl rfl built s.builtInput)).1

include valid in
theorem ready (s : Schedule) : LinearStages.Single ex "In_S" (Packet (cls s.key)) := by
  have sent : LinearStages.Single ex "Out_S" (Packet (cls s.key)) := by
    apply LinearStages.transfer valid (authState valid s)
    intro ep he i σ fire hit
    have tagged := Tag.fits_of_holds srcTag (E := E) (by decide +kernel) (by decide +kernel) (fun a b eq => litInj a b eq) ep.2 σ hit.1
    have member : ep ∈ (T.producers "Out_S").filter (fun z => srcTag.fits z.2) := List.mem_filter.mpr ⟨he,tagged⟩
    change ep ∈ [(R[28],R[28].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have same := packetKey (id := v σ "idUE") (sub := v σ "supi") (key := kdf (v σ "Ksession") (v σ "idSN")) rfl hit
    have seed := sessionField (s := s) (T.built_term (by intro h; contradiction) fire.sorted
      (.app "pair" [.var ⟨"Ksession",.msg⟩,.var ⟨"idSN",.msg⟩]) (by decide)) same
    exact ⟨by decide,R[28].premises[0],List.getElem_mem ..,rfl,rfl,congrArg some seed⟩
  have wire : LinearStages.Single ex "Sec" (Packet (cls s.key)) := by
    apply LinearStages.transfer valid sent
    intro ep he i σ fire hit
    change ep ∈ [(R[0],R[0].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide,R[0].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  apply LinearStages.transfer valid wire
  intro ep he i σ fire hit
  change ep ∈ [(R[1],R[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide,R[1].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩

include valid in
theorem acceptedState (s : Schedule) : LinearStages.Single ex "St_8_SEAF" (At 12 (cls s.key)) := by
  apply LinearStages.transfer valid (ready valid s)
  intro ep he i σ fire hit
  change ep ∈ [(R[29],R[29].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (v σ "Kseaf") = cls s.key := Option.some.inj hit
  refine ⟨by decide,R[29].premises[1],List.getElem_mem ..,rfl,rfl,?_⟩
  rw [← same]
  exact packet (id := v σ "idUE") (sub := v σ "supi") rfl

include valid in
theorem confirmed (s : Schedule) : LinearStages.Single ex "St_9_SEAF" (At 12 (cls s.key)) := by
  apply LinearStages.transfer valid (acceptedState valid s)
  intro ep he i σ fire hit
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide,R[31].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩

end «5G_EAP_TLS».SessionKeyBudget
