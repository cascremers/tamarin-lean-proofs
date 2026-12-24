import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SessionPaths
import TamarinDyLean.ProtocolProofs.DiscoveryInvariant

namespace CP_5G_Prose_authentication_protocol.ServiceCodes
open Tamarin.Semantics CP_5G_Prose_authentication_protocol.Path
open Exposure

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Each state records the position of its enrolled discovery material.
Channel layouts follow the tag on the actual payload. -/
private def policy : DiscoveryMask.Policy where
  columns name := Id.run do
    let (arity, protectedFields) : Nat × List Nat := match name with
    | "In" | "K" | "Out" => (1, [])
    | "AMF" | "HN" | "Pk" => (2, [])
    | "RcvS" | "Relay" | "Sec" | "SndS" => (3, [])
    | "Ltk_Prose" => (3, [0, 1, 2])
    | "Ltk_Sym" | "Sqn_HN" | "Sqn_UE" => (5, [])
    | "St_1_AMF" => (8, [5])
    | "St_2_AMF" | "St_3_AMF" => (9, [5])
    | "St_4_AMF" => (12, [5])
    | "St_1_relay" => (12, [7])
    | "St_2_relay" | "St_3_relay" => (13, [7])
    | "St_1_HN" => (13, [11])
    | "St_1_UE" => (15, [7, 9, 10])
    | "St_2_HN" => (16, [11])
    | "St_2_UE" => (18, [7, 9, 10])
    | "St_4_relay" => (20, [7])
    | "St_3_UE" => (23, [7, 9, 10])
    | _ => (0, [])
    return (List.range arity).map fun i => (i, if protectedFields.contains i then .full else .zero)
  wire name := ["SndS","Sec","RcvS"].contains name
  packet tag := match tag with
    | "relaykeyrequest" => (.pair .zero (.pair .zero (.pair .zero (.pair .full .zero))))
    | "ProseAuthenticateRequest" => (.pair .zero (.pair .zero (.pair .full .zero)))
    | _ => .zero

private theorem tagLaws : DiscoveryMask.TagLaws E where
  literals := signature.literals _ _
  disjoint := fun s tag m => TamarinDyLean.public_ne_free_app sessionSig (by decide)
    s.toUTF8 (by decide : TamarinDyLean.freeSym sourceTheory.sig "pair" = true) [lit tag,m] (by decide : sourceTheory.sig.hasSym "pair" 2 = true)
  tags := fun eq => signature.literals _ _ (parts eq).1

def KeyRevealed (tr : Trace FV PV E) (tag : String) : Prop :=
  ∃ x : M, x.Built sourceTheory.sig ∧ ∃ y : M, y.Built sourceTheory.sig ∧ ∃ u,
    tr.actionOccursAt ⟨"Rev",false,[cls x,cls (pair (lit tag) y)]⟩ u

def Compromised (tr : Trace FV PV E) : Prop :=
  KeyRevealed tr "RSC" ∨ KeyRevealed tr "DUIK" ∨ KeyRevealed tr "DUCK" ∨ Revealed tr

private def releaseRule (r : Rule) : Bool :=
  ["secureChannel_compromised_in","secureChannel_compromised_out","reveal_Ltk_RSC",
    "reveal_Ltk_DUIK","reveal_Ltk_DUCK"].contains r.name

private theorem compromise {ex : Execution FV PV E}
    (valid : ex.Valid sourceTheory.sig sourceTheory.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired sourceTheory ex i r σ)
    (hr : r ∈ sourceTheory.protocolAndDeductionRules ++ [freshRule]) (release : releaseRule r = true) :
    Compromised ex.trace := by
  have mem := List.mem_filter.mpr ⟨hr,release⟩
  change r ∈ [sourceTheory.rules[2],sourceTheory.rules[3],sourceTheory.rules[13],
    sourceTheory.rules[14],sourceTheory.rules[15]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (⟨(σ ⟨"A",.msg⟩), fire.sorted ⟨"A",.msg⟩, _, (fire.firingAt valid).action sourceTheory.rules[2].actions[0] (List.getElem_mem ..)⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨(σ ⟨"B",.msg⟩), fire.sorted ⟨"B",.msg⟩, _, (fire.firingAt valid).action sourceTheory.rules[3].actions[0] (List.getElem_mem ..)⟩)))
  · exact Or.inl (⟨(σ ⟨"supi",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"supi",.fresh⟩) (by decide), (σ ⟨"RSC",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"RSC",.fresh⟩) (by decide), _, (fire.firingAt valid).action sourceTheory.rules[13].actions[0] (List.getElem_mem ..)⟩)
  · exact Or.inr (Or.inl (⟨(σ ⟨"supi",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"supi",.fresh⟩) (by decide), (σ ⟨"DUIK",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"DUIK",.fresh⟩) (by decide), _, (fire.firingAt valid).action sourceTheory.rules[14].actions[0] (List.getElem_mem ..)⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨(σ ⟨"supi",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"supi",.fresh⟩) (by decide), (σ ⟨"DUCK",.fresh⟩), sourceTheory.built_term (by intro h; contradiction) fire.sorted (.var ⟨"DUCK",.fresh⟩) (by decide), _, (fire.firingAt valid).action sourceTheory.rules[15].actions[0] (List.getElem_mem ..)⟩)))

private theorem checked : (sourceTheory.protocolAndDeductionRules ++ [freshRule]).all
    (fun r => releaseRule r || policy.check "Ltk_Prose" r) = true := by decide +kernel

theorem neverKnown {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    (clean : ¬ Compromised tr) {who secret : Q} {t u : Rat}
    (event : tr.actionOccursAt ⟨"Secret",false,[who,cls (lit "RSC"),secret]⟩ t)
    (known : tr.actionOccursAt ⟨"K",false,[secret]⟩ u) : False := by
  obtain ⟨ex,valid,rfl⟩ := valid
  have ok := DiscoveryMask.respects ex "Ltk_Prose" (fun e he =>
    List.all_eq_true.mp (by decide +kernel : E.all (fun eq => decide (eq ∈ Exposure.equations)) = true) e he |> of_decide_eq_true)
  have safe {f t} (seen : ex.trace.actionOccursAt f t) :
      DiscoveryMask.Safe policy ((DiscoveryMask.model ex "Ltk_Prose").onClass ok) f := by
    apply Execution.valid_action_invariant valid _ _ seen
    intro i r σ fire hr pre p hp
    have test := List.all_eq_true.mp checked r hr
    rcases Bool.or_eq_true_iff.mp test with leaked | passes
    · exact (clean (compromise valid fire hr leaked)).elim
    · exact policy.preserves _ valid fire (by decide +kernel) ok tagLaws pre passes p hp
  have marked := (safe event).service rfl rfl secret rfl
  have clear := (safe known).fields (secret,.zero) (List.mem_singleton_self _)
  exact Bool.noConfusion (congrFun (marked.symm.trans clear) [])

end CP_5G_Prose_authentication_protocol.ServiceCodes
