import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion

namespace CP_5G_Prose_authentication_protocol.LinearSessions
open Tamarin.Semantics CorpusLarge.Prose
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem nonce {i j σ τ} (one : Execution.Fired T ex i R[36] σ) (two : Execution.Fired T ex j R[36] τ)
    (eq : m.cls (fr σ "Nonce1") = m.cls (fr τ "Nonce1")) : i = j := by
  let key := m.cls (fr σ "Nonce1")
  have start := LinearStages.fresh valid (by decide +kernel) key
  have stage1 : LinearStages.Single ex "St_1_UE" (fun xs => xs[8]? = some key) := by
    apply LinearStages.transfer valid start
    intro ep he k ρ _ found
    change ep ∈ [(R[18],R[18].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[18].premises[8],List.getElem_mem ..,rfl,rfl,?_⟩
    exact congrArg (fun x => [x]) (Option.some.inj found)
  have stage2 : LinearStages.Single ex "St_2_UE" (fun xs => xs[8]? = some key) := by
    apply LinearStages.transfer valid stage1
    intro ep he k ρ _ found
    change ep ∈ [(R[24],R[24].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[24].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  have stage3 : LinearStages.Single ex "St_3_UE" (fun xs => xs[8]? = some key) := by
    apply LinearStages.transfer valid stage2
    intro ep he k ρ _ found
    change ep ∈ [(R[34],R[34].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[34].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  exact LinearStages.unique stage3 one two (p := R[36].premises[0]) (q := R[36].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl rfl (congrArg some eq.symm)

include valid in
theorem upper {i j σ τ} (one : Execution.Fired T ex i R[36] σ) (two : Execution.Fired T ex j R[36] τ)
    (eq : m.cls (fr σ "MSB_KsessID") = m.cls (fr τ "MSB_KsessID")) : i = j := by
  let key := m.cls (fr σ "MSB_KsessID")
  have start := LinearStages.fresh valid (by decide +kernel) key
  have stage1 : LinearStages.Single ex "St_1_UE" (fun xs => xs[14]? = some key) := by
    apply LinearStages.transfer valid start
    intro ep he k ρ _ found
    change ep ∈ [(R[18],R[18].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[18].premises[7],List.getElem_mem ..,rfl,rfl,?_⟩
    exact congrArg (fun x => [x]) (Option.some.inj found)
  have stage2 : LinearStages.Single ex "St_2_UE" (fun xs => xs[14]? = some key) := by
    apply LinearStages.transfer valid stage1
    intro ep he k ρ _ found
    change ep ∈ [(R[24],R[24].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[24].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  have stage3 : LinearStages.Single ex "St_3_UE" (fun xs => xs[14]? = some key) := by
    apply LinearStages.transfer valid stage2
    intro ep he k ρ _ found
    change ep ∈ [(R[34],R[34].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[34].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  exact LinearStages.unique stage3 one two (p := R[36].premises[0]) (q := R[36].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl rfl (congrArg some eq.symm)

include valid in
theorem transaction {i j σ τ} (one : Execution.Fired T ex i R[35] σ) (two : Execution.Fired T ex j R[35] τ)
    (eq : m.cls (fr σ "transactionid") = m.cls (fr τ "transactionid")) : i = j := by
  let key := m.cls (fr σ "transactionid")
  have start := LinearStages.fresh valid (by decide +kernel) key
  have stage1 : LinearStages.Single ex "St_1_relay" (fun xs => xs[0]? = some key) := by
    apply LinearStages.transfer valid start
    intro ep he k ρ _ found
    change ep ∈ [(R[19],R[19].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[19].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact congrArg (fun x => [x]) (Option.some.inj found)
  have stage2 : LinearStages.Single ex "St_2_relay" (fun xs => xs[0]? = some key) := by
    apply LinearStages.transfer valid stage1
    intro ep he k ρ _ found
    change ep ∈ [(R[23],R[23].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[23].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  have stage3 : LinearStages.Single ex "St_3_relay" (fun xs => xs[0]? = some key) := by
    apply LinearStages.transfer valid stage2
    intro ep he k ρ _ found
    change ep ∈ [(R[26],R[26].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[26].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  have stage4 : LinearStages.Single ex "St_4_relay" (fun xs => xs[0]? = some key) := by
    apply LinearStages.transfer valid stage3
    intro ep he k ρ _ found
    change ep ∈ [(R[32],R[32].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[32].premises[1],List.getElem_mem ..,rfl,rfl,?_⟩
    exact found
  exact LinearStages.unique stage4 one two (p := R[35].premises[0]) (q := R[35].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl rfl (congrArg some eq.symm)

end CP_5G_Prose_authentication_protocol.LinearSessions
