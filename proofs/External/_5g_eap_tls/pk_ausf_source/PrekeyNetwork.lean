import External._5g_eap_tls.pk_ausf_source.PrekeyContext
import TamarinDyLean.ProtocolProofs.PremiseBefore

namespace «5G_EAP_TLS».Prekey
open Tamarin.Semantics SealedMessages «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- These secure-channel payloads can supply public output or a certificate
field. The success packet, which transports the session key, stays private. -/
private def Packet (v : View) : Prop :=
  match v with
  | .pair (.literal s) _ => if s ∈ ["authReq_cert".toUTF8, "authReq_confirm".toUTF8, "certReq".toUTF8, "certResp".toUTF8] then v.Public else True
  | _ => True

private noncomputable def safe {ex : Exe} (C : Context ex) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "AUSF",[_, _, x2, _, _, _] => (C.view x2).Public
  | "In_S",[_, _, _, x3] => Packet (C.view x3)
  | "Init_AUSF",[_, _, x2, _, _] => (C.view x2).Public
  | "Init_SEAF",[_, x1] => (C.view x1).Public
  | "K",[x0] => (C.view x0).Public
  | "Ltk_UE",[_, x1, x2, _, _] => (C.view x1).Public ∧ (C.view x2).Public
  | "Out",[x0] => (C.view x0).Public
  | "Out_S",[_, _, _, x3] => Packet (C.view x3)
  | "SEAF",[_, x1, _] => (C.view x1).Public
  | "Sec",[_, _, _, x3] => Packet (C.view x3)
  | "St_1_AUSF",[_, _, _, _, x4, _, _, _] => (C.view x4).Public
  | "St_1_SEAF",[_, _, x2, _, _, _] => (C.view x2).Public
  | "St_1_UE",[_, _, _, _, x4, _, _, _, _] => (C.view x4).Public
  | "St_2_AUSF",[_, _, _, _, x4, _, _, _, _] => (C.view x4).Public
  | "St_2_SEAF",[_, _, x2, _, _, _] => (C.view x2).Public
  | "St_2_UE",[_, _, _, _, x4, _, _, _, _, _] => (C.view x4).Public
  | "St_3_SEAF",[_, _, x2, _, _, _, _] => (C.view x2).Public
  | "St_4_SEAF",[_, _, x2, _, _, _, _, _] => (C.view x2).Public
  | "St_5_SEAF",[_, _, x2, _, _, _, _, _, _] => (C.view x2).Public
  | "St_6_SEAF",[_, _, x2, _, _, _, _, _, _, _] => (C.view x2).Public
  | "St_7_SEAF",[_, _, x2, _, _, _, _, _, _, _] => (C.view x2).Public
  | "UE",[_, x1, _, _, x4, x5, _] => (C.view x1).Public ∧ (C.view x4).Public ∧ (C.view x5).Public
  | _,_ => True

variable {ex : Exe} (C : Context ex)

private theorem openPublic (adm : T.IsAdmissibleTrace ex.trace) {bound} (hidden : C.HiddenUntil bound)
    {i r σ} (fire : Execution.Fired T ex i r σ) (within : i ≤ bound)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K") {k body : M}
    (arg : (p.inst E σ).args[0]? = some (cls k)) (clear : (C.term body).Public) :
    (C.term (.app "adec" [body,k])).Public := by
  change (openCipher (C.recipient (lock ((algebra C.recipient C.classify).eval k).1)) (C.term body)).Public
  rw [message,C.keyUnavailable adm hidden fire within p mem name arg]
  exact clear

private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]

private theorem step0 {i σ} (fire : Execution.Fired T ex i rules[0] σ)
    (pre : ∀ p ∈ rules[0].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[0].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[0].premises[0] (List.getElem_mem ..)
  change Packet (C.term (σ ⟨"m",.msg⟩)) at input0
  have h0packet3 : Packet (C.term (σ ⟨"m",.msg⟩)) := input0
  change p ∈ [rules[0].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact h0packet3

private theorem step1 {i σ} (fire : Execution.Fired T ex i rules[1] σ)
    (pre : ∀ p ∈ rules[1].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[1].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[1].premises[0] (List.getElem_mem ..)
  change Packet (C.term (σ ⟨"m",.msg⟩)) at input0
  have h0packet3 : Packet (C.term (σ ⟨"m",.msg⟩)) := input0
  change p ∈ [rules[1].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact h0packet3

private theorem step2 {i σ} (fire : Execution.Fired T ex i rules[2] σ)
    (pre : ∀ p ∈ rules[2].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[2].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[2].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"supi",.msg⟩)).Public ∧ (C.term (σ ⟨"ltk",.msg⟩)).Public at input0
  have h0public1 : (C.term (σ ⟨"supi",.msg⟩)).Public := input0.1
  have h0public2 : (C.term (σ ⟨"ltk",.msg⟩)).Public := input0.2
  change p ∈ [rules[2].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact ⟨h0public1, h0public2⟩

private theorem step3 {i σ} (fire : Execution.Fired T ex i rules[3] σ)
    (pre : ∀ p ∈ rules[3].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[3].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[3].conclusions[0], rules[3].conclusions[1], rules[3].conclusions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact ⟨(C.publicVar fire ⟨"idCA",.pub⟩ rfl), True.intro⟩

private theorem step4 {i σ} (fire : Execution.Fired T ex i rules[4] σ)
    (pre : ∀ p ∈ rules[4].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[4].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[4].conclusions[0], rules[4].conclusions[1], rules[4].conclusions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨(C.freshPublic fire ⟨"supi",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[4].premises) (n := 0) (by decide))) (by decide +kernel)), (C.freshPublic fire ⟨"sk_UE",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[4].premises) (n := 1) (by decide))) (by decide +kernel))⟩
  · exact ⟨(C.publicVar fire ⟨"idUE",.pub⟩ rfl), True.intro⟩
  · exact ⟨True.intro, ⟨(C.publicVar fire ⟨"idUE",.pub⟩ rfl), True.intro⟩⟩

private theorem step5 {i σ} (fire : Execution.Fired T ex i rules[5] σ)
    (pre : ∀ p ∈ rules[5].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[5].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[5].conclusions[0], rules[5].conclusions[1], rules[5].conclusions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact True.intro
  · exact ⟨(C.publicVar fire ⟨"idAUSF",.pub⟩ rfl), True.intro⟩
  · exact ⟨True.intro, ⟨(C.publicVar fire ⟨"idAUSF",.pub⟩ rfl), True.intro⟩⟩

private theorem step6 {i σ} (fire : Execution.Fired T ex i rules[6] σ)
    (pre : ∀ p ∈ rules[6].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[6].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[6].premises[0] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certReq"), (.app "pair" [(σ ⟨"A",.pub⟩), (σ ⟨"pk_A",.msg⟩)])])) at input0
  have h0packet3 : (C.term (.app "pair" [(lit "certReq"), (.app "pair" [(σ ⟨"A",.pub⟩), (σ ⟨"pk_A",.msg⟩)])])).Public := input0
  change p ∈ [rules[6].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact ⟨True.intro, ⟨(C.publicVar fire ⟨"A",.pub⟩ rfl), ⟨h0packet3.2.2, ⟨(C.publicVar fire ⟨"idCA",.pub⟩ rfl), True.intro⟩⟩⟩⟩

private theorem step7 {i σ} (fire : Execution.Fired T ex i rules[7] σ)
    (pre : ∀ p ∈ rules[7].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[7].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[7].conclusions[0], rules[7].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨True.intro, ⟨True.intro, (C.publicVar fire ⟨"idSN",.pub⟩ rfl)⟩⟩
  · exact ⟨True.intro, ⟨True.intro, (C.publicVar fire ⟨"idSN",.pub⟩ rfl)⟩⟩

private theorem step8 {i σ} (fire : Execution.Fired T ex i rules[8] σ)
    (pre : ∀ p ∈ rules[8].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[8].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[8].conclusions[0], rules[8].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨(C.publicVar fire ⟨"idUDM",.pub⟩ rfl), True.intro⟩

private theorem step9 {i σ} (fire : Execution.Fired T ex i rules[9] σ)
    (pre : ∀ p ∈ rules[9].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[9].conclusions) : safe C (p.inst E σ) := by
  have input2 := pre rules[9].premises[2] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idAUSF",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])])) at input2
  have h2packet3 : (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idAUSF",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])])).Public := input2
  change p ∈ [rules[9].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact h2packet3.2

private theorem step10 {i σ} (fire : Execution.Fired T ex i rules[10] σ)
    (pre : ∀ p ∈ rules[10].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[10].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[10].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at input0
  have input1 := pre rules[10].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input1
  have h0public2 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := input0
  have h1public1 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input1
  change p ∈ [rules[10].conclusions[0], rules[10].conclusions[1], rules[10].conclusions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h0public2
  · exact h1public1
  · exact True.intro

private theorem step11 {i σ} (fire : Execution.Fired T ex i rules[11] σ)
    (pre : ∀ p ∈ rules[11].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[11].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[11].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"supi",.fresh⟩)).Public ∧ (C.term (σ ⟨"sk_UE",.fresh⟩)).Public at input0
  have input2 := pre rules[11].premises[2] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idUE",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_UE",.msg⟩)])])])])) at input2
  have h0public1 : (C.term (σ ⟨"supi",.fresh⟩)).Public := input0.1
  have h2packet3 : (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idUE",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_UE",.msg⟩)])])])])).Public := input2
  change p ∈ [rules[11].conclusions[0], rules[11].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨h0public1, h2packet3.2, (C.publicVar fire ⟨"idUDM",.pub⟩ rfl)⟩

private theorem step12 {i σ} (fire : Execution.Fired T ex i rules[12] σ)
    (pre : ∀ p ∈ rules[12].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[12].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[12].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"supi",.msg⟩)).Public ∧ (C.term (σ ⟨"cert_UE",.msg⟩)).Public ∧ (C.term (σ ⟨"idUDM",.msg⟩)).Public at input0
  have h0public1 : (C.term (σ ⟨"supi",.msg⟩)).Public := input0.1
  have h0public4 : (C.term (σ ⟨"cert_UE",.msg⟩)).Public := input0.2.1
  have h0public5 : (C.term (σ ⟨"idUDM",.msg⟩)).Public := input0.2.2
  change p ∈ [rules[12].conclusions[0], rules[12].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public4
  · exact ⟨(sealPublic _ ⟨h0public1, (C.freshPublic fire ⟨"Rue",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[12].premises) (n := 1) (by decide))) (by decide +kernel))⟩), h0public5⟩

private theorem step13 {i σ} (fire : Execution.Fired T ex i rules[13] σ)
    (pre : ∀ p ∈ rules[13].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[13].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[13].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have h0public1 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  change p ∈ [rules[13].conclusions[0], rules[13].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public1
  · exact True.intro

private theorem step14 {i σ} (fire : Execution.Fired T ex i rules[14] σ)
    (pre : ∀ p ∈ rules[14].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[14].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[14].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at input0
  have h0public2 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := input0
  change p ∈ [rules[14].conclusions[0], rules[14].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact True.intro

private theorem step15 {i σ} (fire : Execution.Fired T ex i rules[15] σ)
    (pre : ∀ p ∈ rules[15].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[15].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[15].conclusions[0], rules[15].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step16 {i σ} (fire : Execution.Fired T ex i rules[16] σ)
    (pre : ∀ p ∈ rules[16].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[16].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[16].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at input0
  have h0public4 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := input0
  change p ∈ [rules[16].conclusions[0], rules[16].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public4
  · exact True.intro

private theorem step17 {i σ} (fire : Execution.Fired T ex i rules[17] σ)
    (pre : ∀ p ∈ rules[17].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[17].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[17].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  change p ∈ [rules[17].conclusions[0], rules[17].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact True.intro

private theorem step18 {i σ} (fire : Execution.Fired T ex i rules[18] σ)
    (pre : ∀ p ∈ rules[18].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[18].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[18].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_UE",.msg⟩)).Public at input0
  have h0public4 : (C.term (σ ⟨"cert_UE",.msg⟩)).Public := input0
  change p ∈ [rules[18].conclusions[0], rules[18].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public4
  · exact ⟨(C.freshPublic fire ⟨"Rue1",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[18].premises) (n := 1) (by decide))) (by decide +kernel)), True.intro⟩

private theorem step19 {i σ} (fire : Execution.Fired T ex i rules[19] σ)
    (pre : ∀ p ∈ rules[19].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[19].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[19].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  change p ∈ [rules[19].conclusions[0], rules[19].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact True.intro

private theorem step20 {i σ} (fire : Execution.Fired T ex i rules[20] σ)
    (pre : ∀ p ∈ rules[20].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[20].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[20].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])).Public at input0
  have h0public4 : (C.term (.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])).Public := input0
  change p ∈ [rules[20].conclusions[0], rules[20].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, ⟨(C.freshPublic fire ⟨"Rausf",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[20].premises) (n := 1) (by decide))) (by decide +kernel)), ⟨h0public4, True.intro⟩⟩⟩

private theorem step21 {i σ} (fire : Execution.Fired T ex i rules[21] σ)
    (pre : ∀ p ∈ rules[21].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[21].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[21].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have input1 := pre rules[21].premises[1] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "authReq_cert"), (.app "pair" [(σ ⟨"Rausf",.msg⟩), (.app "pair" [(.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(σ ⟨"pk_AUSF",.msg⟩), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])]), (lit "Method_AUSF")])])])) at input1
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  have h1packet3 : (C.term (.app "pair" [(lit "authReq_cert"), (.app "pair" [(σ ⟨"Rausf",.msg⟩), (.app "pair" [(.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(σ ⟨"pk_AUSF",.msg⟩), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])]), (lit "Method_AUSF")])])])).Public := input1
  change p ∈ [rules[21].conclusions[0], rules[21].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact h1packet3.2

private theorem step22 {i σ} (fire : Execution.Fired T ex i rules[22] σ)
    (pre : ∀ p ∈ rules[22].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[22].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[22].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(σ ⟨"idUE",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_UE",.msg⟩)])])])).Public at input0
  have h0public4 : (C.term (.app "pair" [(σ ⟨"idUE",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_UE",.msg⟩)])])])).Public := input0
  change p ∈ [rules[22].conclusions[0], rules[22].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, ⟨(C.encryptedFresh fire), ⟨h0public4, ⟨True.intro, True.intro⟩⟩⟩⟩

private theorem step23 {i σ} (fire : Execution.Fired T ex i rules[23] σ)
    (pre : ∀ p ∈ rules[23].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[23].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[23].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  change p ∈ [rules[23].conclusions[0], rules[23].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact True.intro

private theorem step24 {i σ} (fire : Execution.Fired T ex i rules[24] σ)
    (pre : ∀ p ∈ rules[24].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[24].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[24].conclusions[0], rules[24].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, True.intro⟩

private theorem step25 {i σ} (fire : Execution.Fired T ex i rules[25] σ)
    (pre : ∀ p ∈ rules[25].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[25].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[25].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have input1 := pre rules[25].premises[1] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "authReq_confirm"), (σ ⟨"encry_Handshake_AUSF",.msg⟩)])) at input1
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  have h1packet3 : (C.term (.app "pair" [(lit "authReq_confirm"), (σ ⟨"encry_Handshake_AUSF",.msg⟩)])).Public := input1
  change p ∈ [rules[25].conclusions[0], rules[25].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact h1packet3.2

private theorem step26 {i σ} (fire : Execution.Fired T ex i rules[26] σ)
    (pre : ∀ p ∈ rules[26].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[26].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[26].conclusions[0], rules[26].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step27 {i σ} (fire : Execution.Fired T ex i rules[27] σ)
    (pre : ∀ p ∈ rules[27].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[27].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[27].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at input0
  have h0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := input0
  change p ∈ [rules[27].conclusions[0], rules[27].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h0public2
  · exact True.intro

private theorem step28 {i σ} (fire : Execution.Fired T ex i rules[28] σ)
    (pre : ∀ p ∈ rules[28].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[28].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[28].conclusions[0], rules[28].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step29 {i σ} (fire : Execution.Fired T ex i rules[29] σ)
    (pre : ∀ p ∈ rules[29].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[29].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[29].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(lit "5G"), (.app "pair" [(lit "PLMNID"), (σ ⟨"idSN",.msg⟩)])])).Public at input0
  have h0public2 : (C.term (.app "pair" [(lit "5G"), (.app "pair" [(lit "PLMNID"), (σ ⟨"idSN",.msg⟩)])])).Public := input0
  change p ∈ [rules[29].conclusions[0], rules[29].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, h0public2⟩

private theorem step30 {i σ} (fire : Execution.Fired T ex i rules[30] σ)
    (pre : ∀ p ∈ rules[30].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[30].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[30].conclusions[0], rules[30].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step31 {i σ} (fire : Execution.Fired T ex i rules[31] σ)
    (pre : ∀ p ∈ rules[31].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[31].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[31].conclusions[0], rules[31].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step32 {i σ} (fire : Execution.Fired T ex i rules[32] σ)
    (pre : ∀ p ∈ rules[32].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[32].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[32].conclusions[0], rules[32].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step34 {i σ} (fire : Execution.Fired T ex i rules[34] σ)
    (pre : ∀ p ∈ rules[34].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[34].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[34].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step36 {i σ} (fire : Execution.Fired T ex i rules[36] σ)
    (pre : ∀ p ∈ rules[36].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[36].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[36].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x",.msg⟩)).Public := input0
  change p ∈ [rules[36].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact h0public0

private theorem step38 {i σ} (fire : Execution.Fired T ex i rules[38] σ)
    (pre : ∀ p ∈ rules[38].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[38].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[38].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (C.freshPublic fire ⟨"x",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[38].premises) (n := 0) (by decide))) (by decide +kernel))

private theorem step39 {i σ} (fire : Execution.Fired T ex i rules[39] σ)
    (pre : ∀ p ∈ rules[39].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[39].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[39].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (C.publicVar fire ⟨"x",.pub⟩ rfl)

private theorem step40 {i σ} (fire : Execution.Fired T ex i rules[40] σ)
    (pre : ∀ p ∈ rules[40].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[40].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[40].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have input1 := pre rules[40].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"x2",.msg⟩)).Public at input1
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  have h1public0 : (C.term (σ ⟨"x2",.msg⟩)).Public := input1
  change p ∈ [rules[40].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact ⟨h0public0, h1public0⟩

private theorem step41 {i σ} (fire : Execution.Fired T ex i rules[41] σ)
    (pre : ∀ p ∈ rules[41].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[41].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[41].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  change p ∈ [rules[41].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_left h0public0)

private theorem step42 {i σ} (fire : Execution.Fired T ex i rules[42] σ)
    (pre : ∀ p ∈ rules[42].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[42].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[42].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  change p ∈ [rules[42].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_right h0public0)

private theorem step43 {i σ} (fire : Execution.Fired T ex i rules[43] σ)
    (pre : ∀ p ∈ rules[43].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[43].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[43].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  change p ∈ [rules[43].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (derivedPublic h0public0)

private theorem step44 {i σ} (fire : Execution.Fired T ex i rules[44] σ)
    (pre : ∀ p ∈ rules[44].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[44].conclusions) : safe C (p.inst E σ) := by
  have input1 := pre rules[44].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"x2",.msg⟩)).Public at input1
  have h1public0 : (C.term (σ ⟨"x2",.msg⟩)).Public := input1
  change p ∈ [rules[44].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (sessionPublic h1public0)

private theorem step45 (adm : T.IsAdmissibleTrace ex.trace) {bound} (hidden : C.HiddenUntil bound) {i σ} (fire : Execution.Fired T ex i rules[45] σ) (within : i < bound)
    (pre : ∀ p ∈ rules[45].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[45].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[45].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  change p ∈ [rules[45].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (openPublic C adm hidden fire (Nat.le_of_lt within) rules[45].premises[1] (List.getElem_mem ..) rfl rfl h0public0)

private theorem step46 {i σ} (fire : Execution.Fired T ex i rules[46] σ)
    (pre : ∀ p ∈ rules[46].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[46].conclusions) : safe C (p.inst E σ) := by
  have input0 := pre rules[46].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at input0
  have h0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := input0
  change p ∈ [rules[46].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (sealPublic _ h0public0)

private theorem step47 {i σ} (fire : Execution.Fired T ex i rules[47] σ)
    (pre : ∀ p ∈ rules[47].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[47].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[47].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step48 {i σ} (fire : Execution.Fired T ex i rules[48] σ)
    (pre : ∀ p ∈ rules[48].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[48].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[48].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step49 {i σ} (fire : Execution.Fired T ex i rules[49] σ)
    (pre : ∀ p ∈ rules[49].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[49].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[49].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step50 {i σ} (fire : Execution.Fired T ex i rules[50] σ)
    (pre : ∀ p ∈ rules[50].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[50].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[50].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step51 {i σ} (fire : Execution.Fired T ex i rules[51] σ)
    (pre : ∀ p ∈ rules[51].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[51].conclusions) : safe C (p.inst E σ) := by
  change p ∈ [rules[51].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

/-- Public knowledge at a deduction premise can depend only on earlier
disclosures of the registered prekey recipient. -/
theorem premisePublic (adm : T.IsAdmissibleTrace ex.trace) {bound} (hidden : C.HiddenUntil bound)
    {i r σ} (fire : Execution.Fired T ex i r σ) (within : i ≤ bound)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K") {x : M}
    (args : (p.inst E σ).args = [cls x]) : (C.term x).Public := by
  have inv := fire.premiseBefore C.valid (cutoff := bound) (safe C) (by
    intro k s τ earlier step member pre q hq
    change s ∈ [rules[0], rules[1], rules[2], rules[3], rules[4], rules[5], rules[6], rules[7], rules[8], rules[9], rules[10], rules[11], rules[12], rules[13], rules[14], rules[15], rules[16], rules[17], rules[18], rules[19], rules[20], rules[21], rules[22], rules[23], rules[24], rules[25], rules[26], rules[27], rules[28], rules[29], rules[30], rules[31], rules[32], rules[33], rules[34], rules[35], rules[36], rules[37], rules[38], rules[39], rules[40], rules[41], rules[42], rules[43], rules[44], rules[45], rules[46], rules[47], rules[48], rules[49], rules[50], rules[51], rules[52]] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step0 C step pre q hq
    · exact step1 C step pre q hq
    · exact step2 C step pre q hq
    · exact step3 C step pre q hq
    · exact step4 C step pre q hq
    · exact step5 C step pre q hq
    · exact step6 C step pre q hq
    · exact step7 C step pre q hq
    · exact step8 C step pre q hq
    · exact step9 C step pre q hq
    · exact step10 C step pre q hq
    · exact step11 C step pre q hq
    · exact step12 C step pre q hq
    · exact step13 C step pre q hq
    · exact step14 C step pre q hq
    · exact step15 C step pre q hq
    · exact step16 C step pre q hq
    · exact step17 C step pre q hq
    · exact step18 C step pre q hq
    · exact step19 C step pre q hq
    · exact step20 C step pre q hq
    · exact step21 C step pre q hq
    · exact step22 C step pre q hq
    · exact step23 C step pre q hq
    · exact step24 C step pre q hq
    · exact step25 C step pre q hq
    · exact step26 C step pre q hq
    · exact step27 C step pre q hq
    · exact step28 C step pre q hq
    · exact step29 C step pre q hq
    · exact step30 C step pre q hq
    · exact step31 C step pre q hq
    · exact step32 C step pre q hq
    · exact (List.not_mem_nil hq).elim
    · exact step34 C step pre q hq
    · exact (List.not_mem_nil hq).elim
    · exact step36 C step pre q hq
    · change q ∈ [rules[37].conclusions[0]] at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;> trivial
    · exact step38 C step pre q hq
    · exact step39 C step pre q hq
    · exact step40 C step pre q hq
    · exact step41 C step pre q hq
    · exact step42 C step pre q hq
    · exact step43 C step pre q hq
    · exact step44 C step pre q hq
    · exact step45 C adm hidden step earlier pre q hq
    · exact step46 C step pre q hq
    · exact step47 C step pre q hq
    · exact step48 C step pre q hq
    · exact step49 C step pre q hq
    · exact step50 C step pre q hq
    · exact step51 C step pre q hq
    · change q ∈ [rules[52].conclusions[0]] at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;> trivial ) within p mem
  have eq : p.inst E σ = ⟨"K",p.persistent,[cls x]⟩ := by
    change (⟨p.name,p.persistent,(p.inst E σ).args⟩ : GFact FV PV E) = _
    rw [name,args]
  rw [eq] at inv
  exact inv

end «5G_EAP_TLS».Prekey
