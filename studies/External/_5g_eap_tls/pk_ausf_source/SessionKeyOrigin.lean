import External._5g_eap_tls.pk_ausf_source.SessionKeyBudget

namespace «5G_EAP_TLS».SessionKeyOrigin
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev col {a b : List Q} (h : a = b) (n : Nat) := congrArg (fun xs : List Q => xs[n]?) h
abbrev row (n : String) (xs : List Q) : GFact FV PV E := ⟨n,false,xs⟩
abbrev label (k : M) := pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") k))

theorem labelCong {a b : M} (h : cls a = cls b) : cls (label a) = cls (label b) :=
  pairClassCong rfl (pairClassCong rfl (pairClassCong rfl h))

theorem labelInj {a b : M} (h : cls (label a) = cls (label b)) : cls a = cls b :=
  (parts (parts (parts h).2).2).2

theorem kdfCong {k l a b : M} (h : cls k = cls l) (g : cls a = cls b) : cls (kdf k a) = cls (kdf l b) :=
  TamarinDyLean.cls_app_congr "KDF" [] [pair k a] [pair l b] (by
    change [cls (pair k a)] = [cls (pair l b)]
    exact congrArg (fun z : Q => [z]) (pairClassCong h g))

def Evidence (ex : Exe) (i : Nat) (sn au k : Q) : Prop :=
  ∃ s : Schedule, cls s.key = k ∧ ∃ j τ, j < i ∧ Execution.Fired T ex j R[28] τ ∧
    cls (v τ "idSN") = sn ∧ cls (v τ "idAUSF") = au ∧ cls (kdf (v τ "Ksession") (v τ "idSN")) = k

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem schedule {j τ} (send : Execution.Fired T ex j R[28] τ) :
    ∃ s : Schedule, cls s.key = cls (kdf (v τ "Ksession") (v τ "idSN")) := by
  obtain ⟨ep,he,ρ,l,_,derived,same⟩ := send.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) same
  have data : cls (prf (v ρ "Rue1") (v ρ "Rprekey") (v ρ "Rausf")) = cls (v τ "Ksession") := Option.some.inj (col args 13)
  have net : cls (pair (lit "5G") (pair (lit "PLMNID") (v ρ "idSN"))) =
      cls (pair (lit "5G") (pair (lit "PLMNID") (v τ "idSN"))) := Option.some.inj (col args 7)
  refine ⟨⟨v ρ "Rue1",v ρ "Rprekey",v ρ "Rausf",v ρ "idSN",?_,?_⟩,kdfCong data (parts (parts net).2).2⟩
  · exact T.built_term (by intro h; contradiction) derived.sorted (.var ⟨"Rausf",.msg⟩) (by decide)
  · exact T.built_term (by intro h; contradiction) derived.sorted
      (.app "pair" [.app "PRF" [.var ⟨"Rue1",.msg⟩,.var ⟨"Rprekey",.msg⟩,.var ⟨"Rausf",.msg⟩],.var ⟨"idSN",.msg⟩]) (by decide)

include valid in
theorem accepted {i σ} (accept : Execution.Fired T ex i R[29] σ) :
    Evidence ex i (cls (v σ "idSN")) (cls (v σ "idAUSF")) (cls (v σ "Kseaf")) := by
  obtain ⟨ep,he,τ,j,lt,send,args⟩ := sessionTransmission valid accept R[29].premises[1] (List.getElem_mem ..) rfl
    [srcTag] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      exact (packet (id := v σ "idUE") (sub := v σ "supi") (key := v σ "Kseaf") rfl).1)
  change ep ∈ [(R[28],R[28].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have payload : cls (success (v τ "idUE") (v τ "supi") (kdf (v τ "Ksession") (v τ "idSN"))) =
    cls (success (v σ "idUE") (v σ "supi") (v σ "Kseaf")) := Option.some.inj (col args 3)
  have key := (parts (parts (parts (parts payload).2).2).2).2
  obtain ⟨s,hs⟩ := schedule valid send
  exact ⟨s,hs.trans key,j,τ,lt,send,Option.some.inj (col args 2),Option.some.inj (col args 1),key⟩

include valid in
theorem confirmed {i σ} (finish : Execution.Fired T ex i R[34] σ) :
    Evidence ex i (cls (v σ "idSN")) (cls (v σ "idAUSF")) (cls (v σ "Kseaf")) := by
  obtain ⟨ep,he,τ,j,lt1,confirm,eq1⟩ := finish.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,k,lt2,accept,eq2⟩ := confirm.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[29],R[29].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a := congrArg (fun f : GFact FV PV E => f.args) eq1
  have b := congrArg (fun f : GFact FV PV E => f.args) eq2
  have sn : cls (v ρ "idSN") = cls (v σ "idSN") := (Option.some.inj (col b 1)).trans (Option.some.inj (col a 1))
  have au : cls (v ρ "idAUSF") = cls (v σ "idAUSF") := (Option.some.inj (col b 4)).trans (Option.some.inj (col a 4))
  have key : cls (v ρ "Kseaf") = cls (v σ "Kseaf") := (Option.some.inj (col b 12)).trans (Option.some.inj (col a 12))
  obtain ⟨s,hs,u,π,lt,send,h1,h2,h3⟩ := accepted valid accept
  exact ⟨s,hs.trans key,u,π,by omega,send,h1.trans sn,h2.trans au,h3.trans key⟩

end «5G_EAP_TLS».SessionKeyOrigin
