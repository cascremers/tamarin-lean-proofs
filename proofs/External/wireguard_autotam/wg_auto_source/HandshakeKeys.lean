import External.wireguard_autotam.wg_auto_source.StaticSecret
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace Wireguard.HandshakeKeys
open Tamarin.Semantics GroundExecution StaticDH DHObservation

theorem transfer {ex : Exe} {a b : M} (h : cls a = cls b) (secret : Marked ex a) : Marked ex b := by
  change marked (view ex (cls a)) = true at secret
  change marked (view ex (cls b)) = true
  rw [← h]
  exact secret

private theorem peerCheck {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[8] σ) : cls (v σ "pk_i") = cls (R[8].actions[6].args[1].inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted R[8].actions[6].args[0] (by decide))
    _ (T.built_term (by intro h; contradiction) fire.sorted R[8].actions[6].args[1] (by decide))
    _ ((fire.firingAt valid).action R[8].actions[6] (List.getElem_mem ..)))

theorem initiatorChain {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[3] σ)
    (localSafe : ¬ Leaked ex (cls (v σ "pk_i"))) (peerSafe : ¬ Leaked ex (cls (v σ "pk_r"))) :
    Marked ex (v σ "i_chaining_key") := by
  obtain ⟨ep,he,τ,j,_,start,eq⟩ := fire.origin valid R[3].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (dh g (fvar τ "sk_i")) = cls (v σ "pk_i") := Option.some.inj (col eq 2)
  have peer : cls (v τ "pk_r") = cls (v σ "pk_r") := Option.some.inj (col eq 3)
  have dhSecret := sharedSecret valid start R[2].premises[1] R[2].premises[2]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl (sk := fvar τ "sk_i") (pk := v τ "pk_r") rfl rfl
    (fun h => localSafe (own ▸ h)) (fun h => peerSafe (peer ▸ h))
  have initial : Marked ex (R[2].conclusions[1].args[13].inst τ) := macLeft (macRight dhSecret)
  exact transfer (Option.some.inj (col eq 13)) initial

theorem initiator {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[3] σ)
    (localSafe : ¬ Leaked ex (cls (v σ "pk_i"))) (peerSafe : ¬ Leaked ex (cls (v σ "pk_r"))) :
    Marked ex (R[3].actions[7].args[6].inst σ) ∧ Marked ex (R[3].actions[7].args[7].inst σ) := by
  have inherited := initiatorChain valid fire localSafe peerSafe
  constructor <;> iterate 10 apply macLeft
  all_goals exact inherited

theorem responder {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[9] σ)
    (localSafe : ¬ Leaked ex (cls (v σ "pk_r"))) (peerSafe : ¬ Leaked ex (cls (v σ "pk_i"))) :
    Marked ex (R[9].actions[0].args[5].inst σ) ∧ Marked ex (R[9].actions[0].args[6].inst σ) := by
  obtain ⟨ep,he,τ,j,_,start,eq⟩ := fire.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (dh g (fvar τ "sk_r")) = cls (v σ "pk_r") := Option.some.inj (col eq 2)
  have check := peerCheck adm valid start
  have peer : cls (v τ "pk_i") = cls (v σ "pk_i") := check.trans (Option.some.inj (col eq 3))
  have dhSecret := sharedSecret valid start R[8].premises[1] R[8].premises[3]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl (sk := fvar τ "sk_r") (pk := v τ "pk_i") rfl rfl
    (fun h => localSafe (own ▸ h)) (fun h => peerSafe (peer ▸ h))
  have decoded : Marked ex (dh (R[8].actions[6].args[1].inst τ) (fvar τ "sk_r")) :=
    transfer (Msg.cls_eq_iff.mpr (EqE.cong "exp" [] [fvar τ "sk_r"] (Msg.cls_eq_iff.mp check))) dhSecret
  have initial : Marked ex (R[8].conclusions[0].args[14].inst τ) := macLeft (macRight decoded)
  have inherited : Marked ex (v σ "r_chaining_key") := transfer (Option.some.inj (col eq 14)) initial
  constructor <;> iterate 10 apply macLeft
  all_goals exact inherited

end Wireguard.HandshakeKeys
