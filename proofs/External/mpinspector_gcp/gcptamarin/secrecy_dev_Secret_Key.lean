import External.mpinspector_gcp.gcptamarin.Credentials
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace GCPIOT.secrecy_dev_Secret_Key
open Tamarin.Semantics Credentials

private theorem builtPair (a b : M) (ha : a.Built T.sig) (hb : b.Built T.sig) : (pair a b).Built T.sig := by
  apply Msg.Built.app _ _ (by decide : T.sig.hasSym "pair" 2 = true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact List.mem_singleton.mp hx ▸ hb

theorem proof : GCPIOT.secrecy_dev_Secret_Key := by
  intro tr adm θ _ dev _ msg _ t seen
  by_cases leak : ∃ X : M, X.Built T.sig ∧ ∃ data : M, data.Built T.sig ∧ ∃ u,
      tr.actionOccursAt (row "Reveal" [cls X,cls data]) u ∧ tr.actionOccursAt (row "Honest" [cls X]) t
  · exact Or.inr leak
  left
  rintro ⟨j,known⟩
  have finish (σ : GSubst FV PV) (sort : σ.RespectsSorts T.sig) (key : cls (secret σ) = cls msg)
      (origin : ∃ v, tr.actionOccursAt (src σ) v)
      (honest : tr.actionOccursAt (row "Honest" [cls (pair (lit "dev") (device σ))]) t) : False := by
    obtain ⟨v,start⟩ := origin
    obtain ⟨tag,hTag⟩ := sort (⟨"skDev",.fresh⟩ : Var)
    change secret σ = .fresh tag at hTag
    change tr.actionOccursAt (row "Src_NotKey" [cls (secret σ),cls (device σ),cls (format σ)]) v at start
    rw [hTag] at start key
    change tr.actionOccursAt (row "K" [cls msg]) j at known
    rw [← key] at known
    apply safe adm.1 start _ known
    intro u ρ fire idEq _
    let X := pair (lit "dev") (device ρ)
    let data := pair (lit "sk") (secret ρ)
    have hX : X.Built T.sig := builtPair _ _ (.pub _) (T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"deviceId",.fresh⟩) rfl)
    have hData : data.Built T.sig := builtPair _ _ (.pub _) (T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"skDev",.fresh⟩) rfl)
    have id : cls X = cls (pair (lit "dev") (device σ)) := pairClassCong rfl idEq
    exact leak ⟨X,hX,data,hData,u,fire.action R[0].actions[0] (List.getElem_mem ..),id ▸ honest⟩
  obtain ⟨ep,he,σ,fire,same⟩ := T.taggedEmission adm.1 tags seen [⟨1,[],"sk"⟩]
    (by intro tag h; obtain rfl := List.mem_singleton.mp h; rfl)
  change ep ∈ [(R[6],R[6].actions[2]),(R[8],R[8].actions[2])] at he
  rcases List.mem_cons.mp he with rfl | h
  · exact finish σ fire.sorted (Option.some.inj (congrArg (fun xs => xs[2]?) same))
      (connectRegistration fire) (fire.action R[6].actions[0] (List.getElem_mem ..))
  · obtain rfl := List.mem_singleton.mp h
    exact finish σ fire.sorted (Option.some.inj (congrArg (fun xs => xs[2]?) same))
      (ackRegistration fire) (fire.action R[8].actions[0] (List.getElem_mem ..))

#tamarin_check_axioms proof
end GCPIOT.secrecy_dev_Secret_Key
