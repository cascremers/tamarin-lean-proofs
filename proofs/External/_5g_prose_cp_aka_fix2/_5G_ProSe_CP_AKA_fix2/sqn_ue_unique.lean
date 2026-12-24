import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.sqn_ue_nodecrease
import TamarinDyLean.ProtocolProofs.UnionGrowth
import TamarinDyLean.ProtocolProofs.Coaction

namespace CP_5G_Prose_authentication_protocol.sqn_ue_unique
open Tamarin.Semantics
private abbrev T := CP_5G_Prose_authentication_protocol.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem proof : CP_5G_Prose_authentication_protocol.sqn_ue_unique := by
  intro tr adm θ sorted supi hs hn hh x hx i j ⟨left,right⟩
  let change (t : Rat) := tr.actionOccursAt ⟨"Sqn_UE_Change",false,[cls supi,cls hn,cls x]⟩ t
  have observed (t : Rat) (h : tr.actionOccursAt ⟨"Sqn_UE_Use",false,[cls supi,cls hn,cls x]⟩ t) : change t :=
    Theory.coaction_prefix adm.1 "Sqn_UE_Use" "Sqn_UE_Change" 3 (by decide +kernel) h
  have increasing := (sqn_ue_nodecrease.proof tr adm θ sorted).1
  have impossible (a b : Rat) (ha : change a) (hb : change b) (lt : a < b) : False := by
    obtain ⟨d,_,eq⟩ := increasing supi hs hn hh x hx x hx a b ⟨hb,ha,lt⟩
    exact UnionGrowth.no_self_extension (E := T.sig.equations)
      (fun e he => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : T.sig.equations.all (fun e => decide (e ∈ Exposure.equations)) = true) e he)) x d eq
  have lr := impossible i j (observed i left) (observed j right)
  have rl := impossible j i (observed j right) (observed i left)
  change i = j
  grind

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.sqn_ue_unique
