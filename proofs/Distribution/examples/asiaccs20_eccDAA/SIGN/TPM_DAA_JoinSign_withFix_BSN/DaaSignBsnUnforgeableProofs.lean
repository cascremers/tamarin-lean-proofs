import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.Theory
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningDeductions
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningVerification

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem source (ctx : Context) {i σ} (f : Fire ctx.ex i R[40] σ)
    (key : X σ "f" = secret ctx) :
    Sent ctx (view ((R[40].actions[5].inst E σ).args.getD 1 (Q (lit "missing")))) := by
  have tracked := received ctx f
  have auth : Auth ctx (X σ "r_cv1") (X σ "h2") (X σ "f") := tracked.2.2.2.2.2.2.2.2.1
  have observed : SafeHash ctx (challenge σ) := tracked.2.2.2.2.2.2.2.1
  have sent := verified (acceptedHash ctx f) auth key observed
  unfold packet at sent
  rw [checkBase ctx f] at sent
  exact sent

end TPM_DAA_JoinSign_withFix_BSN.Unforgeable

namespace TPM_DAA_JoinSign_withFix_BSN
open Tamarin.Semantics JoinBase Unforgeable

theorem oracle_SP3_Unforgeability_proof : oracle_SP3_Unforgeability := by
  intro tr adm θ ht ps _ asst _ pk _ bs _ key _ sig _ t u conditions
  obtain ⟨derived,accepted,_,_,noPke,_⟩ := conditions
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,_,first⟩ := Execution.fired_of_action (T := deep) valid
    (f := ⟨"DeriveDAAKey",false,[Q ps,Q asst,Q pk,Q key]⟩) (time := t) derived
  change ep ∈ [(R[11],R[11].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : [Q (Pub σ "PS"),Q (Pub σ "AS"),Q (ek (Fr σ "TPM_EK_Seed")),Q (Fr σ "f")] =
      [Q ps,Q asst,Q pk,Q key] := congrArg Fact.args first
  simp only [List.cons.injEq] at eq
  have hs : Q (P σ "PS") = Q ps := (classNorm _).trans eq.1
  have ha : Q (P σ "AS") = Q asst := (classNorm _).trans eq.2.1
  have hk : Q (ek (F σ "TPM_EK_Seed")) = Q pk :=
    (classNorm (ek (Fr σ "TPM_EK_Seed"))).trans eq.2.2.1
  have safe : ∀ v, ¬ Act ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F σ "TPM_EK_Seed")] v := by
    intro v h
    simp only [Act,List.map_cons,List.map_nil,hk] at h
    exact noPke ⟨lit "TPM_DAAReveal_pke",Msg.Built.pub _,v,h⟩
  let ctx : Context := ⟨ex,valid,adm,θ,ht,i,σ,f,safe⟩
  obtain ⟨ep,he,τ,j,g,_,last⟩ := Execution.fired_of_action (T := deep) valid
    (f := ⟨"VerifiedSignatureDeAnonymised",false,[Q bs,Q sig,Q key]⟩) (time := u) accepted
  change ep ∈ [(R[40],R[40].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  let field := fun n (a : GFact FV PV E) => a.args.getD n (Q (lit "missing"))
  have same : Q (V τ "f") = Q key := congrArg (field 2) last
  have protectedKey : X τ "f" = secret ctx := congrArg view (same.trans eq.2.2.2.1.symm)
  obtain ⟨v,sent⟩ := source ctx g protectedKey
  have packetEq : (R[40].actions[5].inst E τ).args.getD 1 (Q (lit "missing")) = Q sig :=
    congrArg (field 1) last
  simp only [Act,List.map_cons,List.map_nil,reify,packetEq] at sent
  change ex.trace.actionOccursAt ⟨"Host_Sends_Sigma",false,
    [Q (P σ "PS"),Q (P σ "AS"),Q (ek (F σ "TPM_EK_Seed")),Q sig]⟩ v at sent
  rw [hs,ha,hk] at sent
  exact ⟨v,sent⟩

end TPM_DAA_JoinSign_withFix_BSN
