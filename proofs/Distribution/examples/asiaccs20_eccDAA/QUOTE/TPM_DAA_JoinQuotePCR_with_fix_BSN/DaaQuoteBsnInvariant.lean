import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnSignatures
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaQuoteProofCommands.reuse .knowledge "abbrev Credentials" "abbrev Prepared"

abbrev Prepared (ctx : Context) (p h k t digest bsn a b c d j pseud l e : M) :=
  Request ctx p h k t digest ∧ digest = commit a b c d bsn pseud l e ∧
  j = point bsn ∧ Credentials ctx a b c d

def state (ctx : Context) (name : String) (xs : List M) : Prop :=
  let v := fun i => xs.getD i (lit "missing")
  match name with
  | "K" | "In" | "Out" => Safe ctx (v 0)
  | "Issuer_Initialised" => Started ctx "Issuer_Init" (v 0)
  | "TPM_Initialised" => Started ctx "TPM_Init" (v 0)
  | "Host_Initialised" => Started ctx "Host_Init" (v 0)
  | "F_Paired" => Linked ctx (v 0) (v 1)
  | "Out_S" => Channel ctx (v 0) (v 1) (v 2)
  | "Sec" | "In_S" => Channel ctx (v 0) (v 1) (v 2) ∧ Linked ctx (v 0) (v 1)
  | "Ltk" => Safe ctx (v 1) ∧ Safe ctx (v 2)
  | "TPM_AES_Key" => Safe ctx (v 1)
  | "TPM_DAA_SK" => Issued ctx (v 0) (v 1) (v 2)
  | "Host_Store_P_TPM" => ∃ x, v 1 = Term.app "H_k_1" [x]
  | "Host_State_06" => Safe ctx (v 4)
  | "Host_Org_Creds" => Credentials ctx (v 3) (v 4) (v 5) (v 6)
  | "Host_Rnd_Creds" => Safe ctx (v 3) ∧ Credentials ctx (v 4) (v 5) (v 6) (v 7)
  | "Host_State_08" => v 8 = point (v 3)
  | "Host_State_09" => Prepared ctx (v 0) (v 1) (v 2) (v 5) (v 3) (v 6)
      (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)
  | _ => True

run_cmd DaaQuoteProofCommands.reuse .knowledge "abbrev HoldsAt" "end TPM"

run_cmd DaaQuoteProofCommands.reuse .invariant "theorem platform" "theorem randomization"

theorem randomization (ctx : Context) {r : Rule}
    (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals first
    | rfl
    | exact ⟨True.intro,other ctx "multp" _,other ctx "multp" _,other ctx "plus" _,other ctx "multp" _⟩
    | (have a := pre _ (.head _); exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩)
    | (constructor <;> intro eq <;> first
      | exact absurd (show lit "TPM2_Commit_rand" = lit "TPM2_Quote" from eq) (by decide +kernel)
      | exact absurd (show lit "TPM2_Commit_rand" = lit "ret_TPM2_Quote" from eq) (by decide +kernel)
      | exact absurd (show lit "ret_TPM2_Commit_rand" = lit "TPM2_Quote" from eq) (by decide +kernel)
      | cases eq)

theorem request (ctx : Context) {r : Rule}
    (hr : r ∈ [R[35], R[36]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨fun _ => ⟨i,σ,f,rfl,rfl,rfl,rfl,rfl⟩,fun eq => by cases eq⟩
  · have jp : X σ "J" = point (.app "BSN" [X σ "basename"]) := pre _ (.tail _ (.tail _ (.head _)))
    refine ⟨⟨i,σ,f,rfl,rfl,rfl,rfl,rfl⟩,?_,jp,
      other ctx "multp" _,other ctx "multp" _,other ctx "plus" _,other ctx "multp" _⟩
    change Term.app "H_k_9" [_,_,_,_,_,X σ "J",_,_,_] = _
    rw [jp]
    rfl
  · have a := pre _ (.head _)
    have b := pre _ (.tail _ (.head _))
    exact ⟨fun eq => absurd (show lit "ret_TPM2_Quote" = lit "TPM2_Quote" from eq) (by decide +kernel),
      fun _ => produced (a.1.1 rfl) a.2 b⟩

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
