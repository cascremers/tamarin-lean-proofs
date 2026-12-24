import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyNoBsnSignatures

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Credentials (ctx : Context) (a b c d : M) :=
  Safe ctx a ∧ Safe ctx b ∧ Safe ctx c ∧ Safe ctx d

abbrev Prepared (ctx : Context) (p h k t digest bsn a b c d e : M) :=
  Request ctx p h k t digest ∧ digest = commit a b c d e ∧ bsn = bottom ∧ Credentials ctx a b c d

-- The two channel directions use different terminal labels. Keep the
-- linear request identifier and digest until the host exports the packet.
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
  | "Host_State_09" => v 3 = bottom
  | "Host_State_10" => Prepared ctx (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)
  | "TPM_Generic_DAA_SK" => Safe ctx (atArg 0 (atArg 1 (v 1)))
  | _ => True

abbrev HoldsAt (ctx : Context) (p : GFact FV PV E) := state ctx p.name (p.args.map view)
abbrev Preserves (ctx : Context) (r : Rule) :=
  ∀ {i σ}, Fire ctx.ex i r σ →
    (∀ p ∈ r.premises, HoldsAt ctx (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, HoldsAt ctx (q.inst E σ)

variable {ctx : Context} {i : Nat} {r : Rule} {σ : GS} {x : M}

theorem started (f : Fire ctx.ex i r σ) (s name : String)
    (action : Act ctx.ex name [Pub σ s] (tick i)) : Started ctx name (P σ s) := by
  obtain ⟨p,h⟩ := f.sorted ⟨s,.pub⟩
  unfold P Pub
  rw [h]
  refine ⟨.pub _,rfl,tick i,?_⟩
  unfold Pub at action
  rw [h] at action
  exact action

theorem bound (f : Fire ctx.ex i R[7] σ) (a : Started ctx "TPM_Init" (P σ "PS"))
    (b : Started ctx "Host_Init" (P σ "AS")) (c : Started ctx "Issuer_Init" (X σ "I")) :
    Bound ctx (P σ "PS") (P σ "AS") :=
  ⟨a,b,_,c,tick i,event (ctx := ctx) (i := i) "Bind" (R[7].actions[0].inst E σ).args
    ((f.firingAt ctx.valid).action _ (.head _))⟩

theorem unrevealed (f : Fire ctx.ex i R[12] σ)
    (issued : Issued ctx (X σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f")) :
    Safe ctx (F σ "f") := by
  obtain ⟨n,h⟩ := atom (ctx := ctx) f "f"
  rw [h]
  intro eq
  have seen : Act ctx.ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F σ "TPM_EK_Seed")] (tick i) :=
    event (ctx := ctx) (i := i) "KeyReveal" (R[12].actions[1].inst E σ).args
      ((f.firingAt ctx.valid).action _ (.tail _ (.head _)))
  rw [(issued (h.trans eq)).2.1] at seen
  exact ctx.secure _ seen

end TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
