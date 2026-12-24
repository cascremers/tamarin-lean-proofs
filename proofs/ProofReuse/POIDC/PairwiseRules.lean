import ProofReuse.POIDC.PairwiseSources

namespace PairwiseLoginRules
open Lean Elab Command

private def member : Nat → String
  | 0 => "(.head _)"
  | n+1 => "(.tail _ " ++ member n ++ ")"
private def pre (n : Nat) := "(pre _ " ++ member n ++ ")"
private def freshOk (name : String) (index : Nat) :=
  s!"(freshSafe ctx f \"{name}\").mpr ((allocation ctx f \"{name}\" {member index}).mpr (fun h => h))"
private def block (name body : String) := "  · -- " ++ name ++ "\n    " ++ body ++ "\n"

def invariant : CommandElabM String := do
  let s := include_str "../../Distribution/Shared/POIDC/PrivateLogin/Invariant.lean"
  let s := s.replace ", R[37], freshRule" ", R[37], R[38], R[39], freshRule" |>.replace
    " | rfl\n  all_goals repeat'" " | rfl | rfl | rfl\n  all_goals repeat'"
  let s := s.replace "\"St_Browser_2\",[_,m,d,n,a] => Safe ctx n" "\"St_Browser_2\",[_,m,d,n,r,subject,_,a] => Safe ctx (.pair n (.pair r subject))"
  let accountEvent := fun u => "ctx.ex.trace.actionOccursAt ⟨\"UserID_belongs_To\",false,[Q (message (P σ \"userID\")),Q (raw (P σ \"" ++ u ++ "\")),Q (raw (P σ \"IdP\"))]⟩ _"
  let fixAccount := fun (src u : String) => src.replace ("event ctx.ex \"UserID_belongs_To\" [P σ \"userID\",P σ \"" ++ u ++ "\",P σ \"IdP\"] _\n    simp only [event,List.map_cons,List.map_nil,rawP f]") (accountEvent u ++ "\n    rw [messageP f,rawP f,rawP f]")
  let s := fixAccount (fixAccount s "User") "Adversary"
  let s := s.replace "    rw [← u]\n    simp only [event,List.map_cons,List.map_nil,rawP f]" ("    have uq := congrArg (fun x => Q (message x)) u\n    rw [messageP f,messageClass] at uq\n    rw [← uq]")
  let [head,auth] := s.splitOn "  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest\n    apply" | throwError "expected browser authentication"
  let [_,tail] := auth.splitOn "  · -- Browser_POIDC_Send_IdToken_to_URI_from_Binding\n" | throwError "expected browser delivery"
  let name := "Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest"
  let n := freshOk "user_nonce" 4
  let r := freshOk "user_nonce_2" 5
  let subject := "⟨publicSafe ctx f \"userID\",publicSafe ctx f \"client_id\"⟩"
  let send := block name (s!"apply authenticate (rp := P σ \"RPFromBinding\") (red := P σ \"redirect_uri_RP\") {pre 0} {pre 1} {pre 2} {pre 6} {pre 3}.2 (publicSafe ctx f \"userID\")\n    · exact ⟨{subject},{r}⟩\n    · exact ⟨publicSafe ctx f \"client_id\",{pre 3}.1,{n}⟩")
  let state := block name s!"exact ⟨⟨{n},{r},{subject}⟩,bound {pre 3}.2⟩"
  let issue := block "Authentication_Response_IdP" s!"exact issue (u := P σ \"User\") (cred := F σ \"userSecret\") {pre 0} {pre 1} (certifiedAt f) rfl (fun a => ⟨True.intro,a⟩) (publicSafe ctx f \"IdP\")"
  let deduction := block "App_zk_prove" s!"exact {pre 0}" ++ block "App_zk_verify" s!"exact checkSafe (ctx := ctx) (v (msg σ \"x1\")) (v (msg σ \"x2\"))"
  return head ++ send ++ state ++ block name s!"exact {n}" ++ block name s!"exact {r}" ++ issue ++
    "  · -- Browser_POIDC_Send_IdToken_to_URI_from_Binding\n" ++ tail.replace "\nopen Execution in" (deduction ++ "\nopen Execution in")

end PairwiseLoginRules
