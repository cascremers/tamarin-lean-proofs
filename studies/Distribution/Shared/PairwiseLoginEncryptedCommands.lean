import Distribution.Shared.PairwiseLoginRuleCommands

namespace PairwiseLoginEncrypted
open Lean Elab Command

/-- Preserve the whole ciphertext in the pairwise model. Exact reconstruction of
the original user term also requires recognizing successful legitimate decryptions. -/
def model (s : String) : String := Id.run do
  let s := s.replace "  | proof (data : V)" "  | cipher (m r k : V)\n  | proof (data : V)"
    |>.replace "  | .proof a => .app" "  | .cipher m r k => .app \"raenc\" [message m,message r,message k]\n  | .proof a => .app"
    |>.replace "noncomputable def observe" ("noncomputable def decrypt (m r key supplied : V) : V := by\n  classical\n" ++
      "  exact if key = supplied then m else .other (.app \"radec\" [.app \"raenc\" [message m,message r,.app \"pk\" [message key]],message supplied])\n\n" ++
      "theorem decryptSame (m r k : V) : decrypt m r k k = m := by classical exact ite_eq_left rfl\n\nnoncomputable def observe")
    |>.replace "  | \"zk_prove\", [a]" ("  | \"raenc\", [m,r,k] => .cipher m r k\n" ++
      "  | \"radec\", [.cipher m r (.publicKey k),s] => decrypt m r k s\n  | \"zk_prove\", [a]")
    |>.replace "E[5],E[6]] at he" "E[5],E[6],E[7]] at he"
    |>.replace "rcases he with rfl | rfl" "rcases he with rfl | rfl | rfl"
    |>.replace "| exact acceptsSubject" "| exact decryptSame _ _ _ | exact acceptsSubject"
    |>.replace "(n := 6)" "(n := 7)"
  return s.replace "  · rename_i proof uid" ("  · rename_i m r k supplied\n    classical\n    by_cases h : k = supplied\n" ++
    "    · subst supplied\n      rw [decryptSame]\n      exact EqE.inst (List.getElem_mem (l := E) (n := 6) (by decide))\n" ++
    "        (fun i => match i with | 0 => message m | 1 => message r | _ => message k)\n" ++
    "    · rw [decrypt,ite_eq_right h]\n      exact EqE.refl _\n  · rename_i proof uid")

def signatures (s : String) : String := Id.run do
  let s := PrivateLoginEncryption.signatures .aggregator s
  let s := s.replace "abbrev mask (cl" "noncomputable abbrev mask (cl"
    |>.replace "V.pair (.pair cl rpNonce) userNonce"
    "V.cipher (.pair cl rpNonce) (observe \"fst\" [userNonce]) (observe \"snd\" [userNonce])"
    |>.replace "(V.pair.inj (V.pair.inj eq).1).1" "(V.pair.inj (V.cipher.inj eq).1).1"
    |>.replace "| .signed m r k => Safe ctx m" "| .cipher m r k => Safe ctx m ∧ Safe ctx r ∧ Safe ctx k\n  | .signed m r k => Safe ctx m"
  return s.replace ("  cases a <;> first | exact ok.1 | exact True.intro\n\nend POIDC.Login") (
    "  cases a <;> try exact True.intro\n  rename_i m r key\n  cases key <;> try exact True.intro\n  rename_i k\n" ++
    "  change Safe ctx (decrypt m r k b)\n  unfold decrypt\n  split <;> first | exact ok.1 | exact True.intro\n\nend POIDC.Login")

private def member : Nat → String
  | 0 => "(.head _)"
  | n+1 => "(.tail _ " ++ member n ++ ")"
private def pre (n : Nat) := "(pre _ " ++ member n ++ ")"

def invariant (s : String) : String := Id.run do
  let s := s.replace ", R[39], freshRule" ", R[39], R[40], R[41], freshRule" |>.replace
    " | rfl\n  all_goals repeat'" " | rfl | rfl | rfl\n  all_goals repeat'"
  let s := s.replace "    | \"Ltk\"," "    | \"Aggregator_Pk\",[_,k] => Safe ctx k\n    | \"Ltk\","
    |>.replace "(freshSafe ctx f \"ltk\").trans (firstAllocation ctx f \"ltk\"" "(freshSafe ctx f \"ltkIdP\").trans (firstAllocation ctx f \"ltkIdP\""
  let key := "  · -- Initialization_IdP\n    exact ⟨⟨i,σ,f,rfl,rfl⟩,True.intro⟩\n"
  let s := s.replace key (key ++ "  · -- Initialization_IdP\n    exact secondaryPublic f \"ltkIdP\" \"skAggr\" rfl (fun h => h.1)\n")
  let salt := "(.pair (F σ \"user_nonce\") (v (msg σ \"pkAggr\")))"
  let s := s.replace "apply authenticate (rp :=" ("apply authenticate (un := " ++ salt ++ ") (rp :=")
    |>.replace (s!"    · exact ⟨publicSafe ctx f \"client_id\",{pre 3}.1,") (s!"    · refine ⟨⟨publicSafe ctx f \"client_id\",{pre 3}.1⟩,?_,{pre 7}⟩\n      exact ")
    |>.replace (".mpr (fun h => h))⟩\n  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest\n    exact ⟨⟨") (".mpr (fun h => h))\n  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest\n    exact ⟨⟨")
    |>.replace (",bound " ++ pre 3 ++ ".2") (",bound (u := " ++ salt ++ ") " ++ pre 3 ++ ".2")
    |>.replace "(certifiedAt f) rfl (fun a => ⟨True.intro,a⟩)" (s!"(certifiedAt f) ⟨_,rfl⟩ (fun a => ⟨⟨True.intro,a⟩,True.intro,{pre 5}⟩)")
    |>.replace (") rfl " ++ pre 5 ++ ".2") (") ⟨_,rfl⟩ " ++ pre 5 ++ ".2")
  let deduction := s!"  · -- App_raenc\n    exact ⟨{pre 0},{pre 1},{pre 2}⟩\n  · -- App_radec\n    exact decryptSafe (a := v (msg σ \"x1\")) (b := v (msg σ \"x2\")) {pre 0}\n"
  return s.replace "  · -- App_zk_prove\n" (deduction ++ "  · -- App_zk_prove\n")

def conclusion (s : String) : String := Id.run do
  let salt := "(V.pair (v (msg σ \"rnd\")) (v (msg σ \"pkAggr\")))"
  let fields := "(V.pair (tail aud) (.pair (lit \"aggregator_pk\") (v (msg σ \"pkAggr\"))))"
  return s.replace "(F σ \"nonce\") (v (msg σ \"rnd\"))" ("(F σ \"nonce\") " ++ salt)
    |>.replace "(tail aud)" fields |>.replace "⟨tail aud,aud," ("⟨" ++ fields ++ ",aud,")
    |>.replace "    rfl,_,_,_,rfl,_,rp ▸ idp ▸ reg" ("    ⟨_,rfl⟩,P σ \"client_id\",F σ \"nonce\"," ++ salt ++ ",rfl,_,rp ▸ idp ▸ reg")

end PairwiseLoginEncrypted
