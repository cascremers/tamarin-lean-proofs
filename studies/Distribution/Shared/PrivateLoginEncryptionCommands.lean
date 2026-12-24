import Distribution.Shared.SharedProofCommands

namespace PrivateLoginEncryption
open Lean Elab Command

inductive Mode where
  | hash | user | aggregator | combined
  deriving BEq

def Mode.userKey (m : Mode) := m == .user || m == .combined
def Mode.aggregatorKey (m : Mode) := m == .aggregator || m == .combined

def Mode.theory : Mode → String
  | .hash => "POIDC_H"
  | .user => "POIDC_enc_U"
  | .aggregator => "POIDC_enc_A"
  | .combined => "POIDC_CMB"

/-- Retain the plaintext and randomness of an encryption. The interpretation of
decryption projects the plaintext, validating the model's decryption equation. -/
def sessions (s : String) : String := s.replace "  | \"h\", [a]" ("  | \"raenc\", [m,r,_] => .pair m r\n" ++
  "  | \"radec\", [.pair m _,_] => m\n  | \"h\", [a]")

def verification (m : Mode) (s : String) : String :=
  if m.aggregatorKey then s.replace "\"ltk\"" "\"ltkIdP\"" else s

def signatures (m : Mode) (s : String) : String := Id.run do
  let s := verification m s
  let mask := if m == .combined then
    "V.pair (.pair (.pair cl rpNonce) (observe \"fst\" [userNonce])) (.pair (.pair cl rpNonce) (observe \"snd\" [userNonce]))"
    else "V.pair (.pair cl rpNonce) userNonce"
  let owner := if m == .combined then "(V.pair.inj (V.pair.inj (V.pair.inj eq).1).1).1" else "(V.pair.inj (V.pair.inj eq).1).1"
  return s.replace "end POIDC.Login" ("theorem decryptSafe {ctx a b} (ok : Safe ctx a) : Safe ctx (observe \"radec\" [a,b]) := by\n" ++
      "  cases a <;> first | exact ok.1 | exact True.intro\n\nend POIDC.Login")
    |>.replace "V.digest (.pair cl (.pair rpNonce userNonce))" mask
    |>.replace "(V.pair.inj (V.digest.inj eq)).1" owner
    |>.replace ":= fields = tail aud" ":= ∃ extra, fields = .pair (tail aud) extra"
    |>.replace "  (V.pair.inj (x.symm.trans y)).2"
      "  by\n    obtain ⟨_,x⟩ := x\n    obtain ⟨_,y⟩ := y\n    exact (V.pair.inj (V.pair.inj (x.symm.trans y)).1).2"

private def member : Nat → String
  | 0 => "(.head _)"
  | n+1 => "(.tail _ " ++ member n ++ ")"

private def pre (n : Nat) := "(pre _ " ++ member n ++ ")"
private def freshOk (name : String) (index : Nat) :=
  s!"(freshSafe ctx f \"{name}\").mpr ((allocation ctx f \"{name}\" {member index}).mpr (fun h => h))"

private def block (name body : String) := "  · -- " ++ name ++ "\n    " ++ body ++ "\n"

private def additionalKey (first second : String) :=
  s!"exact secondaryPublic f \"{first}\" \"{second}\" rfl (fun h => h.1)"

private def sendRequest (m : Mode) : String := Id.run do
  let name := "Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest"
  let useBoth := m == .combined
  let a := if useBoth then freshOk "rndU" 4 else freshOk "rnd" 4
  let b := freshOk "rndA" 5
  let client := "publicSafe ctx f \"client_id\""
  let payload := s!"⟨{client},{pre 3}.1⟩"
  let nonce := if useBoth then s!"(V.pair (F σ \"rndU\") (F σ \"rndA\"))" else "(F σ \"rnd\")"
  let okNonce := if useBoth then s!"⟨{a},{b}⟩" else a
  let okMask := if useBoth then s!"⟨⟨{payload},{a}⟩,{payload},{b}⟩" else s!"⟨{payload},{a}⟩"
  let account := pre (if useBoth then 6 else 5) ++ (if m.userKey then ".1" else "")
  return block name (s!"apply authenticate (un := {nonce}) (rp := P σ \"RPFromBinding\") (red := P σ \"redirect_uri_RP\") {pre 0} {pre 1} {pre 2} {account} {pre 3}.2 (publicSafe ctx f \"userID\")\n    exact {okMask}") ++
    block name s!"exact ⟨{okNonce},bound (u := {nonce}) {pre 3}.2⟩" ++ block name s!"exact {okNonce}"

private def issueToken (m : Mode) : String := Id.run do
  let user := s!"⟨True.intro,{pre 1}.2⟩"
  let aggr := s!"⟨True.intro,{pre 5}⟩"
  let keys := if m == .combined then s!"⟨{user},{aggr}⟩" else if m.userKey then user else aggr
  let account := pre 1 ++ (if m.userKey then ".1" else "")
  return block "Authentication_Response_IdP" s!"exact issue (u := P σ \"User\") (cred := F σ \"userSecret\") {pre 0} {account} ⟨_,rfl⟩ (fun a => ⟨⟨True.intro,a⟩,{keys}⟩) (publicSafe ctx f \"IdP\") (publicSafe ctx f \"userID\")"

def invariant (m : Mode) (s : String) : CommandElabM String := do
  let s := s.replace ", R[37], freshRule" ", R[37], R[38], R[39], freshRule" |>.replace
    " | rfl\n  all_goals repeat'" " | rfl | rfl | rfl\n  all_goals repeat'"
  let [head,auth] := s.splitOn "  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest\n    apply" | throwError "expected browser authentication"
  let [_,tail] := auth.splitOn "  · -- Browser_POIDC_Send_IdToken_to_URI_from_Binding\n" | throwError "expected browser delivery"
  let mut s := head ++ sendRequest m ++ issueToken m ++ "  · -- Browser_POIDC_Send_IdToken_to_URI_from_Binding\n" ++ tail.replace (") rfl " ++ pre 5 ++ ".2") (") ⟨_,rfl⟩ " ++ pre 5 ++ ".2")
  if m.userKey then
    s := s.replace "\"User_registration_at_IdP\",[u,d,c,uid] => Credential ctx u d c uid"
      "\"User_registration_at_IdP\",[u,d,c,uid,k] => Credential ctx u d c uid ∧ Safe ctx k"
    s := s.replace "    refine ⟨(freshSafe ctx f \"userSecret" "    refine ⟨?_,True.intro⟩\n    refine ⟨(freshSafe ctx f \"userSecret"
    let user := "  · -- Adversary_registers_at_IdP\n    refine"
    s := s.replace user (block "User_registers_at_IdP" (additionalKey "userSecret" "skU") ++ user)
    let idp := "  · -- Initialization_IdP\n    exact ⟨⟨i,σ,f,rfl,rfl⟩,(freshSafe"
    s := s.replace idp (block "Adversary_registers_at_IdP" (additionalKey "userSecretAdv" "skUAdv") ++ idp)
  if m.aggregatorKey then
    s := s.replace "    | \"Ltk\"," "    | \"Aggregator_Pk\",[_,k] => Safe ctx k\n    | \"Ltk\","
    s := s.replace "(freshSafe ctx f \"ltk\").trans (firstAllocation ctx f \"ltk\"" "(freshSafe ctx f \"ltkIdP\").trans (firstAllocation ctx f \"ltkIdP\""
    let publicKey := "  · -- Initialization_IdP\n    exact ⟨⟨i,σ,f,rfl,rfl⟩,True.intro⟩\n"
    s := s.replace publicKey (publicKey ++ block "Initialization_IdP" (additionalKey "ltkIdP" "skAggr"))
  return s

def encryptionRules : List (String × String) := [
  ("App_raenc",block "App_raenc" s!"exact ⟨{pre 0},{pre 1}⟩"),
  ("App_radec",block "App_radec" s!"exact decryptSafe (a := v (msg σ \"x1\")) (b := v (msg σ \"x2\")) {pre 0}")]

def conclusion (m : Mode) (s : String) : String := Id.run do
  let user := "(.pair (lit \"user_pk\") (v (msg σ \"pkU\")))"
  let aggr := "(.pair (lit \"aggregator_pk\") (v (msg σ \"pkAggr\")))"
  let extra := if m == .combined then s!"(.pair {user} {aggr})" else if m.userKey then user else aggr
  let fields := s!"(V.pair (tail aud) {extra})"
  let s := s.replace "(tail aud)" fields |>.replace "⟨tail aud,aud," ("⟨" ++ fields ++ ",aud,")
    |>.replace "rw [idp,uid],rfl," "rw [idp,uid],⟨_,rfl⟩,"
  if m == .combined then return s.replace "(v (msg σ \"user_nonce\"))" "(V.pair (v (msg σ \"rndU\")) (v (msg σ \"rndA\")))"
  return s

end PrivateLoginEncryption
