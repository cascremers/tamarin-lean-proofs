import External._5g_eap_tls.pk_ausf_source.SessionKeyOrigin
import TamarinDyLean.ProtocolProofs.SealedMessages

namespace «5G_EAP_TLS».Prekey
open Tamarin.Semantics SealedMessages «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget

noncomputable abbrev lock (k : Q) : Q := MsgE.applySym "pk" [k]
def closeCipher (matched : Bool) (x : View) := if matched then .sealed x else x
def openCipher (matched : Bool) (x : View) := if matched then
  match x with | .sealed m => m | _ => .ordinary
  else x

def session : View → View | .secret => .secret | _ => .ordinary
def derived : View → View | .pair .secret _ => .secret | _ => .ordinary

private noncomputable def observe (recipient : Q → Bool) (f : FunctionSymbolName) (xs : List (Q × View)) : View :=
  match f.text,xs with
  | "pair", [a,b] => .pair a.2 b.2
  | "fst", [a] => left a.2
  | "snd", [a] => right a.2
  | "aenc", [a,k] => closeCipher (recipient k.1) a.2
  | "adec", [a,k] => openCipher (recipient (lock k.1)) a.2
  | "PRF", [_,p,_] => session p.2
  | "KDF", [k] => derived k.2
  | _,_ => .ordinary

/-- Observe a single fresh prekey and the TLS session and network keys derived
from it. An encryption under the selected recipient retains its plaintext only
for decryption with the corresponding private key. -/
noncomputable def algebra (recipient : Q → Bool) (fresh : FV → View) : EquationModel FV PV (Q × View) where
  fresh n := (cls (.fresh n),fresh n)
  pub s := (cls (.pub s),.literal s)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),observe recipient f xs)

theorem message (recipient : Q → Bool) (fresh : FV → View) (x : M) :
    ((algebra recipient fresh).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((algebra recipient fresh).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem openCipher_seal (guard : Bool) (x : View) : openCipher guard (closeCipher guard x) = x := by cases guard <;> rfl

theorem laws (recipient : Q → Bool) (fresh : FV → View) : (algebra recipient fresh).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [message,message]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have hs : ∀ a ∈ E, a ∈ SealedMessages.equations := by decide +kernel
    have mem := hs e he
    simp only [SealedMessages.equations,Signature.pairing,Signature.asymmetricEncryption,Signature.signing,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact openCipher_seal _ _

theorem sealPublic (b : Bool) {x : View} (hx : x.Public) : (closeCipher b x).Public := by cases b <;> first | exact hx | trivial
theorem sessionPublic {x : View} (hx : x.Public) : (session x).Public := by cases x <;> first | trivial | contradiction
theorem derivedPublic {x : View} (hx : x.Public) : (derived x).Public := by
  cases x <;> try trivial
  rename_i a b
  have h := hx.1
  cases a <;> first | trivial | contradiction

end «5G_EAP_TLS».Prekey
