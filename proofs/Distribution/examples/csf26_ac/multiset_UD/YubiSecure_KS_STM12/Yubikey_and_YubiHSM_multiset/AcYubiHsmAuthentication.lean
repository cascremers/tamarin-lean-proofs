import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.ACYubikeyHSMMultisetProofs
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import Shared.Lemmas.AcYubiHsmShared

open DY Tamarin
open Tamarin.Notation

namespace Yubikey_and_YubiHSM_multiset.Authentication

private abbrev YSM_AEAD_YUBIKEY_OTP_DECODE.ks (σ : YSM_AEAD_YUBIKEY_OTP_DECODE.Vars) := keystream(σ.kh,σ.N)
private abbrev YSM_AEAD_YUBIKEY_OTP_DECODE.aead (σ : YSM_AEAD_YUBIKEY_OTP_DECODE.Vars) (_ : Vector Bytes 0) :=
  ⟪xorc(senc(YSM_AEAD_YUBIKEY_OTP_DECODE.ks σ,σ.k),⟪σ.k2,σ.did⟫),mac(⟪σ.k2,σ.did⟫,σ.k)⟫
private abbrev YSM_AEAD_YUBIKEY_OTP_DECODE.otp (σ : YSM_AEAD_YUBIKEY_OTP_DECODE.Vars) (_ : Vector Bytes 0) :=
  senc(⟪σ.did,σ.sc,σ.rand⟫,σ.k2)

private abbrev Server_ReceiveOTP_NewSession.ks (σ : Server_ReceiveOTP_NewSession.Vars) := keystream(σ.kh,σ.pid)
private abbrev Server_ReceiveOTP_NewSession.aead (σ : Server_ReceiveOTP_NewSession.Vars) (_ : Vector Bytes 0) :=
  ⟪xorc(senc(Server_ReceiveOTP_NewSession.ks σ,σ.k),⟪σ.k2,σ.sid⟫),mac(⟪σ.k2,σ.sid⟫,σ.k)⟫

run_cmd AcYubiHsmShared.reuse "#tamarin_proof_traces" "#tamarin_proof_invariant"

#tamarin_proof_invariant_ac
#tamarin_proof_kit_ac

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs
theorem exorc (xs : List Bytes) : app sig "xorc" xs = node "xorc" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs
theorem emac (xs : List Bytes) : app sig "mac" xs = node "mac" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs
theorem eks (xs : List Bytes) : app sig "keystream" xs = node "keystream" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs
run_cmd AcYubiHsmShared.reuse "theorem shape_xorc" "/-! ## The lemmas"

end Yubikey_and_YubiHSM_multiset.Authentication
