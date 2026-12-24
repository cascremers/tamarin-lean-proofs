import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsNumeric
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsOOBBredr

namespace BluetoothClassicPairing_SecNCSecNC
open Tamarin.Semantics Bluetooth.DH Bluetooth.DH.Numeric

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private theorem compatible (sel : FV → Bool) : (comparison sel).Respects deep.sig.equations := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Bredr.sound sel _ he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first
    | rfl | apply mulAssoc | apply mulComm | apply mulZero | apply mulInv
    | apply powerPower | apply powerZero | apply addAssoc | apply addComm | apply addZero | apply addSelf

def pairing : Pairing deep :=
  ⟨⟨Bredr.sound, by decide +kernel, rfl⟩,compatible,deep.rules[16],deep.rules[13],false⟩

theorem protocol (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    {ex : Execution FV PV deep.sig.equations} (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    (admitted : deep.Admits ex.trace) : ∀ r ∈ deep.rules, keeps pairing ex r := by
  -- Transfer the single-use pairing restriction to each comparison.
  have Init0 := singleSetup (T := deep) valid "InitDoECDH" "InitOnlyOncePairing"
    (by decide +kernel) (by decide +kernel)
    (fun i j a b => admitted deep.restrictions[0] (List.getElem_mem ..) θ sorts i j ⟨a,b⟩)
  have Init1 := singleNext (T := deep) valid "InitDoECDH" "InitBeginECDH" Init0 (by decide +kernel)
  have Init2 := singleNext (T := deep) valid "InitBeginECDH" "InitComputeECDH" Init1 (by decide +kernel)
  have Init3 := singleNext (T := deep) valid "InitComputeECDH" "InitEndECDH" Init2 (by decide +kernel)
  have Init4 := singleNext (T := deep) valid "InitEndECDH" "InitSecNCSendRandom" Init3 (by decide +kernel)
  have Resp0 := singleSetup (T := deep) valid "RespDoECDH" "RespOnlyOncePairing"
    (by decide +kernel) (by decide +kernel)
    (fun i j a b => admitted deep.restrictions[1] (List.getElem_mem ..) θ sorts i j ⟨a,b⟩)
  have Resp1 := singleNext (T := deep) valid "RespDoECDH" "RespComputeECDH" Resp0 (by decide +kernel)
  have Resp2 := singleNext (T := deep) valid "RespComputeECDH" "RespEndECDH" Resp1 (by decide +kernel)
  have Resp3 := singleNext (T := deep) valid "RespEndECDH" "RespSecNCSendConfirm" Resp2 (by decide +kernel)
  intro r hr
  repeat' first | exact (List.not_mem_nil hr).elim | obtain rfl | hr := List.mem_cons.mp hr
  · intro _ σ fire _
    change True ∧ Public (branch (observation (T := deep) ex σ ⟨"id",.pub⟩)
      (observation (T := deep) ex σ ⟨"cap",.pub⟩)) ∧ True
    rw [publicVar fire "id",publicVar fire "cap"]
    exact ⟨trivial,publicPair publicLiteral publicLiteral,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · intro _ σ fire _
    have h := allocated pairing.setup valid fire "is" (.tail _ (.head _))
    let x := observation (T := deep) ex σ ⟨"is",.fresh⟩
    let pk := power literal x
    change ((x []).1 = 1 ∧ Share pk) ∧ Public (branch pk pk) ∧ ((x []).1 = 1 ∧ Share pk) ∧ True
    unfold pk x
    rw [h]
    exact ⟨⟨rfl,rfl⟩,publicPair publicShare publicShare,⟨rfl,rfl⟩,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
  · intro _ σ _ pre
    have result := And.intro pre.1.2 (shift pre.1.1 (x := observation (T := deep) ex σ ⟨"n",.msg⟩))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · intro _ σ fire _
    have h := allocated pairing.setup valid fire "rs" (.tail _ (.head _))
    let x := observation (T := deep) ex σ ⟨"rs",.fresh⟩
    let pk := power literal x
    change ((x []).1 = 1 ∧ Share pk ∧ Public pk) ∧ Public (branch pk pk) ∧ ((x []).1 = 1 ∧ Share pk ∧ Public pk) ∧ True
    unfold pk x
    rw [h]
    exact ⟨⟨rfl,rfl,publicShare⟩,publicPair publicShare publicShare,⟨rfl,rfl,publicShare⟩,trivial⟩
  · intro _ σ _ pre
    have result := And.intro pre.1.2.1 (And.intro (shift pre.1.1 (x := observation (T := deep) ex σ ⟨"n",.msg⟩)) pre.1.2.2)
    exact ⟨result,trivial,trivial,result,trivial⟩
  · exact fun _ _ _ pre => False.elim pre.1
  · exact fun _ _ _ pre => False.elim pre.1
  · intro _ σ fire pre
    have h := allocated pairing.setup valid fire "nr" (.tail _ (.head _))
    have pub : Public (observation (T := deep) ex σ ⟨"nr",.fresh⟩) := by rw [h]; exact publicScalar
    have part := And.intro pre.1.1 (And.intro pre.1.2.1 pub)
    exact ⟨part,publicPair pub pre.1.2.2,part,trivial⟩
  · intro i σ fire pre
    let code := Msg.cls deep.sig.equations (.app "g" [σ ⟨"pkI",.msg⟩,σ ⟨"pkR",.msg⟩,
      σ ⟨"ni",.msg⟩,σ ⟨"nr",.fresh⟩])
    have issued : Displayed deep ex pairing.resp code := ⟨i,σ,fire,rfl⟩
    have own : Share ((fun x => left (right x)) (shown pairing ex code)) := by
      change Share (((comparison (selected ex)).eval (σ ⟨"pkR",.msg⟩)).1)
      rw [first]
      exact pre.1.1
    have peer : Share ((left) (shown pairing ex code)) →
        Secret (observation (T := deep) ex σ ⟨"dh",.msg⟩) := by
      change Share (((comparison (selected ex)).eval (σ ⟨"pkI",.msg⟩)).1) → _
      rw [first]
      exact pre.1.2.1
    exact ⟨⟨code,issued,peer,pre.1.2.2⟩,⟨code,rfl,issued,own⟩,trivial,pre.1.2.2,trivial,trivial⟩
  · intro _ _ _ pre
    obtain ⟨x,hx,protect,pub⟩ := pre.1
    obtain ⟨y,_,hy,agree⟩ := pre.2.1
    have same := displayUnique Resp3 (p := deep.rules[13].premises[0]) (.head _) rfl rfl hx hy
    subst y
    have done := And.intro (fun _ : true = true => protect agree) pub
    exact ⟨done,trivial,done,trivial⟩
  · intro _ σ fire pre
    have h := allocated pairing.setup valid fire "ni" (.tail _ (.head _))
    have pub : Public (observation (T := deep) ex σ ⟨"ni",.fresh⟩) := by rw [h]; exact publicScalar
    have part := And.intro pre.1.1 (And.intro pre.1.2 pub)
    exact ⟨part,pub,part,trivial⟩
  · intro i σ fire pre
    let code := Msg.cls deep.sig.equations (.app "g" [σ ⟨"pkI",.msg⟩,σ ⟨"pkR",.msg⟩,
      σ ⟨"ni",.fresh⟩,σ ⟨"nr",.msg⟩])
    have issued : Displayed deep ex pairing.init code := ⟨i,σ,fire,rfl⟩
    have own : Share ((left) (shown pairing ex code)) := by
      change Share (((comparison (selected ex)).eval (σ ⟨"pkI",.msg⟩)).1)
      rw [first]
      exact pre.1.1
    have peer : Share ((fun x => left (right x)) (shown pairing ex code)) →
        Secret (observation (T := deep) ex σ ⟨"dh",.msg⟩) := by
      change Share (((comparison (selected ex)).eval (σ ⟨"pkR",.msg⟩)).1) → _
      rw [first]
      exact pre.1.2.1
    exact ⟨⟨code,issued,peer,pre.1.2.2⟩,⟨code,rfl,issued,own⟩,trivial,trivial,trivial⟩
  · intro _ _ _ pre
    obtain ⟨x,hx,protect,pub⟩ := pre.1
    obtain ⟨y,_,hy,agree⟩ := pre.2.1
    have same := displayUnique Init4 (p := deep.rules[16].premises[0]) (.head _) rfl rfl hx hy
    subst y
    have done := And.intro (fun _ : true = true => protect agree) pub
    exact ⟨done,trivial,done,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1.1,publicPair publicZero pre.1.2,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1.1,publicPair publicZero pre.1.2,trivial,trivial⟩
  · intro _ σ fire pre
    have id := publicVar fire "idR"
    have gate : (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 = true := by rw [id]; rfl
    have eq : (if (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 then
        observation (T := deep) ex σ ⟨"dh",.msg⟩ else zero) = observation (T := deep) ex σ ⟨"dh",.msg⟩ :=
      ite_eq_left gate
    have keep := fun h => show Secret (if (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 then
        observation (T := deep) ex σ ⟨"dh",.msg⟩ else zero) from eq.symm ▸ pre.1 h
    exact ⟨keep,publicLiteral,keep,trivial,trivial⟩
  · intro _ σ fire pre
    have id := publicVar fire "idR"
    have gate : (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 = true := by rw [id]; rfl
    have eq : (if (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 then
        observation (T := deep) ex σ ⟨"dh",.msg⟩ else zero) = observation (T := deep) ex σ ⟨"dh",.msg⟩ :=
      ite_eq_left gate
    have keep := fun h => show Secret (if (observation (T := deep) ex σ ⟨"idR",.pub⟩ []).2 2 then
        observation (T := deep) ex σ ⟨"dh",.msg⟩ else zero) from eq.symm ▸ pre.1 h
    exact ⟨keep,publicLiteral,keep,trivial,trivial⟩
  · intro _ _ _ pre
    obtain ⟨x,hx,issuedI,shareI⟩ := pre.2.1
    obtain ⟨y,hy,issuedR,shareR⟩ := pre.2.2.2.1
    have same := Option.some.inj (hx.symm.trans hy)
    subst y
    exact ⟨⟨x,hx,issuedI,shareR⟩,⟨x,hy,issuedR,shareI⟩,trivial⟩

theorem secNC_secNC_weaksecret_init_proof : secNC_secNC_weaksecret_init := by
  intro tr adm θ sorts _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact privateKey pairing adm (protocol θ sorts) finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secNC_secNC_weaksecret_resp_proof : secNC_secNC_weaksecret_resp := by
  intro tr adm θ sorts _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact privateKey pairing adm (protocol θ sorts) finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secNC_secNC_double_impersonation_proof : secNC_secNC_double_impersonation := by
  intro tr adm θ sorts _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rintro ⟨finish,_⟩ ⟨_,_,known,_⟩
  exact privateKey pairing adm (protocol θ sorts) finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

end BluetoothClassicPairing_SecNCSecNC
