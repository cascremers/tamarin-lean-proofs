import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06
import TamarinDyLean.ProtocolProofs.ACPadLabels
import TamarinDyLean.ProtocolProofs.XorNormal
import ProofReuse.OTYT06.Authentication

open DY Tamarin
open Tamarin.Notation

namespace OTYT06.AcAuthentication

#tamarin_proof_traces roles [("xorr", Tamarin.Role.padSum)]
run_cmd AcOTYT06Shared.reuse "#tamarin_disjointness" "#tamarin_proof_invariant"

theorem pads : PadSumLaws "xorr" "zeroo" :=
  ⟨by decide, fun _ => rfl, .inr rfl⟩

#otyt06_pad_invariant
#otyt06_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] :=
  TamarinDyLean.app_of_freeSym sig (by decide) _

run_cmd AcOTYT06Shared.reuse "theorem pub_label" "/-! ## Sums"

theorem xor2 (a b : Bytes) : xorr(a,b) = mkXorU [a,b] :=
  app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) _

theorem atom (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : b.view? AppF = none :=
  view_none_of_fresh hd h

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xorr(a,b)).Invariant tr := by
  rw [xor2]
  exact pads.invariant (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl | rfl) <;> assumption)

private theorem sumComponent {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ xorArgsU b, a.Invariant tr := pads.componentInvariant h

private theorem publicOfPads {tr : ProofTrace} {args : List Bytes}
    (hi : ∀ a ∈ args.flatMap xorArgsU, a.Invariant tr)
    (hn : ∀ a ∈ args.flatMap xorArgsU, (∀ grp, ¬ padIn tr (·.label tr) grp a) → a.Publishable tr)
    (ho : ∀ grp, padCount tr (·.label tr) grp (args.flatMap xorArgsU) % 2 = 1 →
      ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL) : (mkXorU args).Publishable tr :=
  pads.publishableOf hi hn ho

private theorem padParity {tr : ProofTrace} {g : Bytes → Label} {grp : Bytes} {l : List Bytes}
    (h : ∀ a ∈ l, XGoodU a) :
    padCount tr g grp (xorArgsU (mkXorU l)) % 2 = padCount tr g grp (l.flatMap xorArgsU) % 2 := by
  unfold padCount
  rw [xorArgs_mkXorU h, xorListU, countP_xorCancel, (List.mergeSort_perm _ _).countP_eq]

private theorem oddSecret {tr : ProofTrace} {v grp : Bytes}
    (h : padCount tr (·.label tr) grp (xorArgsU v) % 2 = 1)
    (hs : ¬ (AppPreds.padLabel grp).IsCorrupt tr.erase) : ¬ v.Publishable tr :=
  fun hv => hs (pads.oddCorrupt hv h _ (Trace.le_refl _))

run_cmd AcOTYT06Shared.reuse "theorem rkey_pad" "theorem alive_tag_proof"

end OTYT06.AcAuthentication
