/-
  Design document §14 item 31 (D120), §16 (D70): `acc_blamed_inj`, `acc_blamed_min` and
  `acc_verif_empty` of `examples/accountability/masters-thesis-morio/WhoDunit.spthy` (and of its
  copy `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, whose generated text
  differs only in a comment), without hypotheses.

  These are the trace lemmas into which Tamarin translates `lemma acc: blamed accounts for "…"`.
  - `acc_blamed_inj` is `⊤`, and `acc_blamed_min` asks for no `x.1` with `x.1 = x` and `x ≠ x.1`:
    both hold in every trace.
  - `acc_verif_empty`: if no `Blame` is logged, no `Unequal` is either, by the restriction
    `unequal_blame` (an `Unequal(sid)` comes with a `Blame(sid, x)`).
-/
import Distribution.examples.accountability.Shared.SapicRWhoDunit

open DY Tamarin

namespace WhoDunit

theorem acc_blamed_inj_proof : acc_blamed_inj := fun _ _ _ _ => trivial

theorem acc_blamed_min_proof : acc_blamed_min := by
  intro _ _ _ _ _ _ _ _ ⟨_, _, _, _, e, hne⟩
  exact hne e.symm

theorem acc_verif_empty_proof : acc_verif_empty := by
  intro tr _ _ hr hnb ⟨sid, i, hi⟩
  obtain ⟨x, j, hj⟩ := hr.1 sid i hi
  exact hnb ⟨x, sid, j, hj⟩

end WhoDunit
