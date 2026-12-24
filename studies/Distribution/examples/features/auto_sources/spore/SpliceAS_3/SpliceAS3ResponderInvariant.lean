import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Shared.Lemmas.SpliceASResponderShared
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_3.Authentication

run_cmd SpliceASResponderShared.reuse "#tamarin_proof_traces" "private abbrev boxBody"

private abbrev boxBody (c n : Bytes) := ⟪pub "4",c,n⟫
private abbrev signedBody (_c t l box : Bytes) := ⟪pub "3",t,l,box⟫
private abbrev replyBody (_s n : Bytes) := ⟪pub "5",app sig "inc" [n]⟫

run_cmd SpliceASResponderShared.reuse "def longUse" "private theorem signed_fields"

private theorem signed_fields {c t l n p t' l' n' p' : Bytes}
    (h : signedBody c t l (aenc(boxBody c n,p)) = signedBody c t' l' (aenc(boxBody c n',p'))) : n = n' ∧ p = p' := by
  have he := tuple_inj sig_known rfl (xs := [pub "3",t,l,aenc(boxBody c n,p)])
    (ys := [pub "3",t',l',aenc(boxBody c n',p')]) (by simp) h
  simp only [List.cons.injEq,and_true,true_and] at he
  have box := he.2.2
  rw [aenc_eq,aenc_eq] at box
  have hh := (node_inj box).2
  simp only [List.cons.injEq,and_true] at hh
  exact ⟨(pair_inj (pair_inj hh.1).2).2,hh.2⟩

run_cmd SpliceASResponderShared.reuse "private theorem confirm" "private theorem box_public"

private theorem box_public {c n p tr} (hc : c.Publishable tr) (hn : n.Publishable tr) (hp : p.Publishable tr) :
    aenc(boxBody c n,p).Publishable tr := by
  have body : (boxBody c n).Publishable tr := tuple_publishable sig_known rfl (by simp)
    (by simpa using And.intro (pub_publishable "4" tr) ⟨hc,hn⟩)
  exact app_publishable sig_known _ _ (by simpa using And.intro body hp)


run_cmd SpliceASResponderShared.reuse "private theorem read_box" "private theorem sign_body_public"

private theorem sign_body_public {c t l b tr} (_pc : c.Publishable tr) (pt : t.Publishable tr) (pl : l.Publishable tr)
    (pb : b.Publishable tr) : (signedBody c t l b).Publishable tr :=
  pair_pub (pub_publishable "3" _) (pair_pub pt (pair_pub pl pb))

private theorem reply_public {s n tr} (_ps : s.Publishable tr) (pn : n.Publishable tr) : (replyBody s n).Publishable tr :=
  pair_pub (pub_publishable "5" _) (app_publishable sig_known _ _ (by simpa using pn))

run_cmd SpliceASResponderShared.reuse "private theorem fresh_public" "end SpliceAS_2.Authentication"

end SpliceAS_3.Authentication
