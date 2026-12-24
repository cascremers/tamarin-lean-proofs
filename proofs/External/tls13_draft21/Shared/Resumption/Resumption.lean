import External.tls13_draft21.Shared.Handshake.Handshake

namespace TLS13Draft21
open Tamarin.Semantics

def component (x : TheoryTerm) (i : Nat) : TheoryTerm :=
  match x with
  | .app _ xs => xs[i]?.getD (.pub "")
  | _ => .pub ""

def master (x : TheoryTerm) := component (component (component x 1) 0) 0
def messages (x : TheoryTerm) := component (component x 1) 1

/-- Check the key and transcript in the same RRMS row, including their
sharing of the argument under the hash. -/
def rmsShape (a : Fact TheoryTerm) : Bool :=
  let v := a.args[3]?.getD (.pub "")
  let ms := master v
  let m := messages v
  let rms := Term.app "Expand" [ms, .app "pair" [.pub "rms", .app "h" [m]], .pub "32"]
  v == .app "pair" [component v 0, .app "pair" [rms, m]]

abbrev digest (m : M) : M := .app "h" [m]
abbrev info (m : M) : M := pair (.pub "rms".toUTF8) (digest m)
abbrev expand (ms m : M) : M := .app "Expand" [ms, info m, .pub "32".toUTF8]

theorem expandCong {ms ms' m m' : M} (h : cls ms = cls ms') (e : cls m = cls m') :
    cls (expand ms m) = cls (expand ms' m') := by
  simp only [expand, info, pair, digest, cls, Msg.cls_app, List.map_cons, List.map_nil]
  unfold cls at h e
  rw [h,e]

theorem keyShape {a : Fact TheoryTerm} (hc : rmsShape a = true) {σ : GSubst FV PV}
    {peer rms m : M}
    (eq : (a.inst sig.equations σ).args[3]? = some (cls (pair peer (pair rms m)))) :
    ∃ ms, cls (expand ms m) = cls rms := by
  simp only [Fact.inst,List.getElem?_map] at eq
  cases h : a.args[3]? with
  | none => simp [h] at eq
  | some v =>
    simp only [rmsShape,h,Option.getD_some,beq_iff_eq] at hc
    simp only [h,Option.map_some,Option.some.injEq] at eq
    conv at eq => lhs; rw [hc]
    simp only [Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil] at eq
    have parts := pairParts (pairParts eq).2
    exact ⟨(master v).inst σ, (expandCong rfl parts.2.symm).trans parts.1⟩

private theorem builtHash {m : M} (hm : m.Built sig) : (digest m).Built sig :=
  .app _ _ rfl (by simp [hm])
private theorem builtInfo {m : M} (hm : m.Built sig) : (info m).Built sig := by
  refine .app _ _ rfl ?_
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact .pub _
  · exact builtHash hm

theorem sameTranscript {ms ms' m m' : M} (hm : m.Built sig) (hm' : m'.Built sig)
    (same : cls (expand ms m) = cls (expand ms' m')) : cls m = cls m' := by
  have fields := TamarinDyLean.free_application_argument ok (f := "Expand")
    (xs := [ms, info m, .pub "32".toUTF8]) (ys := [ms', info m', .pub "32".toUTF8])
    rfl rfl rfl same 1 rfl rfl
    (builtInfo hm) (builtInfo hm')
  exact TamarinDyLean.free_application_argument ok (f := "h") (xs := [m]) (ys := [m'])
    rfl rfl rfl (pairParts fields).2 0 rfl rfl hm hm'

#tamarin_check_axioms keyShape
#tamarin_check_axioms sameTranscript
end TLS13Draft21
