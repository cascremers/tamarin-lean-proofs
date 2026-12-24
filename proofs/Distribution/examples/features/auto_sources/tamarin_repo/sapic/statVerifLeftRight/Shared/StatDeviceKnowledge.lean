import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceFlow

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Target
variable {ex : X} {i : Nat} {σ : S} {d : Target} {s : C} (valid : Valid ex) (adm : Admits ex)

def firstArg (p : F) := p.args[0]?.getD (cls (lit ""))

/- Induct on the use of an input, output or knowledge fact. A reader
output is justified by its earlier input and the cell's status. -/
include valid adm in
theorem Protected.network (sec : Protected ex d s) {r} (f : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (kind : p.name ∈ ["In","Out","K"]) :
    d.Clear (firstArg (p.inst E σ)) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,found,τ,j,lt,g,same⟩ := f.origin valid p mem
    rw [← same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with h | h | h <;> rw [h] at found
    · change ep ∈ [(D[1],D[1].conclusions[0])] at found
      obtain rfl := List.mem_singleton.mp found
      exact ih j lt g D[1].premises[0] (.head _) (by decide)
    · change ep ∈ [(R[9],R[9].conclusions[1]),(R[43],R[43].conclusions[1]),
        (R[49],R[49].conclusions[1]),(R[60],R[60].conclusions[1])] at found
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl | rfl | rfl
      · exact fun _ => rfl
      · exact sec.read valid adm false g (read43 valid adm g)
          (fun h step => ih _ (Nat.lt_trans h lt) step R[37].premises[1] (.tail _ (.head _)) (by decide))
      · exact sec.read valid adm true g (read49 valid adm g)
          (fun h step => ih _ (Nat.lt_trans h lt) step R[37].premises[1] (.tail _ (.head _)) (by decide))
      · exact sec.send valid g
    · change ep ∈ [(D[0],D[0].conclusions[0]),
        (D[2],D[2].conclusions[0]),
        (D[3],D[3].conclusions[0]),
        (D[4],D[4].conclusions[0]),
        (D[5],D[5].conclusions[0]),
        (D[6],D[6].conclusions[0]),
        (D[7],D[7].conclusions[0]),
        (D[8],D[8].conclusions[0]),
        (D[9],D[9].conclusions[0]),
        (D[10],D[10].conclusions[0]),
        (D[11],D[11].conclusions[0])] at found
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ih j lt g D[0].premises[0] (.head _) (by decide)
      · exact sec.independent valid g
      · obtain ⟨a,ha⟩ := g.sorted ⟨"x",.pub⟩
        change d.Clear (cls (τ ⟨"x",.pub⟩))
        rw [ha]
        exact fun _ => rfl
      · exact d.pair (x := v τ "x1") (y := v τ "x2")
          (ih j lt g D[4].premises[0] (.head _) (by decide))
          (ih j lt g D[4].premises[1] (.tail _ (.head _)) (by decide))
      · exact fun path => ih j lt g D[5].premises[0] (.head _) (by decide) (false::path)
      · exact fun path => ih j lt g D[6].premises[0] (.head _) (by decide) (true::path)
      · exact d.encrypt (x := v τ "x1") (v τ "x2")
          (ih j lt g D[7].premises[0] (.head _) (by decide))
      · exact d.decrypt (x := v τ "x1") (k := v τ "x2")
          (ih j lt g D[8].premises[0] (.head _) (by decide))
          (ih j lt g D[8].premises[1] (.tail _ (.head _)) (by decide))
      · exact fun _ => rfl
      · exact ih j lt g D[10].premises[0] (.head _) (by decide)
      · exact ih j lt g D[11].premises[0] (.head _) (by decide)

include valid adm in
theorem Protected.unknown (sec : Protected ex d s) {t : Rat}
    (seen : Occ ex "K" [cls (.fresh d.payload)] t) : False := by
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) valid seen
  change ep ∈ [(D[1],D[1].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have clear := sec.network valid adm f D[1].premises[0] (.head _) (by decide)
  have he : cls (σ ⟨"x",.msg⟩) = cls (.fresh d.payload) :=
    (List.cons.inj (congrArg (fun w : F => w.args) eq)).1
  apply d.not_payload
  rw [← he]
  exact clear

end StatVerif_Security_Device.Device
