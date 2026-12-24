import TamarinDyLean.ProtocolProofs.SumNormal

open DY
namespace Tamarin

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `x + z` holds the elements of `x`; with at least two of them it is a union with at least as many
    elements, so it is not a value with fewer elements. -/
theorem mkUnionN_ne_of_length {u : String} {x y z : Bytes} (hx : 2 ≤ (unionArgsN u x).length)
    (hy : (unionArgsN u y).length < (unionArgsN u x).length) : mkUnionN u [x, z] ≠ y := by
  intro h
  have hlen : (unionArgsN u x).length ≤
      (([x, z].flatMap (unionArgsN u)).mergeSort ule).length := by
    rw [List.length_mergeSort]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  unfold mkUnionN at h
  generalize ([x, z].flatMap (unionArgsN u)).mergeSort ule = L at h hlen
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · have := congrArg (unionArgsN u) h
    rw [unionArgsN_self] at this
    rw [← this] at hy
    simp only [List.length_cons] at hy hlen
    omega

end Tamarin
