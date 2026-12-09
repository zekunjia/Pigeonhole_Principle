module

public import Pigeonhole_Principle.ThinningTransferRelation

@[expose] public section

namespace Pigeonhole_Principle.Thinning.TransferContext

variable {M : Type*} [LinearOrder M] {Λ : Type*}
variable {F : Λ → Pair M → Fin 3 → M} {Y Y₀ S : Set M}

theorem transfer_function_triple (C : TransferContext F Y Y₀ S)
    (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (f : M → M)
    (hf : ∀ v ∈ S, ValueTransfer F C.baseline Y₀ C.target.support A.forward v (f v))
    (U : TripleIn S) :
    ∃ ℓ r, r.In C.target.support ∧ ∀ c, F ℓ r c = f (U.values c) := by
  obtain ⟨ℓ, r, hr, hR⟩ := C.transfer_triple A hrange U
  refine ⟨ℓ, r, hr, fun c ↦ ?_⟩
  exact (C.transfer_eq_iff A (U.values_mem c) (U.values_mem c)
    (hR c) (hf _ (U.values_mem c))).mp rfl

theorem transfer_function_injective (C : TransferContext F Y Y₀ S)
    (A : AnchorMotion Y₀ C.anchors) (f : M → M)
    (hf : ∀ v ∈ S, ValueTransfer F C.baseline Y₀ C.target.support A.forward v (f v)) :
    Set.InjOn f S := by
  intro v hv w hw he
  exact (C.transfer_eq_iff A hv hw (hf v hv) (hf w hw)).mpr he

theorem transfer_function_strictMono (C : TransferContext F Y Y₀ S)
    (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (hinc : IncreasingTripleMaps F C.target.support) (f : M → M)
    (hf : ∀ v ∈ S, ValueTransfer F C.baseline Y₀ C.target.support A.forward v (f v)) :
    StrictMonoOn f S := by
  intro x hx y hy hxy
  obtain ⟨U, ⟨i, hi⟩, ⟨j, hj⟩, _hz⟩ := C.source.cover_three x y y hx hy hy
  obtain ⟨ℓ, r, hr, hF⟩ := C.transfer_function_triple A hrange f hf U
  have hij : i < j := U.values_strictMono.lt_iff_lt.mp (by simpa [hi, hj] using hxy)
  simpa only [hF, hi, hj] using hinc ℓ r hr hij

theorem transfer_function_clique (C : TransferContext F Y Y₀ S)
    (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (hinc : IncreasingTripleMaps F C.target.support) (f : M → M)
    (hf : ∀ v ∈ S, ValueTransfer F C.baseline Y₀ C.target.support A.forward v (f v)) :
    TripleImageClique F C.target.support (f '' S) := by
  have hmono := C.transfer_function_strictMono A hrange hinc f hf
  intro U
  obtain ⟨x, hx, hfx⟩ := U.first_mem
  obtain ⟨y, hy, hfy⟩ := U.middle_mem
  obtain ⟨z, hz, hfz⟩ := U.last_mem
  have hxy : x < y := (hmono.lt_iff_lt hx hy).mp
    (by simpa only [hfx, hfy] using U.first_lt_middle)
  have hyz : y < z := (hmono.lt_iff_lt hy hz).mp
    (by simpa only [hfy, hfz] using U.middle_lt_last)
  let V : TripleIn S := ⟨x, y, z, hxy, hyz, hx, hy, hz⟩
  obtain ⟨ℓ, r, hr, hF⟩ := C.transfer_function_triple A hrange f hf V
  refine ⟨ℓ, r, hr, fun c ↦ ?_⟩
  rw [hF c]
  fin_cases c
  · exact hfx
  · exact hfy
  · exact hfz

end Pigeonhole_Principle.Thinning.TransferContext
