module

public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.CodedPairProductDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_injective_image_mask (hI0 : ModelsISigma 0 M ∅)
    (a A b : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hbound : ∀ x < a, bitM A x = 1 → f x < b)
    (hinj : ∀ x < a, bitM A x = 1 →
      ∀ y < a, bitM A y = 1 → f x = f y → x = y) :
    ∃ D < exp2 b, cardMask b D = cardMask a A ∧
      ∀ z < b, bitM D z = 1 ↔ ∃ x < a, bitM A x = 1 ∧ f x = z := by
  have hP : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ x < a, bitM A x = 1 ∧ f x = v 0) := by
    have hbit : Delta0Definable (fun v : Fin 2 → M ↦ bitM A (v 1) = 1) :=
      (Delta0Function.bit hI0 (.const A) (.var 1)).eq (.const 1)
    have hval : Delta0Function (fun v : Fin 2 → M ↦ f (v 1)) := hf.reindex (fun _ ↦ 1)
    exact ((hbit.and (hval.eq (.var 0))).bounded_ex (.const a)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨D, hD, hDs⟩ := hP.exists_bitmask hI0 b
  exact ⟨D, hD, cardMask_definable_injective_image hI0 a A b D f hf hbound hinj hDs, hDs⟩

end Pigeonhole_Principle
