module

public import Pigeonhole_Principle.InjectiveCodedImages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem cardMask_le_of_definable_injection (hI0 : ModelsISigma 0 M ∅)
    (a A b D : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hbound : ∀ x < a, bitM A x = 1 → f x < b)
    (hmem : ∀ x < a, bitM A x = 1 → bitM D (f x) = 1)
    (hinj : ∀ x < a, bitM A x = 1 →
      ∀ y < a, bitM A y = 1 → f x = f y → x = y) :
    cardMask a A ≤ cardMask b D := by
  obtain ⟨c, _hc, hcs, hcinc⟩ := exists_coded_enumeration hI0 a A (cardMask a A) le_rfl
  have hcomp : Delta0Function (fun v : Fin 1 → M ↦ f (seqAt a c (v 0))) :=
    hf.comp ![(fun v : Fin 1 → M ↦ seqAt a c (v 0))]
      (by intro i; fin_cases i; exact Delta0Function.seq hI0 (.const a) (.const c) (.var 0))
  obtain ⟨q, _hq, hqs⟩ := hcomp.exists_seq_code hI0 b (cardMask a A) (fun i hi ↦
    lt_trans (hbound _ (hcs i hi).1 (hcs i hi).2.1) (lt_exp2 b))
  simp only [Matrix.cons_val_zero] at hqs
  apply coded_injective_length_le_cardMask hI0 b D b q (cardMask a A)
  · intro i hi
    rw [hqs i hi]
    exact hbound _ (hcs i hi).1 (hcs i hi).2.1
  · intro i hi
    rw [hqs i hi]
    exact hmem _ (hcs i hi).1 (hcs i hi).2.1
  · intro i hi j hj heq
    rw [hqs i hi, hqs j hj] at heq
    have hs := hinj _ (hcs i hi).1 (hcs i hi).2.1
      _ (hcs j hj).1 (hcs j hj).2.1 heq
    rcases lt_trichotomy i j with hlt | hij | hgt
    · exact (ne_of_lt (hcinc i j hlt hj) hs).elim
    · exact hij
    · exact (ne_of_lt (hcinc j i hgt hi) hs.symm).elim

end Pigeonhole_Principle
