module

public import Pigeonhole_Principle.WeightAveraging
public import Pigeonhole_Principle.ComparisonSystemAdjacentCardinality
public import Pigeonhole_Principle.DefinableCardinality

@[expose] public section

namespace Pigeonhole_Principle.ComparisonConcentration

open ExpArith

variable {M : Type*} [ExpArith M]

theorem masked_bit_sum (hI0 : ModelsISigma 0 M ∅) (B D : M) (J : M → M)
    (R : InternalSumFamily B (fun v : Fin 2 → M ↦ bitM D (v 1) * bitM (J (v 0)) (v 1)))
    (i E : M)
    (hE : ∀ p < B, bitM E p = 1 ↔ bitM D p = 1 ∧ bitM (J i) p = 1) :
    R.sum ![i, B] = cardMask B E := by
  apply IsInternalSum.congr hI0 (F := fun t ↦ R.sum ![i, t])
    (G := fun t ↦ cardMask t E) (R.definable.binary_comp (.const i) (.var 0))
    (.card hI0 (.var 0) (.const E)) (R.spec_binary i)
    (IsInternalSum.card hI0 B E) ?_ B le_rfl
  intro p hp
  change bitM D p * bitM (J i) p = bitM E p
  have he := hE p hp
  rcases bitM_eq_zero_or_one hI0 D p with hd | hd <;>
    rcases bitM_eq_zero_or_one hI0 (J i) p with hj | hj <;>
    rcases bitM_eq_zero_or_one hI0 E p with heq | heq <;> simp_all
  exact ((hE p hp).mpr ⟨hd, hj⟩).symm

theorem enumeration_at_rank (hI0 : ModelsISigma 0 M ∅) (B A c : M)
    (hentry : ∀ i < cardMask B A, seqAt B c i < B ∧
      bitM A (seqAt B c i) = 1 ∧ cardMask (seqAt B c i) A = i)
    (p : M) (hp : p < B) (hAp : bitM A p = 1) :
    seqAt B c (cardMask p A) = p := by
  obtain ⟨i, hi, hip⟩ := coded_enumeration_covers hI0 B A c hentry p hp hAp
  have hr : cardMask p A = i := by rw [← hip]; exact (hentry i hi).2.2
  rw [hr, hip]

theorem rank_injective_on_mask (hI0 : ModelsISigma 0 M ∅) (A : M)
    {p q : M} (hp : bitM A p = 1) (hq : bitM A q = 1)
    (heq : cardMask p A = cardMask q A) : p = q := by
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · have hlt := cardMask_lt_of_bit hI0 hpq hp
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hpq
  · have hlt := cardMask_lt_of_bit hI0 hqp hq
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim

end Pigeonhole_Principle.ComparisonConcentration
