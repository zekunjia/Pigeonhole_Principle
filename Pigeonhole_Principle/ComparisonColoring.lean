module

public import Pigeonhole_Principle.PartitionComparisonOrder

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace PartitionSystem

variable {n : ℕ} {M : Type*} [ExpArith M]
variable (P : PartitionSystem n M)

theorem rawColor_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hxy : x < y) (hy : y < P.size) (i : M) :
    ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i ↔
      (i = 0 ∧ P.Compare hI x y) ∨ (i = 1 ∧ P.Compare hI y x) := by
  have hx := lt_trans hxy hy
  have hp := unorderedPair_of_le hxy.le
  constructor
  · rintro ⟨_, _, z, hz, hzmin, hi⟩
    have hleast : IsLeastRelWitness P.system.Rel (unorderedPair x y) z := by
      rw [hp]
      exact ⟨hz, hzmin⟩
    have hs := P.split_eq_of_least hI hleast
    rcases hi with ⟨hi, hlam⟩ | ⟨hi, hlam⟩
    · refine Or.inl ⟨hi, hxy.ne, ?_⟩
      change P.classMin hI (P.split hI x y) x < P.classMin hI (P.split hI x y) y
      rw [hs]
      exact (P.lambda_iff hI (z + 1) hx hy).mp hlam
    · refine Or.inr ⟨hi, Ne.symm hxy.ne, ?_⟩
      change P.classMin hI (P.split hI y x) y < P.classMin hI (P.split hI y x) x
      rw [P.split_symm hI y x, hs]
      exact (P.lambda_iff hI (z + 1) hy hx).mp hlam
  · intro hi
    obtain ⟨z, hz⟩ := exists_leastRelWitness hI P.system.pi_relation
      (unorderedPair x y) (P.exists_pair_witness hT hx hy hxy.ne)
    have hs := P.split_eq_of_least hI hz
    have hz' : IsLeastRelWitness P.system.Rel (mPair x y) z := hp ▸ hz
    refine ⟨hxy, hy, z, hz'.1, hz'.2, ?_⟩
    rcases hi with ⟨hi, hc⟩ | ⟨hi, hc⟩
    · refine Or.inl ⟨hi, (P.lambda_iff hI (z + 1) hx hy).mpr ?_⟩
      simpa only [hs] using hc.2
    · refine Or.inr ⟨hi, (P.lambda_iff hI (z + 1) hy hx).mpr ?_⟩
      simpa only [P.split_symm hI y x, hs] using hc.2

theorem rawColor_zero_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hxy : x < y) (hy : y < P.size) :
    ComparisonFormula.RawColor P.system.formula P.system.values P.size x y 0 ↔
      P.Compare hI x y := by
  simpa only [zero_ne_one, false_and, or_false, true_and] using
    P.rawColor_iff hI hT hxy hy 0

theorem rawColor_one_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hxy : x < y) (hy : y < P.size) :
    ComparisonFormula.RawColor P.system.formula P.system.values P.size x y 1 ↔
      P.Compare hI y x := by
  simpa only [one_ne_zero, false_and, false_or, true_and] using
    P.rawColor_iff hI hT hxy hy 1

theorem rawColor_total_unique (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hxy : x < y) (hy : y < P.size) :
    ∃! i : M, i < 2 ∧
      ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i := by
  have hx := lt_trans hxy hy
  rcases P.compare_of_ne hI hT hx hy hxy.ne with hc | hc
  · refine ⟨0, ⟨ExpArith.two_pos, (P.rawColor_zero_iff hI hT hxy hy).mpr hc⟩, ?_⟩
    intro j hj
    rcases (P.rawColor_iff hI hT hxy hy j).mp hj.2 with ⟨hj, _⟩ | ⟨_, hj⟩
    · exact hj
    · exact (P.compare_asymm hI hT hx hy hc hj).elim
  · refine ⟨1, ⟨one_lt_two, (P.rawColor_one_iff hI hT hxy hy).mpr hc⟩, ?_⟩
    intro j hj
    rcases (P.rawColor_iff hI hT hxy hy j).mp hj.2 with ⟨_, hj⟩ | ⟨hj, _⟩
    · exact (P.compare_asymm hI hT hy hx hc hj).elim
    · exact hj

theorem rawColor_trans (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y z i : M} (hxy : x < y) (hyz : y < z) (hz : z < P.size)
    (hcxy : ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i)
    (hcyz : ComparisonFormula.RawColor P.system.formula P.system.values P.size y z i) :
    ComparisonFormula.RawColor P.system.formula P.system.values P.size x z i := by
  have hy := lt_trans hyz hz
  have hx := lt_trans hxy hy
  rcases (P.rawColor_iff hI hT hxy hy i).mp hcxy with ⟨rfl, hxy'⟩ | ⟨rfl, hyx'⟩
  · have hyz' := (P.rawColor_zero_iff hI hT hyz hz).mp hcyz
    exact (P.rawColor_zero_iff hI hT (hxy.trans hyz) hz).mpr
      (P.compare_trans hI hT hx hy hz hxy' hyz')
  · have hzy' := (P.rawColor_one_iff hI hT hyz hz).mp hcyz
    exact (P.rawColor_one_iff hI hT (hxy.trans hyz) hz).mpr
      (P.compare_trans hI hT hz hy hx hzy' hyx')

theorem rawColor_row_zero_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (t : M → M) (a : M) (hbound : ∀ j < a, t j < P.size)
    (hinc : ∀ j k : M, j < k → k < a → t j < t k) :
    (∀ j k : M, j < k → k < a →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size (t j) (t k) 0) ↔
    (∀ j k : M, j < k → k < a → P.Compare hI (t j) (t k)) := by
  constructor <;> intro h j k hjk hk
  · exact (P.rawColor_zero_iff hI hT (hinc j k hjk hk) (hbound k hk)).mp (h j k hjk hk)
  · exact (P.rawColor_zero_iff hI hT (hinc j k hjk hk) (hbound k hk)).mpr (h j k hjk hk)

theorem rawColor_row_one_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (t : M → M) (a : M) (hbound : ∀ j < a, t j < P.size)
    (hinc : ∀ j k : M, j < k → k < a → t j < t k) :
    (∀ j k : M, j < k → k < a →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size (t j) (t k) 1) ↔
    (∀ j k : M, j < k → k < a → P.Compare hI (t k) (t j)) := by
  constructor <;> intro h j k hjk hk
  · exact (P.rawColor_one_iff hI hT (hinc j k hjk hk) (hbound k hk)).mp (h j k hjk hk)
  · exact (P.rawColor_one_iff hI hT (hinc j k hjk hk) (hbound k hk)).mpr (h j k hjk hk)

end PartitionSystem

end Pigeonhole_Principle
