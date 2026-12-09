module

public import Pigeonhole_Principle.ComparisonColoring
public import Pigeonhole_Principle.ComparisonFormulas
public import Pigeonhole_Principle.ComparisonSequenceCoding
public import Pigeonhole_Principle.FiniteRamseyScheme

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PartitionSystem

variable {n : ℕ} {M : Type u} [ExpArith M]
variable (P : PartitionSystem n M)

def HomogeneousSequence (K t a i : M) : Prop :=
  t < exp2 (K * a) ∧
    (∀ j < a, seqAt K t j < P.size) ∧
    (∀ j l : M, j < l → l < a → seqAt K t j < seqAt K t l) ∧
    ∀ j l : M, j < l → l < a →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size
        (seqAt K t j) (seqAt K t l) i

noncomputable def comparisonEntry (K t g i j : M) : M :=
  if i = 0 then seqAt K t j else seqAt K t (subM g j)

theorem rawColor_row_iff_ordered (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (K t g i : M) (hi : i < 2)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hinc : ∀ j l : M, j < l → l ≤ g → seqAt K t j < seqAt K t l) :
    (∀ j l : M, j < l → l ≤ g →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size
        (seqAt K t j) (seqAt K t l) i) ↔
    (∀ j l : M, j < l → l ≤ g →
      P.Compare hI (comparisonEntry K t g i j) (comparisonEntry K t g i l)) := by
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl
  · simp only [comparisonEntry, ite_true]
    constructor <;> intro h j l hjl hlg
    · exact (P.rawColor_zero_iff hI hT (hinc j l hjl hlg) (hbound l hlg)).mp
        (h j l hjl hlg)
    · exact (P.rawColor_zero_iff hI hT (hinc j l hjl hlg) (hbound l hlg)).mpr
        (h j l hjl hlg)
  · simp only [comparisonEntry, one_ne_zero, ite_false]
    constructor
    · intro h j l hjl hlg
      have hrev := subM_strictAnti_on hjl hlg
      exact (P.rawColor_one_iff hI hT
        (hinc _ _ hrev (subM_le g j)) (hbound _ (subM_le g j))).mp
          (h _ _ hrev (subM_le g j))
    · intro h j l hjl hlg
      have hrev := subM_strictAnti_on hjl hlg
      have hcmp := h (subM g l) (subM g j) hrev (subM_le g j)
      rw [subM_subM_cancel hlg, subM_subM_cancel (hjl.le.trans hlg)] at hcmp
      exact (P.rawColor_one_iff hI hT (hinc j l hjl hlg) (hbound l hlg)).mpr hcmp

theorem homogeneousSequence_iff_ordered
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (K t g i : M) (hi : i < 2) :
    P.HomogeneousSequence K t (g + 1) i ↔
      t < exp2 (K * (g + 1)) ∧
      (∀ j ≤ g, seqAt K t j < P.size) ∧
      (∀ j l : M, j < l → l ≤ g → seqAt K t j < seqAt K t l) ∧
      ∀ j l : M, j < l → l ≤ g →
        P.Compare hI (comparisonEntry K t g i j) (comparisonEntry K t g i l) := by
  unfold HomogeneousSequence
  simp only [lt_add_one_iff]
  constructor
  · rintro ⟨ht, hb, hinc, hhom⟩
    exact ⟨ht, hb, hinc, (P.rawColor_row_iff_ordered hI hT K t g i hi hb hinc).mp hhom⟩
  · rintro ⟨ht, hb, hinc, hmono⟩
    exact ⟨ht, hb, hinc, (P.rawColor_row_iff_ordered hI hT K t g i hi hb hinc).mpr hmono⟩

theorem exists_ordered_sequence (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {K t g i : M} (hi : i < 2) (hhom : P.HomogeneousSequence K t (g + 1) i) :
    ∃ d < exp2 (P.size * (g + 1)),
      (∀ j ≤ g, seqAt P.size d j < P.size) ∧
      ∀ j l : M, j < l → l ≤ g →
        P.Compare hI (seqAt P.size d j) (seqAt P.size d l) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨_, hbound, _hinc, hmono⟩ :=
    (P.homogeneousSequence_iff_ordered hI hT K t g i hi).mp hhom
  by_cases hi0 : i = 0
  · have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K t (v 0)) :=
      Delta0Function.seq hI0 (.const K) (.const t) (.var 0)
    obtain ⟨d, hd, hdval⟩ := hf.exists_seq_code hI0 P.size (g + 1)
      (fun j hj ↦ lt_trans (hbound j (lt_add_one_iff.mp hj)) (lt_exp2 P.size))
    refine ⟨d, hd, ?_, ?_⟩
    · intro j hj
      rw [hdval j (lt_add_one_iff.mpr hj)]
      exact hbound j hj
    · intro j l hjl hlg
      rw [hdval j (lt_add_one_iff.mpr (hjl.le.trans hlg)),
        hdval l (lt_add_one_iff.mpr hlg)]
      simpa only [comparisonEntry, hi0, ite_true, Matrix.cons_val_zero] using hmono j l hjl hlg
  · obtain ⟨d, hd, hdval⟩ := exists_reversed_sequence hI0 P.size K t g hbound
    refine ⟨d, hd, ?_, ?_⟩
    · intro j hj
      rw [hdval j hj]
      exact hbound _ (subM_le g j)
    · intro j l hjl hlg
      rw [hdval j (hjl.le.trans hlg), hdval l hlg]
      simpa only [comparisonEntry, ite_eq_right hi0] using hmono j l hjl hlg

theorem comparisonFormula_coloring
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total) :
    PairFormulaColoring (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size) P.size := by
  intro x y hxy hy
  obtain ⟨i, hi, huniq⟩ := P.rawColor_total_unique hI hT hxy hy
  refine ⟨i, ⟨hi.1, ?_⟩, ?_⟩
  · exact (comparisonFormula_iff P.system.formula P.system.isPi M hI
      P.system.values P.size x y i).mpr hi.2
  · intro j hj
    exact huniq j ⟨hj.1,
      (comparisonFormula_iff P.system.formula P.system.isPi M hI
        P.system.values P.size x y j).mp hj.2⟩

theorem comparisonFormula_homogeneous_iff (hI : ModelsFirstOrderISigma n M)
    (a t i : M) :
    PairFormulaHomogeneousSequence (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size) a P.size t i ↔
      P.HomogeneousSequence P.size t a i := by
  unfold PairFormulaHomogeneousSequence HomogeneousSequence
  simp_rw [comparisonFormula_iff P.system.formula P.system.isPi M hI]

theorem comparisonFormula_trans
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y z i : M} (hxy : x < y) (hyz : y < z) (hz : z < P.size)
    (hcxy : FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) x) y) i))
    (hcyz : FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) y) z) i)) :
    FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) x) z) i) := by
  apply (comparisonFormula_iff P.system.formula P.system.isPi M hI
    P.system.values P.size x z i).mpr
  exact P.rawColor_trans hI hT hxy hyz hz
    ((comparisonFormula_iff P.system.formula P.system.isPi M hI
      P.system.values P.size x y i).mp hcxy)
    ((comparisonFormula_iff P.system.formula P.system.isPi M hI
      P.system.values P.size y z i).mp hcyz)

end PartitionSystem

end Pigeonhole_Principle
