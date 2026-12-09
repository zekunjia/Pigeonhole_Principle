module

public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.ComparisonHomogeneousSequences
public import Pigeonhole_Principle.ComparisonBoundArithmetic
public import Pigeonhole_Principle.SequenceConcentration
public import Pigeonhole_Principle.HalfConcentrationTotal
public import Pigeonhole_Principle.ConcentrationResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PartitionSystem

variable {n : ℕ} {M : Type u} [ExpArith M]
variable (P : PartitionSystem n M)

theorem no_ordered_sequence_of_concentrated
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.Concentrated)
    {b q : M} (hwidth : P.WidthAtMost (b + 1)) (hg : 0 < b + q)
    (c : ℕ) (hsize : b ≤ (c : M) * q) (K t : M)
    (hbound : ∀ j ≤ b + q, seqAt K t j < P.size)
    (hmono : ∀ j l : M, j < l → l ≤ b + q →
      P.Compare hI (seqAt K t j) (seqAt K t l)) : False := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hT : P.Total := hconc.total hI0
  let g : M := b + q
  have hinj := monotone_relation_injective (P.compare_irrefl hI) (seqAt K t) g hmono
  have hadj (j : M) (hj : j < g) : seqAt K t j ≠ seqAt K t (j + 1) :=
    (hmono j (j + 1) (ExpArith.lt_add_one j) (add_one_le_iff.mpr hj)).1
  have hmem (j : M) (hj : j < g) :
      P.system.Mem (unorderedPair (seqAt K t j) (seqAt K t (j + 1))) :=
    P.unorderedPair_mem (hbound j hj.le)
      (hbound (j + 1) (add_one_le_iff.mpr hj)) (hadj j hj)
  have hedge : Delta0Function (fun v : Fin 1 → M ↦
      unorderedPair (seqAt K t (v 0)) (seqAt K t (v 0 + 1))) :=
    Delta0Function.unorderedPair hI0
      (Delta0Function.seq hI0 (.const K) (.const t) (.var 0))
      (Delta0Function.seq hI0 (.const K) (.const t)
        ((Delta0Function.var 0).add (.const 1)))
  obtain ⟨e, _he, hes⟩ := hedge.exists_seq_code hI0 P.system.bound g
    (fun j hj ↦ lt_trans (hmem j hj).1 (lt_exp2 P.system.bound))
  have hemem (j : M) (hj : j < g) : P.system.Mem (seqAt P.system.bound e j) := by
    rw [hes j hj]
    exact hmem j hj
  have heinj : ∀ i < g, ∀ j < g,
      seqAt P.system.bound e i = seqAt P.system.bound e j → i = j := by
    intro i hi j hj heq
    rw [hes i hi, hes j hj] at heq
    exact adjacent_pairs_injective hI0 (seqAt K t) g hinj i hi j hj heq
  obtain ⟨B, D, R, _hD, _hR, hDs, _hRs, hpart, hsmall⟩ :=
    hconc.coded_sequence hI0 P.system.bound e g hg hemem heinj (c + 1) (Nat.zero_lt_succ c)
  obtain ⟨C, _hC, hCs, hcard⟩ := P.monotone_class_crossings hI hT B hwidth K t g hbound
    (fun j hj ↦ Or.inr
      (hmono j (j + 1) (ExpArith.lt_add_one j) (add_one_le_iff.mpr hj)))
  have hDC : cardMask g D = cardMask g C := by
    apply cardMask_congr hI0
    intro j hj
    apply bitM_eq_of_one_iff hI0
    rw [hDs j hj, hCs j hj, hes j hj, P.system.not_cutoff_iff]
    exact ⟨fun h ↦ ⟨hadj j hj, h⟩, And.right⟩
  have hDb : cardMask g D ≤ b := by
    rw [hDC]
    exact (add_le_add_iff_right 1).mp hcard
  have hsmall' : ((c : M) + 1) * cardMask g R < b + q := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsmall
  exact comparison_mass_contradiction hsize hDb hpart hsmall'

theorem no_homogeneous_of_concentrated
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) (K t i : M) (hi : i < 2) :
    ¬ P.HomogeneousSequence K t (b + ceilDivM b (c : M) + 1) i := by
  intro hhom
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hcm : (0 : M) < (c : M) := by
    simpa only [Nat.cast_zero] using ExpArith.natCast_strictMono hc
  obtain ⟨d, _hd, hbound, hmono⟩ :=
    P.exists_ordered_sequence hI (hconc.total hI0) hi hhom
  apply P.no_ordered_sequence_of_concentrated hI hconc hwidth
    (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hb) le_self_add) c
    (le_mul_ceilDivM hI0 hcm) P.size d hbound hmono

theorem no_homogeneous_two_mul_add_one
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (K t i : M) (hi : i < 2) :
    ¬ P.HomogeneousSequence K t (2 * b + 1) i := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  simpa only [Nat.cast_one, ceilDivM_one hI0, two_mul] using
    P.no_homogeneous_of_concentrated hI hconc hb hwidth 1 Nat.zero_lt_one K t i hi

theorem no_homogeneous_of_wphp
    (hI : ModelsFirstOrderISigma n M) (hW : ModelsWPHP (n + 1) M)
    (hT : P.Total) {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) (K t i : M) (hi : i < 2) :
    ¬ P.HomogeneousSequence K t (b + ceilDivM b (c : M) + 1) i :=
  P.no_homogeneous_of_concentrated hI
    ((wphp_iff_allTotalConcentrated hI).mp hW P.system hT) hb hwidth c hc K t i hi

theorem no_formula_homogeneous_of_concentrated
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.RowConcentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) (t i : M) (hi : i < 2) :
    ¬ PairFormulaHomogeneousSequence
      (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size)
      (b + ceilDivM b (c : M) + 1) P.size t i := by
  intro h
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact P.no_homogeneous_of_concentrated hI (hconc.concentrated hI0)
    hb hwidth c hc P.size t i hi
    ((P.comparisonFormula_homogeneous_iff hI _ _ _).mp h)

theorem no_formula_homogeneous_of_wphp
    (hI : ModelsFirstOrderISigma n M) (hW : ModelsWPHP (n + 1) M)
    (hT : P.Total) {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) (t i : M) (hi : i < 2) :
    ¬ PairFormulaHomogeneousSequence
      (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size)
      (b + ceilDivM b (c : M) + 1) P.size t i := by
  intro h
  exact P.no_homogeneous_of_wphp hI hW hT hb hwidth c hc P.size t i hi
    ((P.comparisonFormula_homogeneous_iff hI _ _ _).mp h)

end PartitionSystem

end Pigeonhole_Principle
