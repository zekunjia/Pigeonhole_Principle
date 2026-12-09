module

public import Pigeonhole_Principle.UniformBinaryStrings
public import Pigeonhole_Principle.UniversalCertificateUniversality
public import Pigeonhole_Principle.RandomnessTestEquivalence
public import Pigeonhole_Principle.RandomnessSchemes

@[expose] public section

namespace Pigeonhole_Principle.Randomness.SentenceMatrix

open ExpArith BinaryString

universe u

noncomputable def prefixSetPredicate : UniformOraclePredicate.{u} 1 :=
  let bitOne : UniformOraclePredicate.{u} 2 := .arithmetic
    (.eq (BinaryString.Uniform.bit (.var 0) (.var 1)) (.const 1))
  let mem : UniformOraclePredicate.{u} 2 := .oracleMem (.var 1)
  (UniformOraclePredicate.arithmetic (BinaryString.Uniform.valid (.var 0))).and
    (((bitOne.imp mem).and (mem.imp bitOne)).allBound (BinaryString.Uniform.length (.var 0)))

theorem eval_prefixSetPredicate {M : Type u} [ExpArith M] (Y : Set M) (v : Fin 1 → M) :
    prefixSetPredicate.eval Y v ↔ PrefixSet (v 0) Y := by
  simp only [prefixSetPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_arithmetic, BinaryString.Uniform.eval_valid,
    UniformBoundedFunction.eval_var, UniformOraclePredicate.eval_allBound,
    BinaryString.Uniform.eval_length, UniformOraclePredicate.eval_imp,
    UniformBoundedPredicate.eval_eq, BinaryString.Uniform.eval_bit,
    UniformBoundedFunction.eval_const, Nat.cast_one, UniformOraclePredicate.eval_oracleMem]
  change (Valid (v 0) ∧ ∀ x < length (v 0),
    (bit (v 0) x = 1 → x ∈ Y) ∧ (x ∈ Y → bit (v 0) x = 1)) ↔ _
  simp only [PrefixSet, ← iff_iff_implies_and_implies]

noncomputable def universalRefuted : UniformOraclePredicate.{u} 4 :=
  Certificate.refutedPredicate.comp
    ![Certificate.universalIndex.comp Fin.elim0, .var 0, .var 1, .var 2, .var 3]

theorem eval_universalRefuted {M : Type u} [ExpArith M] (Z : Set M) (v : Fin 4 → M) :
    universalRefuted.eval Z v ↔ Certificate.Refuted OracleProgram.rejectionFormula.{u} Z
      (Certificate.universalIndex.eval Fin.elim0) (v 0) (v 1) (v 2) (v 3) := by
  rw [universalRefuted, UniformOraclePredicate.eval_comp, Certificate.eval_refutedPredicate]
  have hzero : (fun j : Fin 0 ↦ (Fin.elim0 j : UniformBoundedFunction.{u} 4).eval v) =
      (Fin.elim0 : Fin 0 → M) := funext fun j ↦ Fin.elim0 j
  change Certificate.Refuted OracleProgram.rejectionFormula.{u} Z
    ((Certificate.universalIndex.comp Fin.elim0).eval v) (v 0) (v 1) (v 2) (v 3) ↔ _
  rw [UniformBoundedFunction.eval_comp, hzero]

noncomputable def certificateFormula : L2Formula 3 2 :=
  universalRefuted.{u}.formula.not.all.mapParams (fun _ : Fin 1 ↦ (0 : Fin 2))

noncomputable def prefixFormula : L2Formula 3 2 :=
  (prefixSetPredicate.{u}.formula.renameVars (fun _ : Fin 1 ↦ (1 : Fin 3))).mapParams
    (fun _ : Fin 1 ↦ (1 : Fin 2))

noncomputable def componentFormula : L2Formula 1 2 :=
  (prefixFormula.{u}.and certificateFormula.{u}).ex.ex

noncomputable def randomFormula : L2Formula 0 2 := componentFormula.{u}.not.ex

variable {M : Type u} [ExpArith M] {Z : Set M}

theorem holds_certificateFormula (hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M) (S : Fin 2 → Set M) :
    certificateFormula.{u}.Holds v S ↔
      Cert (Certificate.universalIndex.eval Fin.elim0) (S 0) (v 0) (v 1) (v 2) := by
  rw [certificateFormula, L2Formula.holds_mapParams]
  have hs : S ∘ (fun _ : Fin 1 ↦ (0 : Fin 2)) = ![S 0] := by ext i; fin_cases i; rfl
  rw [hs]
  change (∀ x : M, ¬ OracleHolds universalRefuted.{u}.formula (Fin.snoc v x) (S 0)) ↔
    (∀ x : M, ¬ Certificate.Refuted OracleProgram.rejectionFormula.{u} (S 0)
      (Certificate.universalIndex.eval Fin.elim0) (v 0) (v 1) (v 2) x)
  apply forall_congr'
  intro x
  apply not_congr
  exact (universalRefuted.holds_iff hI0 (S 0) (Fin.snoc v x)).trans
    (eval_universalRefuted (S 0) (Fin.snoc v x))

theorem holds_prefixFormula (hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M) (S : Fin 2 → Set M) :
    prefixFormula.{u}.Holds v S ↔ PrefixSet (v 1) (S 1) := by
  rw [prefixFormula, L2Formula.holds_mapParams, L2Formula.holds_renameVars]
  have hs : S ∘ (fun _ : Fin 1 ↦ (1 : Fin 2)) = ![S 1] := by ext i; fin_cases i; rfl
  rw [hs]
  change OracleHolds prefixSetPredicate.formula _ (S 1) ↔ _
  rw [prefixSetPredicate.holds_iff hI0, eval_prefixSetPredicate]
  rfl

theorem holds_componentFormula (hI0 : ModelsISigma 0 M ∅) (v : Fin 1 → M) (S : Fin 2 → Set M) :
    componentFormula.{u}.Holds v S ↔
      Component (Certificate.universalIndex.eval Fin.elim0) (S 0) (v 0) (S 1) := by
  simp only [componentFormula, L2Formula.holds_ex, L2Formula.holds_and,
    holds_prefixFormula hI0, holds_certificateFormula hI0]
  rfl

theorem holds_randomFormula (hI0 : ModelsISigma 0 M ∅) (S : Fin 2 → Set M) :
    randomFormula.{u}.Holds (Fin.elim0 : Fin 0 → M) S ↔
      ∃ i : M, ¬ Component (Certificate.universalIndex.eval Fin.elim0) (S 0) i (S 1) := by
  simp only [randomFormula, L2Formula.holds_ex, L2Formula.holds_not,
    holds_componentFormula hI0]
  rfl

theorem randomFormula_iff_rand (hI : ModelsOracleISigma 1 M Z) (Y : Set M) :
    randomFormula.{u}.Holds (Fin.elim0 : Fin 0 → M) ![Z, Y] ↔ Rand Y Z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  rw [holds_randomFormula hI0]
  exact (rand_iff_avoidUniversal Z hI Y).symm

theorem randomFormula_iff_sourceRandom {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    {Z Y : Set M} (hZ : Z ∈ 𝒮) (hY : Y ∈ 𝒮) :
    randomFormula.{u}.Holds (Fin.elim0 : Fin 0 → M) ![Z, Y] ↔ SourceRandom Y Z :=
  (randomFormula_iff_rand (oracleISigma_of_rca0 hR hZ) Y).trans
    (rand_iff_sourceRandom (oracleISigma_of_rca0 hR hZ) (amenable_of_rca0 hR hY))

end Pigeonhole_Principle.Randomness.SentenceMatrix
