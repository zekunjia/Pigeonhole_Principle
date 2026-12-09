module

public import Pigeonhole_Principle.BinaryStringElementaryTransfer
public import Pigeonhole_Principle.UniversalCertificateDefinition
public import Pigeonhole_Principle.OracleEmptyInterpretation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

namespace Certificate

noncomputable def emptyMatrix : UniformBoundedPredicate.{u} 5 :=
  ((UniformBoundedPredicate.of_formula OracleProgram.rejectionFormula.{u}.eraseSets
    OracleProgram.rejectionFormula_delta0.eraseSets).comp refutedInputs).not

noncomputable def emptyFormula : FOFormula 4 := emptyMatrix.{u}.formula.all

theorem emptyFormula_pi1 : emptyFormula.{u}.IsPi 1 :=
  (L2Formula.IsPi.of_isSigma0 emptyMatrix.delta0).all

variable {M : Type u} [ExpArith M]

theorem emptyMatrix_iff (hI0 : ModelsISigma 0 M ∅) (v : Fin 5 → M) :
    FOHolds emptyMatrix.{u}.formula v ↔
      ¬ Refuted OracleProgram.rejectionFormula ∅ (v 0) (v 1) (v 2) (v 3) (v 4) := by
  rw [emptyMatrix.holds_iff hI0, emptyMatrix, UniformBoundedPredicate.eval_not,
    UniformBoundedPredicate.eval_comp, eval_refutedInputs]
  change (¬ FOHolds OracleProgram.rejectionFormula.{u}.eraseSets _) ↔ _
  rw [L2Formula.holds_eraseSets]
  apply not_congr
  apply OracleProgram.rejectionFormula.{u}.holds_congr
  · intro j
    fin_cases j <;> rfl
  · intro j
    fin_cases j
    rfl

theorem emptyFormula_iff (hI0 : ModelsISigma 0 M ∅) (v : Fin 4 → M) :
    FOHolds emptyFormula.{u} v ↔ Randomness.Cert (v 0) ∅ (v 1) (v 2) (v 3) := by
  change (∀ x : M, FOHolds emptyMatrix.formula (Fin.snoc v x)) ↔ _
  exact forall_congr' fun x ↦ emptyMatrix_iff hI0 (Fin.snoc v x)

def AnyCertifiedPrefix (e i σ : M) : Prop :=
  ∃ l ≤ length σ, ∃ w : M, Randomness.Cert e ∅ i (restrict σ l) w

noncomputable def anyPrefixMatrix : UniformBoundedPredicate.{u} 6 :=
  (UniformBoundedPredicate.le (.var 3) (BinaryString.Uniform.length (.var 2))).and
    (emptyMatrix.comp ![.var 0, .var 1,
      BinaryString.Uniform.restrict (.var 2) (.var 3), .var 4, .var 5])

noncomputable def anyPrefixFormula : FOFormula 3 := anyPrefixMatrix.{u}.formula.all.ex.ex

theorem anyPrefixFormula_sigma2 : anyPrefixFormula.{u}.IsSigma 2 :=
  .ex (.ex_all_isSigma0 anyPrefixMatrix.delta0)

theorem anyPrefixMatrix_iff (hI0 : ModelsISigma 0 M ∅) (v : Fin 6 → M) :
    FOHolds anyPrefixMatrix.{u}.formula v ↔ v 3 ≤ length (v 2) ∧
      ¬ Refuted OracleProgram.rejectionFormula ∅ (v 0) (v 1)
        (restrict (v 2) (v 3)) (v 4) (v 5) := by
  rw [anyPrefixMatrix.holds_iff hI0, anyPrefixMatrix,
    UniformBoundedPredicate.eval_and, UniformBoundedPredicate.eval_le,
    UniformBoundedFunction.eval_var, BinaryString.Uniform.eval_length,
    UniformBoundedFunction.eval_var, UniformBoundedPredicate.eval_comp]
  apply and_congr_right
  intro _
  rw [← emptyMatrix.holds_iff hI0, emptyMatrix_iff hI0]
  rfl

theorem anyPrefixFormula_iff (hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M) :
    FOHolds anyPrefixFormula.{u} v ↔ AnyCertifiedPrefix (v 0) (v 1) (v 2) := by
  simp only [anyPrefixFormula, FOHolds, L2Formula.holds_ex, L2Formula.holds_all]
  change (∃ l w : M, ∀ x : M,
    FOHolds anyPrefixMatrix.formula (Fin.snoc (Fin.snoc (Fin.snoc v l) w) x)) ↔ _
  have heq (l w x : M) :
      FOHolds anyPrefixMatrix.formula (Fin.snoc (Fin.snoc (Fin.snoc v l) w) x) ↔
        l ≤ length (v 2) ∧ ¬ Refuted OracleProgram.rejectionFormula ∅ (v 0) (v 1)
          (restrict (v 2) l) w x := anyPrefixMatrix_iff hI0 _
  simp_rw [heq]
  constructor
  · rintro ⟨l, w, hh⟩
    exact ⟨l, (hh 0).1, w, fun x ↦ (hh x).2⟩
  · rintro ⟨l, hl, w, hc⟩
    exact ⟨l, w, fun x ↦ ⟨hl, hc x⟩⟩

end Certificate

namespace IsSigmaElementary

variable {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}
    (he : IsSigmaElementary 2 e) (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)

include he hM0 hN0

theorem map_universalIndex :
    e (Certificate.universalIndex.{u}.eval (M := M) Fin.elim0) =
      Certificate.universalIndex.{u}.eval (M := N) Fin.elim0 := by
  have hh := he.map_uniformBoundedFunction hM0 hN0 Certificate.universalIndex Fin.elim0
  have hv : e ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := by ext j; exact j.elim0
  rwa [hv] at hh

theorem emptyCertificate_iff (p i σ w : M) :
    Randomness.Cert p ∅ i σ w ↔ Randomness.Cert (e p) ∅ (e i) (e σ) (e w) :=
  (Certificate.emptyFormula_iff hM0 ![p, i, σ, w]).symm.trans
    ((he.pi_of_le (by decide : 1 ≤ 2) Certificate.emptyFormula_pi1 ![p, i, σ, w]).trans
      (Certificate.emptyFormula_iff hN0 (e ∘ ![p, i, σ, w])))

theorem universalCertificate_iff (i σ w : M) :
    Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅ i σ w ↔
      Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅ (e i) (e σ) (e w) := by
  rw [← he.map_universalIndex hM0 hN0]
  exact he.emptyCertificate_iff hM0 hN0 _ i σ w

theorem anyCertifiedPrefix_iff (p i σ : M) :
    Certificate.AnyCertifiedPrefix p i σ ↔
      Certificate.AnyCertifiedPrefix (e p) (e i) (e σ) :=
  (Certificate.anyPrefixFormula_iff hM0 ![p, i, σ]).symm.trans
    ((he.sigma Certificate.anyPrefixFormula_sigma2 ![p, i, σ]).trans
      (Certificate.anyPrefixFormula_iff hN0 (e ∘ ![p, i, σ])))

theorem universalPrefixSafety (i σ : M)
    (hsafe : ∀ l ≤ length σ, ∀ w : M,
      ¬ Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅ i (restrict σ l) w) :
    ∀ l ≤ length (e σ), ∀ w : N,
      ¬ Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅ (e i) (restrict (e σ) l) w := by
  intro l hl w hc
  have hh : Certificate.AnyCertifiedPrefix
      (e (Certificate.universalIndex.eval Fin.elim0)) (e i) (e σ) := by
    rw [he.map_universalIndex hM0 hN0]
    exact ⟨l, hl, w, hc⟩
  obtain ⟨a, ha, z, hz⟩ := (he.anyCertifiedPrefix_iff hM0 hN0 _ i σ).mpr hh
  exact hsafe a ha z hz

end IsSigmaElementary

end Pigeonhole_Principle
