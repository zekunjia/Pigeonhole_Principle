module

public import Pigeonhole_Principle.RandomBlockPackages

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

universe u

noncomputable def outputGuard : UniformBoundedPredicate.{u} 11 :=
  UniformBoundedPredicate.eq (.unpairLeft (.var 8)) (.var 7)

noncomputable def leastPackageMatrixFormula : FOFormula 11 :=
  .and outputGuard.{u}.formula
    (.and (packageMatrix.{u}.formula.renameVars ![0, 1, 2, 3, 4, 5, 6, 8, 10])
      (.bdAllLt (.var 8) (.bdExLt (.var 9)
        (.not (packageMatrix.{u}.formula.renameVars ![0, 1, 2, 3, 4, 5, 6, 11, 12])))))

theorem leastPackageMatrixFormula_delta0 : leastPackageMatrixFormula.{u}.IsSigma0 :=
  .and outputGuard.delta0 (.and (packageMatrix.delta0.renameVars _)
    (.bdAllLt _ (.bdExLt _ (.not (packageMatrix.delta0.renameVars _)))))

def LeastPackageCheck {M : Type u} [ExpArith M]
    (p c S y K g x a q s v : M) : Prop :=
  mUnpair1 q = a ∧ PackageCheck p c S y K g x q v ∧
    ∀ q' < q, ∃ v' < s, ¬ PackageCheck p c S y K g x q' v'

variable {M : Type u} [ExpArith M]

theorem leastPackageMatrixFormula_iff (hI0 : ModelsISigma 0 M ∅) (e : Fin 11 → M) :
    FOHolds leastPackageMatrixFormula.{u} e ↔
      LeastPackageCheck (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
        (e 6) (e 7) (e 8) (e 9) (e 10) := by
  have hp (z : Fin 9 → M) : FOHolds packageMatrix.{u}.formula z ↔
      PackageCheck (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) :=
    (packageMatrix.holds_iff hI0 z).trans (packageMatrix_eval z)
  have ho : FOHolds outputGuard.{u}.formula e ↔ mUnpair1 (e 8) = e 7 := by
    rw [outputGuard.holds_iff hI0]
    rfl
  simp only [leastPackageMatrixFormula, FOHolds, L2Formula.holds_and,
    L2Formula.holds_renameVars, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    L2Formula.holds_not, L2Term.eval_var]
  change (FOHolds outputGuard.formula e ∧
    FOHolds packageMatrix.formula (e ∘ ![0, 1, 2, 3, 4, 5, 6, 8, 10]) ∧
    ∀ q' < e 8, ∃ v' < e 9,
      ¬ FOHolds packageMatrix.formula
        (Fin.snoc (Fin.snoc e q') v' ∘ ![0, 1, 2, 3, 4, 5, 6, 11, 12])) ↔ _
  rw [ho, hp]
  simp_rw [hp]
  rfl

noncomputable def leastPackageFormula : FOFormula 8 :=
  leastPackageMatrixFormula.{u}.all.ex.ex

theorem leastPackageFormula_sigma2 : leastPackageFormula.{u}.IsSigma 2 :=
  .ex (.ex_all_isSigma0 leastPackageMatrixFormula_delta0)

theorem leastPackageFormula_iff (hI0 : ModelsISigma 0 M ∅) (e : Fin 8 → M) :
    FOHolds leastPackageFormula.{u} e ↔
      ∃ q s, ∀ v, LeastPackageCheck (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
        (e 6) (e 7) q s v := by
  simp only [leastPackageFormula, FOHolds, L2Formula.holds_ex, L2Formula.holds_all]
  apply exists_congr
  intro q
  apply exists_congr
  intro s
  apply forall_congr'
  intro v
  exact leastPackageMatrixFormula_iff hI0 _

theorem leastPackage_iff_check (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K g x a : M) :
    LeastPackage p c S y K g x a ↔
      ∃ q s, ∀ v, LeastPackageCheck p c S y K g x a q s v := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  constructor
  · rintro ⟨q, hq, hqa⟩
    have hRef : Delta0Definable (fun z : Fin 2 → M ↦
        ¬ PackageCheck p c S y K g x (z 0) (z 1)) :=
      ((packageCheck_delta0 hI0).comp
        ![fun _ ↦ p, fun _ ↦ c, fun _ ↦ S, fun _ ↦ y, fun _ ↦ K, fun _ ↦ g,
          fun _ ↦ x, fun z : Fin 2 → M ↦ z 0, fun z ↦ z 1]
        (by intro j; fin_cases j
            · exact .const p
            · exact .const c
            · exact .const S
            · exact .const y
            · exact .const K
            · exact .const g
            · exact .const x
            · exact .var 0
            · exact .var 1)).not
    obtain ⟨s, hs⟩ := OracleSigmaDefinable.uniformBound
      (OracleArithDefinable.of_delta0 (OracleDelta0Definable.of_delta0 hRef) :
        OracleSigmaDefinable 1 (∅ : Set M) _)
      (oracleISigma_empty_of_firstOrder hI) q (fun q' hq' ↦
        not_forall.mp (hq.2 q' hq'))
    exact ⟨q, s, fun v ↦ ⟨hqa, hq.1 v, fun q' hq' ↦ hs q' hq'⟩⟩
  · rintro ⟨q, s, h⟩
    refine ⟨q, ⟨fun v ↦ (h v).2.1, fun q' hq' hh ↦ ?_⟩, (h 0).1⟩
    obtain ⟨v', _hv', hnot⟩ := (h 0).2.2 q' hq'
    exact hnot (hh v')

theorem leastPackageFormula_iff_leastPackage (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K g x a : M) :
    FOHolds leastPackageFormula.{u} ![p, c, S, y, K, g, x, a] ↔
      LeastPackage p c S y K g x a := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact (leastPackageFormula_iff hI0 _).trans (leastPackage_iff_check hI p c S y K g x a).symm

theorem exists_leastPackage_compiler :
    ∃ C : UniformBoundedFunction.{u} 6,
      ∀ {M : Type u} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (p c S y K g x a : M),
        LeastPackage p c S y K g x a ↔
          Randomness.UniversalGraph x a (C.eval ![p, c, S, y, K, g]) := by
  obtain ⟨C, hC⟩ := Randomness.exists_universalGraph_compiler.{u}
    leastPackageFormula leastPackageFormula_sigma2
  refine ⟨C, ?_⟩
  intro M _ hI p c S y K g x a
  have he : Fin.snoc (Fin.snoc ![p, c, S, y, K, g] x) a =
      ![p, c, S, y, K, g, x, a] := by
    ext j
    fin_cases j <;> rfl
  have hc := hC hI ![p, c, S, y, K, g] x a
  rw [he, leastPackageFormula_iff_leastPackage hI] at hc
  exact hc

noncomputable def leastPackageCompiler : UniformBoundedFunction.{u} 6 :=
  exists_leastPackage_compiler.choose

theorem leastPackageCompiler_spec (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K g x a : M) :
    LeastPackage p c S y K g x a ↔
      Randomness.UniversalGraph x a (leastPackageCompiler.{u}.eval ![p, c, S, y, K, g]) :=
  exists_leastPackage_compiler.choose_spec hI p c S y K g x a

theorem leastPackageCompiler_primrec : Primrec (leastPackageCompiler.{0}.eval (M := ℕ)) :=
  leastPackageCompiler.primrec_eval

end Pigeonhole_Principle.RandomBlock
