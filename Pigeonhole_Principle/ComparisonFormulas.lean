module

public import Pigeonhole_Principle.ComparisonLambdaFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace ComparisonFormula

theorem exists_colorFormula {n p m : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (σ : Fin p → L2Term m) (ts tx ty ti : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (v : Fin m → M),
        FOHolds ψ v ↔ RawColor ρ (fun j ↦ (σ j).eval v)
          (ts.eval v) (tx.eval v) (ty.eval v) (ti.eval v) := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_pairMatrix.{u} ρ hρ
    (fun j ↦ (σ j).lift) tx.lift ty.lift (.var (Fin.last m))
  obtain ⟨χw, hχw, hχwiff⟩ := exists_pairMatrix.{u} ρ hρ
    (fun j ↦ (σ j).lift.lift) tx.lift.lift ty.lift.lift (.var (Fin.last (m + 1)))
  obtain ⟨χw', hχw', hχw'iff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hχw
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isSigma_boundedAll_lt.{u}
    (.var (Fin.last m)) hχw'
  obtain ⟨lam0, hlam0, hlam0iff⟩ := exists_lambdaFormula.{u} ρ hρ
    (fun j ↦ (σ j).lift) ts.lift tx.lift ty.lift (.add (.var (Fin.last m)) .one)
  obtain ⟨lam1, hlam1, hlam1iff⟩ := exists_lambdaFormula.{u} ρ hρ
    (fun j ↦ (σ j).lift) ts.lift ty.lift tx.lift (.add (.var (Fin.last m)) .one)
  obtain ⟨κ₀, hκ₀, hκ₀iff⟩ := exists_isSigma_and_sigma0.{u} hlam0
    (.eq ti.lift .zero) (.eq _ _)
  obtain ⟨κ₁, hκ₁, hκ₁iff⟩ := exists_isSigma_and_sigma0.{u} hlam1
    (.eq ti.lift .one) (.eq _ _)
  obtain ⟨κ, hκ, hκiff⟩ := exists_isSigma_or.{u} hκ₀ hκ₁
  obtain ⟨δ, hδ, hδiff⟩ := exists_isSigma_and.{u}
    (L2Formula.IsSigma.of_isPi hχ) (isSigma_mono (Nat.le_succ n) hη)
  obtain ⟨ε, hε, hεiff⟩ := exists_isSigma_and.{u} hδ hκ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isSigma_and_sigma0.{u} hε.ex
    (.and (.lt tx ty) (.lt ty ts)) (.and (.lt _ _) (.lt _ _))
  refine ⟨ψ, hψ, fun M _ hI v ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change ψ.Holds v (emptySetAssignment M) ↔ _
  rw [hψiff M, L2Formula.holds_ex]
  simp_rw [hεiff M, hδiff M, hκiff M, hκ₀iff M, hκ₁iff M]
  simp only [L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_eq,
    L2Term.eval_lift, L2Term.eval_zero, L2Term.eval_one]
  change ((∃ z : M, (FOHolds χ (Fin.snoc v z) ∧ FOHolds η (Fin.snoc v z)) ∧
    ((FOHolds lam0 (Fin.snoc v z) ∧ ti.eval v = 0) ∨
      (FOHolds lam1 (Fin.snoc v z) ∧ ti.eval v = 1))) ∧
    tx.eval v < ty.eval v ∧ ty.eval v < ts.eval v) ↔ _
  simp_rw [hχiff M hI0, hηiff M hI, hlam0iff M hI, hlam1iff M hI]
  simp_rw [hχw'iff M]
  simp only [L2Term.eval_lift, L2Term.eval_var, L2Term.eval_add,
    L2Term.eval_one, Fin.snoc_last]
  change ((∃ z : M,
    (FOHolds ρ (Fin.snoc (Fin.snoc (fun j ↦ (σ j).eval v)
      (mPair (tx.eval v) (ty.eval v))) z) ∧
      ∀ w < z, ¬ FOHolds χw (Fin.snoc (Fin.snoc v z) w)) ∧
    ((RawLambda ρ (fun j ↦ (σ j).eval v) (ts.eval v) (tx.eval v) (ty.eval v)
        (z + 1) ∧ ti.eval v = 0) ∨
      (RawLambda ρ (fun j ↦ (σ j).eval v) (ts.eval v) (ty.eval v) (tx.eval v)
        (z + 1) ∧ ti.eval v = 1))) ∧
    tx.eval v < ty.eval v ∧ ty.eval v < ts.eval v) ↔ _
  simp_rw [hχwiff M hI0]
  simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  unfold RawColor
  constructor
  · rintro ⟨⟨z, ⟨hz, hleast⟩, hcolor⟩, hxy, hys⟩
    refine ⟨hxy, hys, z, hz, hleast, ?_⟩
    rcases hcolor with ⟨hcmp, hi⟩ | ⟨hcmp, hi⟩
    · exact Or.inl ⟨hi, hcmp⟩
    · exact Or.inr ⟨hi, hcmp⟩
  · rintro ⟨hxy, hys, z, hz, hleast, hcolor⟩
    refine ⟨⟨z, ⟨hz, hleast⟩, ?_⟩, hxy, hys⟩
    rcases hcolor with ⟨hi, hcmp⟩ | ⟨hi, hcmp⟩
    · exact Or.inl ⟨hcmp, hi⟩
    · exact Or.inr ⟨hcmp, hi⟩

end ComparisonFormula

theorem exists_comparisonFormula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 4), ψ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
        (v : Fin p → M) (s x y i : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) i) ↔
          ComparisonFormula.RawColor ρ v s x y i := by
  let σ : Fin p → L2Term (p + 4) := fun j ↦
    .var j.castSucc.castSucc.castSucc.castSucc
  let ts : L2Term (p + 4) := .var (Fin.last p).castSucc.castSucc.castSucc
  let tx : L2Term (p + 4) := .var (Fin.last (p + 1)).castSucc.castSucc
  let ty : L2Term (p + 4) := .var (Fin.last (p + 2)).castSucc
  let ti : L2Term (p + 4) := .var (Fin.last (p + 3))
  obtain ⟨ψ, hψ, hψiff⟩ := ComparisonFormula.exists_colorFormula.{u} ρ hρ σ ts tx ty ti
  refine ⟨ψ, hψ, fun M _ hI v s x y i ↦ ?_⟩
  simpa only [σ, ts, tx, ty, ti, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc] using
      hψiff M hI (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) i)

noncomputable def comparisonFormula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) : FOFormula (p + 4) :=
  Classical.choose (exists_comparisonFormula.{u} ρ hρ)

theorem comparisonFormula_isSigma {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) :
    (comparisonFormula.{u} ρ hρ).IsSigma (n + 1) :=
  (Classical.choose_spec (exists_comparisonFormula.{u} ρ hρ)).1

theorem comparisonFormula_iff {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (M : Type u) [ExpArith M] (hI : ModelsFirstOrderISigma n M)
    (v : Fin p → M) (s x y i : M) :
    FOHolds (comparisonFormula.{u} ρ hρ)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) i) ↔
      ComparisonFormula.RawColor ρ v s x y i :=
  (Classical.choose_spec (exists_comparisonFormula.{u} ρ hρ)).2 M hI v s x y i

end Pigeonhole_Principle
