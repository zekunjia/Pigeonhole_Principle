module

public import Pigeonhole_Principle.SecondOrderSentenceSyntax

@[expose] public section

namespace Pigeonhole_Principle.SecondOrderProof

universe u

namespace ArithmeticSchemas

def induction {m k : ℕ} (φ : L2Formula (m + 1) k) : L2Formula m k :=
  .imp (φ.substLast .zero)
    (.imp (.all (.imp φ (φ.substVars (successorSubstitution m)))) φ.all)

theorem holds_induction {M : Type u} [ExpArith M] {m k : ℕ}
    (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M) :
    (induction φ).Holds v S ↔
      (φ.Holds (Fin.snoc v 0) S →
        (∀ x : M, φ.Holds (Fin.snoc v x) S → φ.Holds (Fin.snoc v (x + 1)) S) →
          ∀ x : M, φ.Holds (Fin.snoc v x) S) := by
  have hvec (x : M) : (fun j ↦ (successorSubstitution m j).eval (Fin.snoc v x)) =
      Fin.snoc v (x + 1) := by
    ext j
    cases j using Fin.lastCases <;> simp [successorSubstitution]
  simp only [induction, L2Formula.holds_imp, L2Formula.holds_all,
    L2Formula.holds_substLast, L2Formula.holds_substVars, L2Term.eval_zero, hvec]

def inductionSentence {m k : ℕ} (φ : L2Formula (m + 1) k) : Formula 0 0 :=
  (Formula.arith (induction φ)).allNumbers.allSets

theorem holds_inductionSentence {M : Type u} [ExpArith M] {m k : ℕ}
    (φ : L2Formula (m + 1) k) (𝒮 : Set (Set M)) :
    (inductionSentence φ).Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      ∀ (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) → ∀ (v : Fin m → M),
        φ.Holds (Fin.snoc v 0) S →
          (∀ x : M, φ.Holds (Fin.snoc v x) S → φ.Holds (Fin.snoc v (x + 1)) S) →
            ∀ x : M, φ.Holds (Fin.snoc v x) S := by
  simp only [inductionSentence, Formula.holds_allSets, Formula.holds_allNumbers,
    Formula.holds_arith, holds_induction]

def definesSet {m k : ℕ} (φ : L2Formula (m + 1) k) : L2Formula m (k + 1) :=
  ((L2Formula.mem (Fin.last k) (.var (Fin.last m))).iff
    (φ.mapParams Fin.castSucc)).all

theorem holds_definesSet {M : Type u} [ExpArith M] {m k : ℕ}
    (φ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M) (A : Set M) :
    (definesSet φ).Holds v (Fin.snoc S A) ↔
      ∀ x : M, x ∈ A ↔ φ.Holds (Fin.snoc v x) S := by
  have hS : Fin.snoc S A ∘ Fin.castSucc = S := by
    ext j
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [definesSet, L2Formula.holds_all, L2Formula.holds_iff,
    L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, L2Formula.holds_mapParams, hS]

def comprehension {m k : ℕ} (φ ψ : L2Formula (m + 1) k) : Formula m k :=
  .imp (.arith (φ.iff ψ).all) (.exSet (.arith (definesSet φ)))

theorem holds_comprehension {M : Type u} [ExpArith M] {m k : ℕ}
    (φ ψ : L2Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M)
    (𝒮 : Set (Set M)) :
    (comprehension φ ψ).Holds v S 𝒮 ↔
      ((∀ x : M, φ.Holds (Fin.snoc v x) S ↔ ψ.Holds (Fin.snoc v x) S) →
        {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮) := by
  simp only [comprehension, Formula.holds_imp, Formula.holds_arith,
    L2Formula.holds_all, L2Formula.holds_iff, Formula.holds_exSet,
    holds_definesSet]
  apply imp_congr Iff.rfl
  constructor
  · rintro ⟨A, hA, h⟩
    have hEq : A = {x : M | φ.Holds (Fin.snoc v x) S} := Set.ext h
    exact hEq ▸ hA
  · intro h
    exact ⟨_, h, fun _ ↦ Iff.rfl⟩

def comprehensionSentence {m k : ℕ} (φ ψ : L2Formula (m + 1) k) : Formula 0 0 :=
  (comprehension φ ψ).allNumbers.allSets

theorem holds_comprehensionSentence {M : Type u} [ExpArith M] {m k : ℕ}
    (φ ψ : L2Formula (m + 1) k) (𝒮 : Set (Set M)) :
    (comprehensionSentence φ ψ).Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      ∀ (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) → ∀ (v : Fin m → M),
        (∀ x : M, φ.Holds (Fin.snoc v x) S ↔ ψ.Holds (Fin.snoc v x) S) →
          {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮 := by
  simp only [comprehensionSentence, Formula.holds_allSets, Formula.holds_allNumbers,
    holds_comprehension]

end ArithmeticSchemas

def InductionTheory (n : ℕ) : Theory :=
  {σ | ∃ (m k : ℕ) (φ : L2Formula (m + 1) k), φ.IsSigma n ∧
    σ = ArithmeticSchemas.inductionSentence φ}

def Delta1ComprehensionTheory : Theory :=
  {σ | ∃ (m k : ℕ) (φ ψ : L2Formula (m + 1) k),
    φ.IsSigma 1 ∧ ψ.IsPi 1 ∧ σ = ArithmeticSchemas.comprehensionSentence φ ψ}

theorem modelsInductionTheory_iff {M : Type u} [ExpArith M]
    (n : ℕ) (𝒮 : Set (Set M)) :
    ModelsTheory (InductionTheory n) M 𝒮 ↔ ModelsISigma n M 𝒮 := by
  constructor
  · intro h m k φ hφ v S hS
    exact (ArithmeticSchemas.holds_inductionSentence φ 𝒮).mp
      (h _ ⟨m, k, φ, hφ, rfl⟩) S hS v
  · rintro h _ ⟨m, k, φ, hφ, rfl⟩
    exact (ArithmeticSchemas.holds_inductionSentence φ 𝒮).mpr
      (fun S hS v ↦ h φ hφ v S hS)

theorem modelsDelta1ComprehensionTheory_iff {M : Type u} [ExpArith M]
    (𝒮 : Set (Set M)) :
    ModelsTheory Delta1ComprehensionTheory M 𝒮 ↔ ModelsDelta1CA M 𝒮 := by
  constructor
  · intro h m k φ ψ hφ hψ v S hS
    exact (ArithmeticSchemas.holds_comprehensionSentence φ ψ 𝒮).mp
      (h _ ⟨m, k, φ, ψ, hφ, hψ, rfl⟩) S hS v
  · rintro h _ ⟨m, k, φ, ψ, hφ, hψ, rfl⟩
    exact (ArithmeticSchemas.holds_comprehensionSentence φ ψ 𝒮).mpr
      (fun S hS v ↦ h φ ψ hφ hψ v S hS)

theorem modelsTheory_union_iff {M : Type u} [ExpArith M]
    (T U : Theory) (𝒮 : Set (Set M)) :
    ModelsTheory (T ∪ U) M 𝒮 ↔ ModelsTheory T M 𝒮 ∧ ModelsTheory U M 𝒮 := by
  constructor
  · intro h
    exact ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩
  · rintro ⟨hT, hU⟩ φ (hφ | hφ)
    · exact hT φ hφ
    · exact hU φ hφ

def RCA0StarTheory : Theory :=
  ArithmeticTheory ∪ (InductionTheory 0 ∪ Delta1ComprehensionTheory)

def RCA0Theory : Theory := RCA0StarTheory ∪ InductionTheory 1

theorem arithmeticTheory_subset_rca0Star : ArithmeticTheory ⊆ RCA0StarTheory :=
  fun _ h ↦ Or.inl h

theorem arithmeticTheory_subset_rca0 : ArithmeticTheory ⊆ RCA0Theory :=
  fun _ h ↦ Or.inl (Or.inl h)

theorem modelsRCA0StarTheory_iff {M : Type u} [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsTheory RCA0StarTheory M 𝒮 ↔ ModelsRCA0Star M 𝒮 := by
  rw [RCA0StarTheory, modelsTheory_union_iff, modelsTheory_union_iff,
    modelsInductionTheory_iff, modelsDelta1ComprehensionTheory_iff]
  exact and_iff_right (modelsArithmeticTheory M 𝒮)

theorem modelsRCA0Theory_iff {M : Type u} [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsTheory RCA0Theory M 𝒮 ↔ ModelsRCA0 M 𝒮 := by
  rw [RCA0Theory, modelsTheory_union_iff, modelsRCA0StarTheory_iff,
    modelsInductionTheory_iff]
  rfl

end Pigeonhole_Principle.SecondOrderProof
