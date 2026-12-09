module

public import Pigeonhole_Principle.OrdinaryRamseySchemes
public import Pigeonhole_Principle.GeneralizedPigeonhole
public import Pigeonhole_Principle.PHPDefinitions

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder
attribute [local instance] reduct

variable {M : Type*} [ExpArith M]

def OrdinaryFormulaInjection {p : ℕ} (θ : ArithmeticSemiformula (Fin p) 2)
    (v : Fin p → M) (a b : M) : Prop :=
  (∀ x < a, ∃ y < b, θ.Eval ![x, y] v) ∧
    ∀ x < a, ∀ x' < a, ∀ y < b, ∀ y' < b,
      θ.Eval ![x, y] v → θ.Eval ![x', y'] v → (x = x' ↔ y = y')

def ModelsOrdinaryWPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : ArithmeticSemiformula (Fin p) 2),
    ordinaryBlockHierarchy true n θ →
    ∀ v : Fin p → M, ∀ h : M, 0 < h → ¬ OrdinaryFormulaInjection θ v (2 * h) h

def ModelsOrdinaryPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : ArithmeticSemiformula (Fin p) 2),
    ordinaryBlockHierarchy true n θ →
    ∀ v : Fin p → M, ∀ b : M, ¬ OrdinaryFormulaInjection θ v (b + 1) b

def ModelsOrdinaryGPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : ArithmeticSemiformula (Fin p) 2),
    ordinaryBlockHierarchy true n θ →
    ∀ c : M, ∃ a : M, ∀ v : Fin p → M, ¬ OrdinaryFormulaInjection θ v a c

theorem formulaInjection_iff_ordinary {p q : ℕ}
    {φ : FOFormula (p + 2)} {θ : ArithmeticSemiformula (Fin q) 2}
    {v : Fin p → M} {w : Fin q → M} {a b : M}
    (he : ∀ x y : M, FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ θ.Eval ![x, y] w) :
    FormulaInjection φ v a b ↔ OrdinaryFormulaInjection θ w a b := by
  simp only [FormulaInjection, OrdinaryFormulaInjection, he]

theorem exists_injection_translation {p n : ℕ}
    (θ : ArithmeticSemiformula (Fin p) 2) (hθ : ordinaryBlockHierarchy true n θ) :
    ∃ φ : FOFormula (p + 2), φ.IsSigma n ∧
      ∀ (M : Type*) [ExpArith M] (v : Fin p → M) (x y : M),
        FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ θ.Eval ![x, y] v := by
  obtain ⟨φ, hφ, heφ⟩ := exists_ramsey_translation (r := 1) θ hθ
  refine ⟨φ, hφ, ?_⟩
  intro M _ v x y
  simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using heφ M v ![x] y

theorem exists_ordinary_injection_formula (hI1 : ModelsFirstOrderISigma 1 M)
    {p n : ℕ} (hn : 1 ≤ n) (φ : FOFormula (p + 2)) (hφ : φ.IsSigma n) :
    ∃ q : ℕ, ∃ θ : ArithmeticSemiformula (Fin (q + p)) 2,
      ordinaryBlockHierarchy true n θ ∧ ∃ a : Fin q → M,
        ∀ (v : Fin p → M) (x y : M),
          FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ θ.Eval ![x, y] (Fin.append a v) := by
  obtain ⟨q, θ, hθ, a, heθ⟩ := exists_ordinary_ramsey_formula hI1 (r := 1) hn φ hφ
  refine ⟨q, θ, hθ, a, ?_⟩
  intro v x y
  simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using heθ v ![x] y

theorem modelsOrdinaryWPHP_of_modelsWPHP {n : ℕ} (h : ModelsWPHP n M) :
    ModelsOrdinaryWPHP n M := by
  intro p θ hθ v a ha hinj
  obtain ⟨φ, hφ, heφ⟩ := exists_injection_translation θ hθ
  exact h φ hφ v a ha ((formulaInjection_iff_ordinary (heφ M v)).mpr hinj)

theorem modelsWPHP_of_modelsOrdinaryWPHP (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) (h : ModelsOrdinaryWPHP n M) : ModelsWPHP n M := by
  intro p φ hφ v a ha hinj
  obtain ⟨q, θ, hθ, w, heθ⟩ := exists_ordinary_injection_formula hI1 hn φ hφ
  exact h θ hθ (Fin.append w v) a ha ((formulaInjection_iff_ordinary (heθ v)).mp hinj)

theorem modelsWPHP_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) : ModelsWPHP n M ↔ ModelsOrdinaryWPHP n M :=
  ⟨modelsOrdinaryWPHP_of_modelsWPHP, modelsWPHP_of_modelsOrdinaryWPHP hI1 hn⟩

theorem modelsOrdinaryPHP_of_modelsPHP {n : ℕ} (h : ModelsPHP n M) :
    ModelsOrdinaryPHP n M := by
  intro p θ hθ v b hinj
  obtain ⟨φ, hφ, heφ⟩ := exists_injection_translation θ hθ
  exact h φ hφ v b ((formulaInjection_iff_ordinary (heφ M v)).mpr hinj)

theorem modelsPHP_of_modelsOrdinaryPHP (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) (h : ModelsOrdinaryPHP n M) : ModelsPHP n M := by
  intro p φ hφ v b hinj
  obtain ⟨q, θ, hθ, w, heθ⟩ := exists_ordinary_injection_formula hI1 hn φ hφ
  exact h θ hθ (Fin.append w v) b ((formulaInjection_iff_ordinary (heθ v)).mp hinj)

theorem modelsPHP_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) : ModelsPHP n M ↔ ModelsOrdinaryPHP n M :=
  ⟨modelsOrdinaryPHP_of_modelsPHP, modelsPHP_of_modelsOrdinaryPHP hI1 hn⟩

theorem modelsOrdinaryGPHP_of_modelsGPHP {n : ℕ} (h : ModelsGPHP n M) :
    ModelsOrdinaryGPHP n M := by
  intro p θ hθ c
  obtain ⟨φ, hφ, heφ⟩ := exists_injection_translation θ hθ
  obtain ⟨a, ha⟩ := h φ hφ c
  exact ⟨a, fun v hinj ↦ ha v ((formulaInjection_iff_ordinary (heφ M v)).mpr hinj)⟩

theorem modelsGPHP_of_modelsOrdinaryGPHP (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) (h : ModelsOrdinaryGPHP n M) : ModelsGPHP n M := by
  intro p φ hφ c
  obtain ⟨q, θ, hθ, w, heθ⟩ := exists_ordinary_injection_formula hI1 hn φ hφ
  obtain ⟨a, ha⟩ := h θ hθ c
  exact ⟨a, fun v hinj ↦ ha (Fin.append w v)
    ((formulaInjection_iff_ordinary (heθ v)).mp hinj)⟩

theorem modelsGPHP_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M)
    {n : ℕ} (hn : 1 ≤ n) : ModelsGPHP n M ↔ ModelsOrdinaryGPHP n M :=
  ⟨modelsOrdinaryGPHP_of_modelsGPHP, modelsGPHP_of_modelsOrdinaryGPHP hI1 hn⟩

end Pigeonhole_Principle.OrdinaryArithmetic
