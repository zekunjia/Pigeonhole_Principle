module

public import Pigeonhole_Principle.OrdinaryArithmeticDefinability
public import Pigeonhole_Principle.GeneralRamseyScheme
public import Pigeonhole_Principle.RamseyArityLifting

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder ExpArith

attribute [local instance] reduct

variable {M : Type*} [ExpArith M]

def OrdinaryFormulaColoring {r p : ℕ} (θ : ArithmeticSemiformula (Fin p) (r + 1))
    (v : Fin p → M) (b k : M) : Prop :=
  ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
    ∃! i : M, i < k ∧ θ.Eval (Fin.snoc x i) v

def OrdinaryFormulaHomogeneousSequence {r p : ℕ}
    (θ : ArithmeticSemiformula (Fin p) (r + 1))
    (v : Fin p → M) (a b c i : M) : Prop :=
  c < exp2 (b * a) ∧
    (∀ j < a, seqAt b c j < b) ∧
    (∀ j l : M, j < l → l < a → seqAt b c j < seqAt b c l) ∧
    ∀ j : Fin r → M, StrictMono j → (∀ t, j t < a) →
      θ.Eval (Fin.snoc (fun t ↦ seqAt b c (j t)) i) v

def ModelsOrdinaryFRT (r n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : ArithmeticSemiformula (Fin p) (r + 1)),
    ordinaryBlockHierarchy true n θ →
    ∀ k : M, 0 < k → ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      OrdinaryFormulaColoring θ v b k →
        ∃ c : M, ∃ i < k, OrdinaryFormulaHomogeneousSequence θ v a b c i

def ModelsOrdinaryFRTFixedColors (r n : ℕ) (M : Type*) [ExpArith M] (k : M) : Prop :=
  ∀ {p : ℕ} (θ : ArithmeticSemiformula (Fin p) (r + 1)),
    ordinaryBlockHierarchy true n θ →
    ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      OrdinaryFormulaColoring θ v b k →
        ∃ c : M, ∃ i < k, OrdinaryFormulaHomogeneousSequence θ v a b c i

theorem exists_ramsey_translation {r p n : ℕ}
    (θ : ArithmeticSemiformula (Fin p) (r + 1)) (hθ : ordinaryBlockHierarchy true n θ) :
    ∃ ψ : FOFormula (p + r + 1), ψ.IsSigma n ∧
      ∀ (M : Type*) [ExpArith M] (v : Fin p → M) (x : Fin r → M) (i : M),
        FOHolds ψ (Fin.snoc (Fin.append v x) i) ↔ θ.Eval (Fin.snoc x i) v := by
  let ρ : Fin p → L2Term (p + r + 1) := fun j ↦ .var (Fin.castAdd r j).castSucc
  let σ : Fin (r + 1) → L2Term (p + r + 1) :=
    Fin.snoc (fun j ↦ .var (Fin.natAdd p j).castSucc) (.var (Fin.last (p + r)))
  obtain ⟨ψ, hψ, heψ⟩ := exists_block_translation hθ ρ σ
  refine ⟨ψ, hψ, ?_⟩
  intro M _ v x i
  have h := heψ M (Fin.snoc (Fin.append v x) i)
  have hf : (fun j ↦ (ρ j).eval (Fin.snoc (Fin.append v x) i)) = v := by
    funext j
    simp [ρ]
  have hb : (fun j ↦ (σ j).eval (Fin.snoc (Fin.append v x) i)) = Fin.snoc x i := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [σ, Fin.snoc_last, L2Term.eval_var]
    | cast j => simp only [σ, Fin.snoc_castSucc, L2Term.eval_var, Fin.append_right]
  rwa [hf, hb] at h

theorem modelsOrdinaryFRT_of_modelsFRT {r n : ℕ} (h : ModelsFRT r n M) :
    ModelsOrdinaryFRT r n M := by
  intro p θ hθ k hk a
  obtain ⟨ψ, hψ, heψ⟩ := exists_ramsey_translation θ hθ
  obtain ⟨b, hb⟩ := h ψ hψ k hk a
  refine ⟨b, ?_⟩
  intro v hv
  have hcolor : FormulaColoring ψ v b k := by
    intro x hx hxb
    obtain ⟨i, hi, huniq⟩ := hv x hx hxb
    refine ⟨i, ⟨hi.1, (heψ M v x i).mpr hi.2⟩, ?_⟩
    intro j hj
    exact huniq j ⟨hj.1, (heψ M v x j).mp hj.2⟩
  obtain ⟨c, i, hik, hi⟩ := hb v hcolor
  refine ⟨c, i, hik, ?_⟩
  exact ⟨hi.1, hi.2.1, hi.2.2.1, fun j hj hja ↦
    (heψ M v (fun t ↦ seqAt b c (j t)) i).mp (hi.2.2.2 j hj hja)⟩

theorem exists_ordinary_ramsey_formula (hI1 : ModelsFirstOrderISigma 1 M)
    {r p n : ℕ} (hn : 1 ≤ n) (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma n) :
    ∃ q : ℕ, ∃ ψ : ArithmeticSemiformula (Fin (q + p)) (r + 1),
      ordinaryBlockHierarchy true n ψ ∧ ∃ a : Fin q → M,
        ∀ (v : Fin p → M) (x : Fin r → M) (i : M),
          FOHolds θ (Fin.snoc (Fin.append v x) i) ↔
            ψ.Eval (Fin.snoc x i) (Fin.append a v) := by
  obtain ⟨q, χ, hχ, a, heχ⟩ :=
    (sigma_block_definable_original hI1 hn hθ).exists_finite_parameters
  let ρ : Fin q → ArithmeticSemiterm (Fin (q + p)) (r + 1) :=
    fun j ↦ .fvar (Fin.castAdd p j)
  let σ : Fin (p + r + 1) → ArithmeticSemiterm (Fin (q + p)) (r + 1) :=
    Fin.snoc (Fin.addCases (fun j ↦ .fvar (Fin.natAdd q j))
      (fun j ↦ .bvar j.castSucc)) (.bvar (Fin.last r))
  refine ⟨q, Rew.bind σ ρ ▹ χ, ordinaryBlockHierarchy_rew hχ _, a, ?_⟩
  intro v x i
  rw [Semiformula.eval_rew]
  have hb : (Semiterm.val (Fin.snoc x i) (Fin.append a v) ∘ Rew.bind σ ρ ∘ Semiterm.bvar) =
      Fin.snoc (Fin.append v x) i := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [Function.comp_apply, Rew.bind_bvar, σ, Fin.snoc_last, Semiterm.val_bvar]
    | cast j =>
        simp only [Function.comp_apply, Rew.bind_bvar, σ, Fin.snoc_castSucc]
        cases j using Fin.addCases with
        | left j => simp only [Fin.addCases_left, Semiterm.val_fvar, Fin.append_right, Fin.append_left]
        | right j => simp only [Fin.addCases_right, Semiterm.val_bvar, Fin.snoc_castSucc, Fin.append_right]
  have hf : (Semiterm.val (Fin.snoc x i) (Fin.append a v) ∘ Rew.bind σ ρ ∘ Semiterm.fvar) = a := by
    funext j
    simp [ρ]
  rw [hb, hf]
  exact heχ (Fin.snoc (Fin.append v x) i)

theorem modelsFRT_of_modelsOrdinaryFRT (hI1 : ModelsFirstOrderISigma 1 M)
    {r n : ℕ} (hn : 1 ≤ n) (h : ModelsOrdinaryFRT r n M) : ModelsFRT r n M := by
  intro p θ hθ k hk a
  obtain ⟨q, ψ, hψ, w, heψ⟩ := exists_ordinary_ramsey_formula hI1 hn θ hθ
  obtain ⟨b, hb⟩ := h ψ hψ k hk a
  refine ⟨b, ?_⟩
  intro v hv
  have hcolor : OrdinaryFormulaColoring ψ (Fin.append w v) b k := by
    simpa only [FormulaColoring, OrdinaryFormulaColoring, heψ] using hv
  obtain ⟨c, i, hik, hi⟩ := hb (Fin.append w v) hcolor
  refine ⟨c, i, hik, ?_⟩
  simpa only [FormulaHomogeneousSequence, OrdinaryFormulaHomogeneousSequence, heψ] using hi

theorem modelsFRT_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M)
    {r n : ℕ} (hn : 1 ≤ n) : ModelsFRT r n M ↔ ModelsOrdinaryFRT r n M :=
  ⟨modelsOrdinaryFRT_of_modelsFRT, modelsFRT_of_modelsOrdinaryFRT hI1 hn⟩

theorem modelsOrdinaryFRTFixedColors_of_modelsFRTFixedColors {r n : ℕ} {k : M}
    (h : ModelsFRTFixedColors r n M k) : ModelsOrdinaryFRTFixedColors r n M k := by
  intro p θ hθ a
  obtain ⟨ψ, hψ, heψ⟩ := exists_ramsey_translation θ hθ
  obtain ⟨b, hb⟩ := h ψ hψ a
  refine ⟨b, ?_⟩
  intro v hv
  have hcolor : FormulaColoring ψ v b k := by
    intro x hx hxb
    obtain ⟨i, hi, huniq⟩ := hv x hx hxb
    refine ⟨i, ⟨hi.1, (heψ M v x i).mpr hi.2⟩, ?_⟩
    intro j hj
    exact huniq j ⟨hj.1, (heψ M v x j).mp hj.2⟩
  obtain ⟨c, i, hik, hi⟩ := hb v hcolor
  exact ⟨c, i, hik, hi.1, hi.2.1, hi.2.2.1, fun j hj hja ↦
    (heψ M v (fun t ↦ seqAt b c (j t)) i).mp (hi.2.2.2 j hj hja)⟩

theorem modelsFRTFixedColors_of_modelsOrdinaryFRTFixedColors
    (hI1 : ModelsFirstOrderISigma 1 M) {r n : ℕ} (hn : 1 ≤ n) {k : M}
    (h : ModelsOrdinaryFRTFixedColors r n M k) : ModelsFRTFixedColors r n M k := by
  intro p θ hθ a
  obtain ⟨q, ψ, hψ, w, heψ⟩ := exists_ordinary_ramsey_formula hI1 hn θ hθ
  obtain ⟨b, hb⟩ := h ψ hψ a
  refine ⟨b, ?_⟩
  intro v hv
  have hcolor : OrdinaryFormulaColoring ψ (Fin.append w v) b k := by
    simpa only [FormulaColoring, OrdinaryFormulaColoring, heψ] using hv
  obtain ⟨c, i, hik, hi⟩ := hb (Fin.append w v) hcolor
  refine ⟨c, i, hik, ?_⟩
  simpa only [FormulaHomogeneousSequence, OrdinaryFormulaHomogeneousSequence, heψ] using hi

theorem modelsFRTFixedColors_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M)
    {r n : ℕ} (hn : 1 ≤ n) (k : M) :
    ModelsFRTFixedColors r n M k ↔ ModelsOrdinaryFRTFixedColors r n M k :=
  ⟨modelsOrdinaryFRTFixedColors_of_modelsFRTFixedColors,
    modelsFRTFixedColors_of_modelsOrdinaryFRTFixedColors hI1 hn⟩

end Pigeonhole_Principle.OrdinaryArithmetic
