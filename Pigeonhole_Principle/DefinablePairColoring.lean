module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/WeakArithmeticCoding.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptation: the local remainder dichotomy in `ExpArith.exists_two_mul_triangular`
is extracted as `eq_zero_or_one_of_lt_two`, for any element less than two.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.HigherComprehension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def pairIndexBound (b : M) : M := (b + b) * (b + b + 1) + b + 1

theorem mPair_lt_pairIndexBound (hI0 : ModelsISigma 0 M ∅)
    {x y b : M} (hx : x ≤ b) (hy : y ≤ b) :
    mPair x y < pairIndexBound b := by
  have hsum : x + y ≤ b + b := add_le_add hx hy
  calc
    mPair x y ≤ (x + y) * (x + y + 1) + y :=
      add_le_add_left (divM_le hI0 ExpArith.two_pos) y
    _ ≤ (b + b) * (b + b + 1) + b :=
      add_le_add (mul_le_mul hsum (add_le_add_left hsum 1) zero_le zero_le) hy
    _ < pairIndexBound b := ExpArith.lt_add_one _

theorem exists_pairColorOneFormula {n p : ℕ}
    (hI0 : ModelsISigma 0 M ∅)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma (n + 1)) :
    ∃ ψ : FOFormula (p + 1), ψ.IsSigma (n + 1) ∧
      ∀ (v : Fin p → M) (x y : M),
        FOHolds ψ (Fin.snoc v (mPair x y)) ↔
          FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) 1) := by
  let σ : Fin (p + 3) → L2Term (p + 3) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun j ↦ .var j.castSucc.castSucc.castSucc)
      (.var (Fin.last (p + 1)).castSucc)) (.var (Fin.last (p + 2)))) .one
  let guard : FOFormula (p + 3) :=
    mPairEqFormula (.var (Fin.last (p + 1)).castSucc)
      (.var (Fin.last (p + 2))) (.var (Fin.last p).castSucc.castSucc)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_and_sigma0 (hθ.substVars σ)
    guard (isSigma0_mPairEqFormula _ _ _)
  have hχM (w : Fin (p + 3) → M) :
      FOHolds χ w ↔ FOHolds (θ.substVars σ) w ∧ FOHolds guard w :=
    hχiff M w (emptySetAssignment M)
  have hvec (v : Fin p → M) (u x y : M) :
      (fun j ↦ (σ j).eval (Fin.snoc (Fin.snoc (Fin.snoc v u) x) y)) =
        Fin.snoc (Fin.snoc (Fin.snoc v x) y) 1 := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases with
      | last => simp [σ]
      | cast j => cases j using Fin.lastCases <;> simp [σ]
  refine ⟨χ.ex.ex, hχ.ex.ex, fun v x y ↦ ?_⟩
  simp only [FOHolds, L2Formula.holds_ex]
  change (∃ x' y', FOHolds χ
    (Fin.snoc (Fin.snoc (Fin.snoc v (mPair x y)) x') y')) ↔ _
  simp_rw [hχM]
  simp only [FOHolds, L2Formula.holds_substVars, hvec, guard,
    holds_mPairEqFormula_iff hI0, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨x', y', hθ', hpair⟩
    obtain ⟨rfl, rfl⟩ := mPair_injective hI0 hpair
    exact hθ'
  · intro h
    exact ⟨x, y, h, rfl⟩

theorem exists_pairColorOne_code {n p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (b : M) :
    ∃ A < exp2 (pairIndexBound b),
      ∀ x < b, ∀ y < b,
        bitM A (mPair x y) = 1 ↔
          FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) 1) := by
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨ψ, hψ, hψiff⟩ := exists_pairColorOneFormula hI0 θ hθ
  obtain ⟨A, hA, hAiff⟩ := hI.boundedComprehension ψ hψ v (pairIndexBound b)
  exact ⟨A, hA, fun x hx y hy ↦
    (hAiff (mPair x y) (mPair_lt_pairIndexBound hI0 hx.le hy.le)).trans (hψiff v x y)⟩

theorem eq_zero_or_one_of_lt_two {i : M} (hi : i < 2) : i = 0 ∨ i = 1 := by
  have hi1 : i ≤ 1 := ExpArith.lt_add_one_iff.mp (by rwa [one_add_one_eq_two])
  rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm hi1 (by simpa using ExpArith.add_one_le_iff.mpr hpos))

theorem exists_pairColor_code_succ {n p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (b : M)
    (htotal : ∀ x y : M, x < y → y < b →
      ∃ i < 2, FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i)) :
    ∃ A < exp2 (pairIndexBound b),
      ∀ x y : M, x < y → y < b →
        FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) (bitM A (mPair x y))) := by
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, hA, hAiff⟩ := exists_pairColorOne_code hI θ hθ v b
  refine ⟨A, hA, fun x y hxy hy ↦ ?_⟩
  have hcode := hAiff x (lt_trans hxy hy) y hy
  rcases bitM_eq_zero_or_one hI0 A (mPair x y) with h0 | h1
  · rw [h0]
    obtain ⟨i, hi, hθi⟩ := htotal x y hxy hy
    rcases eq_zero_or_one_of_lt_two hi with rfl | rfl
    · exact hθi
    · exact (zero_ne_one (h0.symm.trans (hcode.mpr hθi))).elim
  · rw [h1]
    exact hcode.mp h1

theorem exists_pairColor_code {n p : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n)
    (v : Fin p → M) (b : M)
    (htotal : ∀ x y : M, x < y → y < b →
      ∃ i < 2, FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i)) :
    ∃ A < exp2 (pairIndexBound b),
      ∀ x y : M, x < y → y < b →
        FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) (bitM A (mPair x y))) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n => exact exists_pairColor_code_succ hI θ hθ v b htotal

theorem exists_pairColor_graph_code {n p : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n)
    (v : Fin p → M) (b : M)
    (hcolor : ∀ x y : M, x < y → y < b →
      ∃! i : M, i < 2 ∧ FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i)) :
    ∃ A < exp2 (pairIndexBound b),
      ∀ x y : M, x < y → y < b → ∀ i < 2,
        bitM A (mPair x y) = i ↔
          FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) := by
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have htotal : ∀ x y : M, x < y → y < b →
      ∃ i < 2, FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) :=
    fun x y hxy hy ↦ (hcolor x y hxy hy).exists
  obtain ⟨A, hA, hcode⟩ := exists_pairColor_code hn hI θ hθ v b htotal
  refine ⟨A, hA, fun x y hxy hy i hi ↦ ?_⟩
  constructor
  · intro heq
    simpa only [heq] using hcode x y hxy hy
  · intro hθi
    have hbit : bitM A (mPair x y) < 2 := by
      rw [← one_add_one_eq_two]
      exact ExpArith.lt_add_one_iff.mpr (bitM_le_one hI0 A (mPair x y))
    exact (hcolor x y hxy hy).unique ⟨hbit, hcode x y hxy hy⟩ ⟨hi, hθi⟩

end Pigeonhole_Principle
