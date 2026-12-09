module

public import Pigeonhole_Principle.PairCounterexamples
public import Pigeonhole_Principle.GeneralRamseyScheme
public import Mathlib.Order.Fin.Tuple

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type*} [ExpArith M]

def ModelsFRTFixedColors (r n : ℕ) (M : Type*) [ExpArith M] (k : M) : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + r + 1)), θ.IsSigma n →
    ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      FormulaColoring θ v b k →
        ∃ c : M, ∃ i < k, FormulaHomogeneousSequence θ v a b c i

theorem ModelsFRT.fixedColors {r n : ℕ} (h : ModelsFRT r n M)
    {k : M} (hk : 0 < k) : ModelsFRTFixedColors r n M k :=
  fun θ hθ a ↦ h θ hθ k hk a

theorem exists_liftPairFormula {n p : ℕ} (r : ℕ)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n) :
    ∃ ψ : FOFormula (p + (r + 2) + 1), ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin p → M)
        (x : Fin (r + 2) → M) (i : M),
        FOHolds ψ (Fin.snoc (Fin.append v x) i) ↔
          i < 2 ∧ FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v (x 0)) (x 1)) i) := by
  let σ : Fin (p + 3) → Fin (p + (r + 2) + 1) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun j ↦ (j.castAdd (r + 2)).castSucc)
      (Fin.natAdd p (0 : Fin (r + 2))).castSucc)
      (Fin.natAdd p (1 : Fin (r + 2))).castSucc) (Fin.last (p + (r + 2)))
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isSigma_and_sigma0.{u} (hθ.renameVars σ)
    (.lt (.var (Fin.last (p + (r + 2)))) (.add .one .one)) (.lt _ _)
  refine ⟨ψ, hψ, fun M _ v x i ↦ ?_⟩
  have hv : Fin.snoc (Fin.append v x) i ∘ σ =
      Fin.snoc (Fin.snoc (Fin.snoc v (x 0)) (x 1)) i := by
    ext j
    cases j using Fin.lastCases with
    | last => simp only [σ, Function.comp_apply, Fin.snoc_last]
    | cast j => cases j using Fin.lastCases with
      | last => simp only [σ, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc,
          Fin.append_right]
      | cast j => cases j using Fin.lastCases <;> simp only [σ, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc,
          Fin.append_left, Fin.append_right]
  change ψ.Holds _ (emptySetAssignment M) ↔ _
  rw [hψiff M, L2Formula.holds_renameVars, hv]
  simp only [L2Formula.holds_lt, L2Term.eval_var, L2Term.eval_add,
    L2Term.eval_one, Fin.snoc_last, one_add_one_eq_two]
  exact and_comm

def extendPairIndices (r : ℕ) (a j l : M) : Fin (r + 2) → M :=
  Fin.cons j (Fin.cons l (fun t : Fin r ↦ a + (t.val : M)))

theorem extendPairIndices_strictMono (r : ℕ) {a j l : M}
    (hjl : j < l) (hla : l < a) : StrictMono (extendPairIndices r a j l) := by
  apply Fin.strictMono_cons.mpr
  constructor
  · intro t
    cases t using Fin.cases with
    | zero => exact hjl
    | succ t => exact hjl.trans (hla.trans_le le_self_add)
  · apply Fin.strictMono_cons.mpr
    exact ⟨fun _ ↦ hla.trans_le le_self_add,
      fun _ _ h ↦ by simpa only [add_comm] using
        add_lt_add_left (ExpArith.natCast_strictMono h) a⟩

theorem extendPairIndices_bound (r : ℕ) {a j l : M}
    (hjl : j < l) (hla : l < a) :
    ∀ t : Fin (r + 2), extendPairIndices r a j l t < a + (r : M) := by
  intro t
  cases t using Fin.cases with
  | zero => exact hjl.trans (hla.trans_le le_self_add)
  | succ t => cases t using Fin.cases with
    | zero => exact hla.trans_le le_self_add
    | succ t =>
      change a + (t.val : M) < a + (r : M)
      simpa only [add_comm] using add_lt_add_left (ExpArith.natCast_strictMono t.isLt) a

theorem modelsFRTTwoPairs_of_fixedColors {n : ℕ} (r : ℕ)
    (hI0 : ModelsISigma 0 M ∅) {k : M} (hk : 2 ≤ k)
    (hF : ModelsFRTFixedColors (r + 2) n M k) : ModelsFRTTwoPairs n M := by
  apply (modelsFRTTwoPairs_iff_sequence hI0 n).mpr
  intro p θ hθ a
  obtain ⟨ψ, hψ, hψiff⟩ := exists_liftPairFormula r θ hθ
  obtain ⟨b, hb⟩ := hF ψ hψ (a + (r : M))
  refine ⟨b, fun v hcol ↦ ?_⟩
  have hlift : FormulaColoring ψ v b k := by
    intro x hx hxb
    have hxy : x 0 < x 1 := hx (by simp)
    obtain ⟨i, hi, huniq⟩ := hcol (x 0) (x 1) hxy (hxb 1)
    refine ⟨i, ⟨hi.1.trans_le hk, (hψiff M v x i).mpr hi⟩, fun j hj ↦ ?_⟩
    exact huniq j ((hψiff M v x j).mp hj.2)
  obtain ⟨c, i, _hi, hc, hbound, hinc, hhom⟩ := hb v hlift
  have hrec : Delta0Function (fun w : Fin 1 → M ↦ seqAt b c (w 0)) :=
    Delta0Function.seq hI0 (.const b) (.const c) (.var 0)
  obtain ⟨t, ht, hts⟩ := hrec.exists_seq_code hI0 b a
    (fun j hj ↦ (hbound j (hj.trans_le le_self_add)).trans (lt_exp2 b))
  have hts' (j : M) (hj : j < a) : seqAt b t j = seqAt b c j := by
    simpa only [Matrix.cons_val_zero] using hts j hj
  by_cases ha : a ≤ 1
  · refine ⟨t, 0, ExpArith.two_pos, ht, ?_, ?_, ?_⟩
    · intro j hj
      rw [hts' j hj]
      exact hbound j (hj.trans_le le_self_add)
    · intro j l hjl hl
      rw [hts' j (hjl.trans hl), hts' l hl]
      exact hinc j l hjl (hl.trans_le le_self_add)
    · intro j l hjl hl
      have hl0 : l = 0 := le_antisymm
        (by simpa only [zero_add] using lt_add_one_iff.mp (show l < 0 + 1 by simpa only [zero_add] using hl.trans_le ha)) zero_le
      exact (not_lt_of_ge zero_le (hl0 ▸ hjl)).elim
  · have ha1 : 1 < a := lt_of_not_ge ha
    have hidx := extendPairIndices_strictMono r (show (0 : M) < 1 from zero_lt_one) ha1
    have hidxb := extendPairIndices_bound r (show (0 : M) < 1 from zero_lt_one) ha1
    have hi2 : i < 2 := ((hψiff M v _ i).mp (hhom _ hidx hidxb)).1
    refine ⟨t, i, hi2, ht, ?_, ?_, ?_⟩
    · intro j hj
      rw [hts' j hj]
      exact hbound j (hj.trans_le le_self_add)
    · intro j l hjl hl
      rw [hts' j (hjl.trans hl), hts' l hl]
      exact hinc j l hjl (hl.trans_le le_self_add)
    · intro j l hjl hl
      rw [hts' j (hjl.trans hl), hts' l hl]
      have hh := ((hψiff M v _ i).mp
        (hhom _ (extendPairIndices_strictMono r hjl hl)
          (extendPairIndices_bound r hjl hl))).2
      simpa [extendPairIndices] using hh

/-- Convert two-color pair Ramsey from coded sets to coded increasing sequences. -/
theorem modelsFRTFixedColors_two_of_twoPairs (hI0 : ModelsISigma 0 M ∅) {n : ℕ}
    (h : ModelsFRTTwoPairs n M) : ModelsFRTFixedColors 2 n M 2 := by
  have hS : ModelsFRTTwoPairsSequence n M := (modelsFRTTwoPairs_iff_sequence hI0 n).mp @h
  intro p θ hθ a
  obtain ⟨b, hb⟩ := hS (p := p) θ hθ a
  refine ⟨b, fun v hcol ↦ ?_⟩
  have hpc : PairFormulaColoring θ v b := by
    intro x y hxy hyb
    have hmono : StrictMono (![x, y] : Fin 2 → M) := by
      intro s t hst
      fin_cases s <;> fin_cases t <;> simp_all
    have hbd : ∀ t, (![x, y] : Fin 2 → M) t < b := by
      intro t
      fin_cases t
      · exact hxy.trans hyb
      · exact hyb
    obtain ⟨i, ⟨hi, hθi⟩, huniq⟩ := hcol ![x, y] hmono hbd
    refine ⟨i, ⟨hi, ?_⟩, fun j hj ↦ huniq j ⟨hj.1, ?_⟩⟩
    · rw [append_two] at hθi; exact hθi
    · rw [append_two]; exact hj.2
  obtain ⟨c, i, hi, hc, hbound, hinc, hhom⟩ := hb v hpc
  refine ⟨c, i, hi, hc, hbound, hinc, fun j hj hja ↦ ?_⟩
  have h01 : j 0 < j 1 := hj (by decide)
  have hθ' := hhom (j 0) (j 1) h01 (hja 1)
  have hfun : (fun t ↦ seqAt b c (j t)) = ![seqAt b c (j 0), seqAt b c (j 1)] := by
    funext t; fin_cases t <;> rfl
  rw [hfun, append_two]
  exact hθ'

/-- Two-color finite Ramsey for triples implies two-color finite Ramsey for pairs. -/
theorem modelsFRTFixedColors_two_two_of_three_two (hI0 : ModelsISigma 0 M ∅) {n : ℕ}
    (h : ModelsFRTFixedColors 3 n M 2) : ModelsFRTFixedColors 2 n M 2 :=
  modelsFRTFixedColors_two_of_twoPairs hI0
    (modelsFRTTwoPairs_of_fixedColors 1 hI0 le_rfl h)

end Pigeonhole_Principle
