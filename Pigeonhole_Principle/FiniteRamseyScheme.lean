module

public import Pigeonhole_Principle.Arithmetic
public import Pigeonhole_Principle.BoundedComprehension
public import Pigeonhole_Principle.CodedImages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def PairFormulaColoring {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) (b : M) : Prop :=
  ∀ x y : M, x < y → y < b →
    ∃! i : M, i < 2 ∧ FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i)

def PairFormulaHomogeneousMask {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) (a b H i : M) : Prop :=
  H < exp2 b ∧ cardMask b H = a ∧
    ∀ x < b, ∀ y < b, bitM H x = 1 → bitM H y = 1 → x < y →
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i)

def PairFormulaHomogeneousSequence {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) (a b c i : M) : Prop :=
  c < exp2 (b * a) ∧
    (∀ j < a, seqAt b c j < b) ∧
    (∀ j l : M, j < l → l < a → seqAt b c j < seqAt b c l) ∧
    ∀ j l : M, j < l → l < a →
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v (seqAt b c j)) (seqAt b c l)) i)

def ModelsFRTTwoPairs (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 3)), θ.IsSigma n →
    ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      PairFormulaColoring θ v b →
        ∃ H : M, ∃ i < 2, PairFormulaHomogeneousMask θ v a b H i

def ModelsFRTTwoPairsBound (n : ℕ) (M : Type*) [ExpArith M]
    (bound : M → M) : Prop :=
  ∀ a : M, ∀ {p : ℕ} (θ : FOFormula (p + 3)), θ.IsSigma n →
    ∀ v : Fin p → M, PairFormulaColoring θ v (bound a) →
      ∃ H : M, ∃ i < 2, PairFormulaHomogeneousMask θ v a (bound a) H i

def ModelsFRTTwoPairsSequence (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 3)), θ.IsSigma n →
    ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      PairFormulaColoring θ v b →
        ∃ c : M, ∃ i < 2, PairFormulaHomogeneousSequence θ v a b c i

theorem ModelsFRTTwoPairsBound.toScheme {n : ℕ} {bound : M → M}
    (h : ModelsFRTTwoPairsBound n M bound) : ModelsFRTTwoPairs n M :=
  fun θ hθ a ↦ ⟨bound a, fun v hv ↦ h a θ hθ v hv⟩

theorem PairFormulaHomogeneousMask.exists_sequence
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} {θ : FOFormula (p + 3)}
    {v : Fin p → M} {a b H i : M}
    (h : PairFormulaHomogeneousMask θ v a b H i) :
    ∃ c : M, PairFormulaHomogeneousSequence θ v a b c i := by
  obtain ⟨_, hcard, hhom⟩ := h
  obtain ⟨c, hc, hentry, hinc⟩ := exists_coded_enumeration hI0 b H a hcard.ge
  refine ⟨c, hc, fun j hj ↦ (hentry j hj).1, hinc, fun j l hjl hl ↦ ?_⟩
  have hj : j < a := lt_trans hjl hl
  exact hhom _ (hentry j hj).1 _ (hentry l hl).1
    (hentry j hj).2.1 (hentry l hl).2.1 (hinc j l hjl hl)

theorem PairFormulaHomogeneousSequence.exists_mask
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} {θ : FOFormula (p + 3)}
    {v : Fin p → M} {a b c i : M}
    (h : PairFormulaHomogeneousSequence θ v a b c i) :
    ∃ H : M, PairFormulaHomogeneousMask θ v a b H i := by
  obtain ⟨_, hbound, hinc, hhom⟩ := h
  let φ : L2Formula 4 0 := .bdExLt (.var 0)
    (seqAtEqFormula (.var 1) (.var 2) (.var 4) (.var 3))
  have hφ : φ.IsSigma0 := .bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _)
  let w : Fin 3 → M := ![a, b, c]
  have hev (x : M) : φ.Holds (Fin.snoc w x) Fin.elim0 ↔
      ∃ j < a, seqAt b c j = x := by
    simp only [φ, L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var]
    rfl
  obtain ⟨H, hH, hHiff⟩ := exists_bitmask_of_sigma0 hI0 φ hφ w Fin.elim0
    (fun j ↦ j.elim0) b
  have himage : ∀ x < b, bitM H x = 1 ↔ ∃ j < a, seqAt b c j = x :=
    fun x hx ↦ (hHiff x hx).trans (hev x)
  refine ⟨H, hH, cardMask_coded_image hI0 b H b c a hbound hinc himage,
    fun x hx y hy hHx hHy hxy ↦ ?_⟩
  obtain ⟨j, hj, hjx⟩ := (himage x hx).mp hHx
  obtain ⟨l, hl, hly⟩ := (himage y hy).mp hHy
  have hjl : j < l := by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · subst l
      exact (ne_of_lt hxy) (hjx.symm.trans hly)
    · have hyx := hinc l j hlt hj
      rw [hjx, hly] at hyx
      exact lt_asymm hxy hyx
  simpa only [hjx, hly] using hhom j l hjl hl

theorem exists_homogeneousMask_iff_exists_sequence
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) (a b i : M) :
    (∃ H : M, PairFormulaHomogeneousMask θ v a b H i) ↔
      ∃ c : M, PairFormulaHomogeneousSequence θ v a b c i := by
  constructor
  · rintro ⟨H, hH⟩
    exact hH.exists_sequence hI0
  · rintro ⟨c, hc⟩
    exact hc.exists_mask hI0

theorem modelsFRTTwoPairs_iff_sequence (hI0 : ModelsISigma 0 M ∅) (n : ℕ) :
    ModelsFRTTwoPairs n M ↔ ModelsFRTTwoPairsSequence n M := by
  constructor
  · intro h p θ hθ a
    obtain ⟨b, hb⟩ := h θ hθ a
    refine ⟨b, fun v hv ↦ ?_⟩
    obtain ⟨H, i, hi, hH⟩ := hb v hv
    obtain ⟨c, hc⟩ := hH.exists_sequence hI0
    exact ⟨c, i, hi, hc⟩
  · intro h p θ hθ a
    obtain ⟨b, hb⟩ := h θ hθ a
    refine ⟨b, fun v hv ↦ ?_⟩
    obtain ⟨c, i, hi, hc⟩ := hb v hv
    obtain ⟨H, hH⟩ := hc.exists_mask hI0
    exact ⟨H, i, hi, hH⟩

end Pigeonhole_Principle
