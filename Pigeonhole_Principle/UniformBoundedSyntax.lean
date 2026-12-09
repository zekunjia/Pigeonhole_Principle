module

public import Pigeonhole_Principle.CodedPairProductDefinability
public import Pigeonhole_Principle.NaturalFormulaDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniformBounded

open ExpArith

def termSum {m : ℕ} : {r : ℕ} → (Fin r → L2Term m) → L2Term m
  | 0, _ => .zero
  | r + 1, f => .add (f 0) (termSum (fun i : Fin r ↦ f i.succ))

theorem eval_termSum {M : Type*} [ExpArith M] {m r : ℕ}
    (f : Fin r → L2Term m) (v : Fin m → M) :
    (termSum f).eval v = ∑ i, (f i).eval v := by
  induction r with
  | zero => simp [termSum]
  | succ r ih => simp only [termSum, L2Term.eval_add, ih, Fin.sum_univ_succ]

def conjoin {m : ℕ} : {r : ℕ} → (Fin r → FOFormula m) → FOFormula m
  | 0, _ => .eq .zero .zero
  | r + 1, f => .and (f 0) (conjoin (fun i : Fin r ↦ f i.succ))

theorem conjoin_isSigma0 {m r : ℕ} (f : Fin r → FOFormula m)
    (hf : ∀ i, (f i).IsSigma0) : (conjoin f).IsSigma0 := by
  induction r with
  | zero => exact .eq _ _
  | succ r ih => exact .and (hf 0) (ih _ (fun i ↦ hf i.succ))

theorem holds_conjoin {M : Type*} [ExpArith M] {m r : ℕ}
    (f : Fin r → FOFormula m) (v : Fin m → M) :
    FOHolds (conjoin f) v ↔ ∀ i, FOHolds (f i) v := by
  induction r with
  | zero => simp [conjoin, FOHolds]
  | succ r ih =>
    rw [conjoin, FOHolds, L2Formula.holds_and]
    change (FOHolds (f 0) v ∧ FOHolds (conjoin (fun i : Fin r ↦ f i.succ)) v) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro h
      exact ⟨h 0, fun i ↦ h i.succ⟩

def boundedExs {m : ℕ} : (r : ℕ) → L2Term m → FOFormula (m + r) → FOFormula m
  | 0, _, φ => φ
  | r + 1, B, φ => boundedExs r B (.bdExLt (B.rename (Fin.castAdd r)) φ)

theorem boundedExs_isSigma0 {m r : ℕ} (B : L2Term m)
    (φ : FOFormula (m + r)) (hφ : φ.IsSigma0) :
    (boundedExs r B φ).IsSigma0 := by
  induction r with
  | zero => exact hφ
  | succ r ih => exact ih _ (.bdExLt _ hφ)

theorem holds_boundedExs {M : Type*} [ExpArith M] {m r : ℕ}
    (B : L2Term m) (φ : FOFormula (m + r)) (v : Fin m → M) :
    FOHolds (boundedExs r B φ) v ↔
      ∃ w : Fin r → M, (∀ i, w i < B.eval v) ∧ FOHolds φ (Fin.append v w) := by
  induction r with
  | zero =>
    change FOHolds φ v ↔ _
    have henv (w : Fin 0 → M) : Fin.append v w = v := by
      ext i
      exact Fin.append_left v w i
    constructor
    · intro h
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by rwa [henv]⟩
    · rintro ⟨w, _, h⟩
      rwa [henv] at h
  | succ r ih =>
    rw [boundedExs, ih]
    have hv (w : Fin r → M) : Fin.append v w ∘ Fin.castAdd r = v := by
      ext i
      simp
    simp only [FOHolds, L2Formula.holds_bdExLt, L2Term.eval_rename, hv]
    constructor
    · rintro ⟨w, hw, x, hx, hφ⟩
      refine ⟨Fin.snoc w x, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hx
        · exact hw _
      · simpa only [Fin.append_snoc] using hφ
    · rintro ⟨w, hw, hφ⟩
      exact ⟨Fin.init w, fun i ↦ hw i.castSucc, w (Fin.last r), hw _,
        by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hφ⟩

end Pigeonhole_Principle.UniformBounded
