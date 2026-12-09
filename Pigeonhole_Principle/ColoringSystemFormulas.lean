module

public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.PresentedColorings

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_pairSystemFormula {n p : ℕ}
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (x w : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v x) w) ↔
          mUnpair1 w < 2 ∧ FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v
            (mUnpair1 x)) (mUnpair2 x)) (mUnpair1 w)) (mUnpair2 w)) := by
  let guard : FOFormula (p + 4) :=
    .lt (.var (Fin.last (p + 2)).castSucc) (.add .one .one)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and_sigma0.{u} hρ guard (.lt _ _)
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isPi_pairFold.{u} χ hχ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairArgument.{u} η hη
  refine ⟨ψ, hψ, fun M _ hI0 v x w ↦ ?_⟩
  rw [hψiff M hI0, hηiff M hI0]
  change χ.Holds _ (emptySetAssignment M) ↔ _
  rw [hχiff M]
  simp only [guard, L2Formula.holds_lt, L2Term.eval_var, L2Term.eval_add,
    L2Term.eval_one, Fin.snoc_castSucc, Fin.snoc_last, one_add_one_eq_two]
  exact and_comm

theorem exists_oppositeSystemFormula {n p : ℕ}
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (x w : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v x) w) ↔
          mUnpair2 x < 2 ∧ mUnpair1 w < mUnpair1 (mUnpair2 w) ∧
          bitM (mUnpair1 x) (mUnpair1 w) = 1 ∧
          bitM (mUnpair1 x) (mUnpair1 (mUnpair2 w)) = 1 ∧
          FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v
            (mUnpair1 w)) (mUnpair1 (mUnpair2 w))) (otherColor (mUnpair2 x)))
            (mUnpair2 (mUnpair2 w))) := by
  let tH : L2Term (p + 5) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc
  let ti : L2Term (p + 5) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc
  let tx : L2Term (p + 5) := .var (Fin.last (p + 2)).castSucc.castSucc
  let ty : L2Term (p + 5) := .var (Fin.last (p + 3)).castSucc
  let tz : L2Term (p + 5) := .var (Fin.last (p + 4))
  let σ (tj : L2Term (p + 5)) : Fin (p + 4) → L2Term (p + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (fun j ↦ .var j.castSucc.castSucc.castSucc.castSucc.castSucc) tx) ty) tj) tz
  obtain ⟨χ₀, hχ₀, hχ₀iff⟩ := exists_isPi_imp_sigma0.{u}
    (hρ.substVars (σ .one)) (.eq ti .zero) (.eq _ _)
  obtain ⟨χ₁, hχ₁, hχ₁iff⟩ := exists_isPi_imp_sigma0.{u}
    (hρ.substVars (σ .zero)) (.eq ti .one) (.eq _ _)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and.{u} hχ₀ hχ₁
  let guard : FOFormula (p + 5) := .and (.lt ti (.add .one .one))
    (.and (.lt tx ty) (.and (bitMEqFormula tH tx .one) (bitMEqFormula tH ty .one)))
  have hguard : guard.IsSigma0 := .and (.lt _ _)
    (.and (.lt _ _) (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_bitMEqFormula _ _ _)))
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_and_sigma0.{u} hχ guard hguard
  obtain ⟨η₀, hη₀, hη₀iff⟩ := exists_uniform_isPi_pairFold.{u} θ hθ
  obtain ⟨η₁, hη₁, hη₁iff⟩ := exists_uniform_isPi_pairFold.{u} η₀ hη₀
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairArgument.{u} η₁ hη₁
  refine ⟨ψ, hψ, fun M _ hI0 v x w ↦ ?_⟩
  have hvec (H i a b z : M) (tj : L2Term (p + 5)) :
      (fun j ↦ (σ tj j).eval
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v H) i) a) b) z)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b)
        (tj.eval (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v H) i) a) b) z))) z := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ, tz]
    | cast j => cases j using Fin.lastCases with
      | last => simp [σ]
      | cast j => cases j using Fin.lastCases with
        | last => simp [σ, ty]
        | cast j => cases j using Fin.lastCases <;> simp [σ, tx]
  rw [hψiff M hI0, hη₁iff M hI0, hη₀iff M hI0]
  change θ.Holds _ (emptySetAssignment M) ↔ _
  rw [hθiff M, hχiff M, hχ₀iff M, hχ₁iff M]
  simp only [L2Formula.holds_eq, L2Formula.holds_substVars, hvec,
    guard, tH, ti, tx, ty, L2Formula.holds_and, L2Formula.holds_lt,
    holds_bitMEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_add,
    L2Term.eval_zero, L2Term.eval_one, Fin.snoc_castSucc, Fin.snoc_last,
    one_add_one_eq_two]
  constructor
  · rintro ⟨⟨hzero, hone⟩, hi, hxy, hHx, hHy⟩
    refine ⟨hi, hxy, hHx, hHy, ?_⟩
    rcases eq_zero_or_one_of_lt_two hi with h | h
    · simpa [otherColor, h] using hzero h
    · simpa [otherColor, h] using hone h
  · rintro ⟨hi, hxy, hHx, hHy, hρw⟩
    refine ⟨⟨?_, ?_⟩, hi, hxy, hHx, hHy⟩
    · intro h
      simpa [otherColor, h] using hρw
    · intro h
      simpa [otherColor, h] using hρw

end Pigeonhole_Principle
