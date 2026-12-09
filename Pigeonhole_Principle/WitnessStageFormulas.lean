module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Pigeonhole_Principle.Hierarchy

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

def StageSoundness {M : Type*} [ExpArith M] {p : ℕ}
    (ρ : FOFormula (p + 2)) (v : Fin p → M) (a D W K c : M) : Prop :=
  ∀ x < a, bitM D x = 1 → seqAt K c x < W ∧
    FOHolds ρ (Fin.snoc (Fin.snoc v x) (seqAt K c x))

def StageCompleteness {M : Type*} [ExpArith M] {p : ℕ}
    (ρ : FOFormula (p + 2)) (v : Fin p → M) (a A D W : M) : Prop :=
  ∀ x < a, bitM A x = 1 → ∀ z < W,
    FOHolds ρ (Fin.snoc (Fin.snoc v x) z) → bitM D x = 1

theorem exists_stageSoundness_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 5), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (a D W K c : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) D) W) K) c) ↔
          StageSoundness ρ v a D W K c := by
  let ren : Fin (p + 2) → Fin (p + 7) :=
    Fin.snoc (Fin.snoc (fun i ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 5)).castSucc) (Fin.last (p + 6))
  let tx : L2Term (p + 7) := .var (Fin.last (p + 5)).castSucc
  let tz : L2Term (p + 7) := .var (Fin.last (p + 6))
  let ta : L2Term (p + 7) :=
    .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tD : L2Term (p + 7) :=
    .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc.castSucc
  let tW : L2Term (p + 7) :=
    .var (Fin.last (p + 2)).castSucc.castSucc.castSucc.castSucc
  let tK : L2Term (p + 7) := .var (Fin.last (p + 3)).castSucc.castSucc.castSucc
  let tc : L2Term (p + 7) := .var (Fin.last (p + 4)).castSucc.castSucc
  let guard : FOFormula (p + 7) :=
    .and (.lt tx ta) (.and (bitMEqFormula tD tx .one) (seqAtEqFormula tK tc tx tz))
  have hguard : guard.IsSigma0 :=
    .and (.lt _ _) (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and_sigma0.{u}
    (hρ.renameVars ren) (.lt tz tW) (.lt _ _)
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_imp_sigma0.{u} hχ guard hguard
  refine ⟨θ.all.all, (isPi_mono (Nat.le_succ n) hθ).all.all, ?_⟩
  intro M _ hI0 v a D W K c
  simp only [FOHolds, L2Formula.holds_all]
  simp_rw [hθiff M, hχiff M]
  simp only [guard, tx, tz, ta, tD, tW, tK, tc,
    L2Formula.holds_and, L2Formula.holds_lt,
    holds_bitMEqFormula_iff hI0, holds_seqAtEqFormula_iff hI0,
    L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc]
  have henv (x z : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) D) W)
        K) c) x) z ∘ ren = Fin.snoc (Fin.snoc v x) z := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ren]
    | cast i => cases i using Fin.lastCases <;> simp [ren]
  simp only [henv]
  constructor
  · intro h x hx hD
    have ht := h x (seqAt K c x) ⟨hx, hD, rfl⟩
    exact ⟨ht.2, ht.1⟩
  · intro h x z ⟨hx, hD, hz⟩
    rw [← hz]
    exact ⟨(h x hx hD).2, (h x hx hD).1⟩

theorem exists_stageCompleteness_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 4), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (a A D W : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) D) W) ↔
          StageCompleteness ρ v a A D W := by
  let ren : Fin (p + 2) → Fin (p + 6) :=
    Fin.snoc (Fin.snoc (fun i ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 4)).castSucc) (Fin.last (p + 5))
  let tx : L2Term (p + 6) := .var (Fin.last (p + 4)).castSucc
  let tz : L2Term (p + 6) := .var (Fin.last (p + 5))
  let ta : L2Term (p + 6) :=
    .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 6) :=
    .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc
  let tD : L2Term (p + 6) := .var (Fin.last (p + 2)).castSucc.castSucc.castSucc
  let tW : L2Term (p + 6) := .var (Fin.last (p + 3)).castSucc.castSucc
  let guard : FOFormula (p + 6) := .and (.lt tx ta)
    (.and (bitMEqFormula tA tx .one) (.and (.lt tz tW) (bitMEqFormula tD tx .one).not))
  have hguard : guard.IsSigma0 := .and (.lt _ _)
    (.and (isSigma0_bitMEqFormula _ _ _) (.and (.lt _ _) (isSigma0_bitMEqFormula _ _ _).not))
  obtain ⟨χ, hχ, hχiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} (hρ.renameVars ren)
  obtain ⟨θ, hθ, hθiff⟩ := exists_isSigma_imp_sigma0.{u} hχ guard hguard
  refine ⟨θ.all.all, (L2Formula.IsPi.of_isSigma hθ).all.all, ?_⟩
  intro M _ hI0 v a A D W
  simp only [FOHolds, L2Formula.holds_all]
  simp_rw [hθiff M, hχiff M]
  simp only [guard, tx, tz, ta, tA, tD, tW,
    L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_not,
    holds_bitMEqFormula_iff hI0, L2Formula.holds_renameVars,
    L2Term.eval_var, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
  have henv (x z : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) D) W) x) z ∘
        ren = Fin.snoc (Fin.snoc v x) z := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ren]
    | cast i => cases i using Fin.lastCases <;> simp [ren]
  simp only [henv]
  constructor
  · intro h x hx hA z hz hρxz
    by_contra hD
    exact h x z ⟨hx, hA, hz, hD⟩ hρxz
  · intro h x z ⟨hx, hA, hz, hD⟩ hρxz
    exact hD (h x hx hA z hz hρxz)

namespace IsSigmaElementary

variable {M N : Type u} [ExpArith M] [ExpArith N]
  {n p : ℕ} {e : M → N}

theorem stageSoundness_transfer (he : IsSigmaElementary (n + 1) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (v : Fin p → M) (a D W K c : M) :
    StageSoundness ρ v a D W K c ↔
      StageSoundness ρ (e ∘ v) (e a) (e D) (e W) (e K) (e c) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_stageSoundness_formula.{u} ρ hρ
  have h := he.pi hψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) D) W) K) c)
  have henv :
      e ∘ Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) D) W) K) c =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (e ∘ v) (e a)) (e D)) (e W))
        (e K)) (e c) := by
    simp only [Fin.comp_snoc]
  rw [henv, hψiff M hM0, hψiff N hN0] at h
  exact h

theorem stageCompleteness_transfer (he : IsSigmaElementary (n + 1) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (v : Fin p → M) (a A D W : M) :
    StageCompleteness ρ v a A D W ↔
      StageCompleteness ρ (e ∘ v) (e a) (e A) (e D) (e W) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_stageCompleteness_formula.{u} ρ hρ
  have h := he.pi hψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) D) W)
  have henv : e ∘ Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) D) W =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (e ∘ v) (e a)) (e A)) (e D)) (e W) := by
    simp only [Fin.comp_snoc]
  rw [henv, hψiff M hM0, hψiff N hN0] at h
  exact h

theorem codedSubset_transfer {k : ℕ} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (a D A : M) :
    (∀ x < a, bitM D x = 1 → bitM A x = 1) ↔
      (∀ x < e a, bitM (e D) x = 1 → bitM (e A) x = 1) := by
  let ψ : FOFormula 3 := .bdAllLt (.var 0)
    (.imp (bitMEqFormula (.var (1 : Fin 3).castSucc) (.var (Fin.last 3)) .one)
      (bitMEqFormula (.var (2 : Fin 3).castSucc) (.var (Fin.last 3)) .one))
  have hψ : ψ.IsSigma0 := .bdAllLt _
    (.imp (isSigma0_bitMEqFormula _ _ _) (isSigma0_bitMEqFormula _ _ _))
  have h := he.delta0 hψ ![a, D, A]
  simpa only [ψ, FOHolds, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
    holds_bitMEqFormula_iff hM0, holds_bitMEqFormula_iff hN0,
    L2Term.eval_var, L2Term.eval_one, Function.comp_apply,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

end IsSigmaElementary

end Pigeonhole_Principle
