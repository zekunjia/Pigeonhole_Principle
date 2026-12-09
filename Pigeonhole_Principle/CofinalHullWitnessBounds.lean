module

public import Pigeonhole_Principle.CofinalHullArithmetic
public import Pigeonhole_Principle.FirstOrderElementary
public import Pigeonhole_Principle.EndExtensionInduction
public import Pigeonhole_Principle.UniformPairFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

theorem IsSigmaElementary.map_mPair {k : ℕ} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (x y : M) :
    e (mPair x y) = mPair (e x) (e y) := by
  let φ : FOFormula 3 := mPairEqFormula (.var 0) (.var 1) (.var 2)
  have hm : FOHolds φ ![x, y, mPair x y] := by
    change (mPairEqFormula _ _ _).Holds _ (emptySetAssignment M)
    rw [holds_mPairEqFormula_iff hM0]
    rfl
  have hn := (he.delta0 (isSigma0_mPairEqFormula _ _ _) ![x, y, mPair x y]).mp hm
  change (mPairEqFormula _ _ _).Holds _ (emptySetAssignment N) at hn
  rw [holds_mPairEqFormula_iff hN0] at hn
  exact hn.symm

private def strongBoundFormula (θ : FOFormula 2) : FOFormula 2 :=
  let ψ : FOFormula 4 := θ.renameVars ![2, 3]
  .bdAllLt (.var 0) (.imp ψ.ex (.bdExLt (.var 1) ψ))

private theorem strongBoundFormula_iff (θ : FOFormula 2)
    (A : Type u) [ExpArith A] (a b : A) :
    FOHolds (strongBoundFormula θ) ![a, b] ↔
      ∀ x < a, (∃ y : A, FOHolds θ ![x, y]) →
        ∃ y < b, FOHolds θ ![x, y] := by
  have hv (x y : A) :
      Fin.snoc (Fin.snoc ![a, b] x) y ∘ (![2, 3] : Fin 2 → Fin 4) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  have hbval (x : A) : (Fin.snoc ![a, b] x : Fin 3 → A) 1 = b := by
    simp [Fin.snoc]
  simp only [FOHolds, strongBoundFormula, L2Formula.holds_bdAllLt,
    L2Formula.holds_imp, L2Formula.holds_ex, L2Formula.holds_bdExLt,
    L2Formula.holds_renameVars, L2Term.eval_var, Matrix.cons_val_zero,
    hbval, hv]

private theorem fullElementary_strongBound {r : ℕ}
    (hM : ModelsFirstOrderISigma (r + 1) M) (he : IsFirstOrderElementary e)
    (θ : FOFormula 2) (hθ : θ.IsPi r) (a : M) :
    ∃ b : M, ∀ x < e a, (∃ y : N, FOHolds θ ![x, y]) →
      ∃ y < e b, FOHolds θ ![x, y] := by
  have hI : ModelsISigma (r + 1) M ∅ := (modelsFirstOrderISigma_iff (r + 1) M).mp hM
  obtain ⟨b, hb⟩ := strongCollection_pi_of_sigma_induction hI θ hθ
    (Fin.elim0 : Fin 0 → M) (emptySetAssignment M) (fun j ↦ j.elim0) a
  have hv (x y : M) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) x) y = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  have hm : FOHolds (strongBoundFormula θ) ![a, b] :=
    (strongBoundFormula_iff θ M a b).mpr (by simpa only [hv] using hb)
  have hn := (he (strongBoundFormula θ) ![a, b]).mp hm
  have heval : e ∘ (![a, b] : Fin 2 → M) = ![e a, e b] := by
    ext i
    fin_cases i <;> rfl
  rw [heval] at hn
  exact ⟨b, (strongBoundFormula_iff θ N (e a) (e b)).mp hn⟩

namespace CofinalHull

variable (he : IsFirstOrderElementary e)

private theorem exists_witness_one {r : ℕ}
    (hM : ModelsFirstOrderISigma (r + 1) M)
    (θ : FOFormula 2) (hθ : θ.IsPi r) (x : CofinalHull (he.sigma 0))
    (hex : ∃ y : N, FOHolds θ ![val (he.sigma 0) x, y]) :
    ∃ y : CofinalHull (he.sigma 0),
      FOHolds θ ![val (he.sigma 0) x, val (he.sigma 0) y] := by
  obtain ⟨a, ha⟩ := exists_old_strict_bound (he.sigma 0) x
  obtain ⟨b, hb⟩ := fullElementary_strongBound hM he θ hθ a
  obtain ⟨y, hy, hθy⟩ := hb _ ha hex
  exact ⟨⟨y, b, hy.le⟩, hθy⟩

private theorem exists_witness_nonempty {r p : ℕ}
    (hM : ModelsFirstOrderISigma (r + 1) M)
    (hN0 : ModelsISigma 0 N ∅)
    (θ : FOFormula (p + 2)) (hθ : θ.IsPi r)
    (v : Fin (p + 1) → CofinalHull (he.sigma 0))
    (hex : ∃ y : N, FOHolds θ (Fin.snoc (val (he.sigma 0) ∘ v) y)) :
    ∃ y : CofinalHull (he.sigma 0),
      FOHolds θ (Fin.snoc (val (he.sigma 0) ∘ v) (val (he.sigma 0) y)) := by
  induction p with
  | zero =>
    have hv (y : N) :
        Fin.snoc (val (he.sigma 0) ∘ v) y = ![val (he.sigma 0) (v 0), y] := by
      ext i
      fin_cases i <;> rfl
    simpa only [hv] using exists_witness_one he hM θ hθ (v 0) (by
      simpa only [hv] using hex)
  | succ p ih =>
    have hKI0 : ModelsISigma 0 (CofinalHull (he.sigma 0)) ∅ :=
      (modelsFirstOrderISigma_iff 0 _).mp
        (modelsFirstOrderISigma_of_initial_elementary
          ((modelsFirstOrderISigma_iff 0 N).mpr hN0)
          (val_isSigmaElementary_zero (he.sigma 0)) (fun x y hy ↦ initial (he.sigma 0) hy))
    obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairArgument.{u} θ hθ
    let v₀ : Fin p → CofinalHull (he.sigma 0) := fun i ↦ v i.castSucc.castSucc
    let x := v (Fin.last p).castSucc
    let y := v (Fin.last (p + 1))
    let q : CofinalHull (he.sigma 0) := mPair x y
    let w : Fin (p + 1) → CofinalHull (he.sigma 0) := Fin.snoc v₀ q
    have hv : v = Fin.snoc (Fin.snoc v₀ x) y := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [y]
      | cast i => cases i using Fin.lastCases <;> simp [v₀, x]
    have hq : val (he.sigma 0) q =
        mPair (val (he.sigma 0) x) (val (he.sigma 0) y) :=
      IsSigmaElementary.map_mPair (val_isSigmaElementary_zero (he.sigma 0)) hKI0 hN0 x y
    have hsem (z : N) :
        FOHolds ψ (Fin.snoc (val (he.sigma 0) ∘ w) z) ↔
          FOHolds θ (Fin.snoc (val (he.sigma 0) ∘ v) z) := by
      rw [hv]
      simp only [w, Fin.comp_snoc, hq]
      simpa only [mUnpair1_mPair hN0, mUnpair2_mPair hN0] using
        hψiff N hN0 (val (he.sigma 0) ∘ v₀)
          (mPair (val (he.sigma 0) x) (val (he.sigma 0) y)) z
    obtain ⟨z, hz⟩ := ih ψ hψ w (by
      obtain ⟨z, hz⟩ := hex
      exact ⟨z, (hsem z).mpr hz⟩)
    exact ⟨z, (hsem (val (he.sigma 0) z)).mp hz⟩

theorem exists_witness {r p : ℕ}
    (hM : ModelsFirstOrderISigma (r + 1) M)
    (hN0 : ModelsISigma 0 N ∅)
    (θ : FOFormula (p + 1)) (hθ : θ.IsPi r)
    (v : Fin p → CofinalHull (he.sigma 0))
    (hex : ∃ y : N, FOHolds θ (Fin.snoc (val (he.sigma 0) ∘ v) y)) :
    ∃ y : CofinalHull (he.sigma 0),
      FOHolds θ (Fin.snoc (val (he.sigma 0) ∘ v) (val (he.sigma 0) y)) := by
  cases p with
  | zero =>
    let w : Fin 0 → M := Fin.elim0
    have hv : val (he.sigma 0) ∘ v = e ∘ w := Subsingleton.elim _ _
    have hn : FOHolds θ.ex (e ∘ w) := by
      simpa only [FOHolds, L2Formula.holds_ex, hv] using hex
    have hm := (he θ.ex w).mpr hn
    rw [FOHolds, L2Formula.holds_ex] at hm
    obtain ⟨y, hy⟩ := hm
    refine ⟨embed (he.sigma 0) y, ?_⟩
    have ht := (he θ (Fin.snoc w y)).mp hy
    simpa only [Fin.comp_snoc, ← hv, val_embed] using ht
  | succ p =>
    exact exists_witness_nonempty he hM hN0 θ hθ v hex

end CofinalHull

end Pigeonhole_Principle
