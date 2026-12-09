module

public import Pigeonhole_Principle.ResolvedPairTransfer
public import Pigeonhole_Principle.CodedRamseyInMasks
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem resolvedPairClique_exists_homogeneous {n p : ℕ}
    (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M)
    (k B y H a : M) (hk : 0 < k)
    (hclique : PairClique y H (ResolvedPairAt ρ v k B))
    (hsize : ramseyBound 2 a k ≤ cardMask y H) :
    ∃ c : M, ∃ i < k, FormulaHomogeneousSequence ρ.ex v a y c i := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let R : (Fin 2 → M) → Prop := fun w ↦
    ∃ z < B, PairWitness ρ v (mUnpair1 (w 0)) (mUnpair2 (w 0)) (w 1) z
  have hR3 : PiDefinable n (fun w : Fin 3 → M ↦
      PairWitness ρ v (mUnpair1 (w 0)) (mUnpair2 (w 0)) (w 1) (w 2)) :=
    ((pi_pairWitness ρ hρ v).comp
      ![fun w : Fin 3 → M ↦ mUnpair1 (w 0), fun w ↦ mUnpair2 (w 0),
        fun w ↦ w 1, fun w ↦ w 2]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 0)
          · exact .unpairRight hI0 (.var 0)
          · exact .var 1
          · exact .var 2)).congr (fun _ ↦ Iff.rfl)
  have hR : PiDefinable n R := (hR3.bounded_ex hI (.const B)).congr (fun _ ↦ Iff.rfl)
  let D := pairIndexBound y
  obtain ⟨Q, hQ, hQs⟩ := hR.exists_rectangle_truth hI D k
  have hguard : Delta0Definable (fun w : Fin 2 → M ↦ Q w ∧ w 1 < k) :=
    hQ.and ((Delta0Function.var 1).lt (.const k))
  obtain ⟨d, _hd, hds⟩ := hguard.exists_partial_bounded_witnesses hI0 D k
  let f : (Fin 2 → M) → M := fun w ↦ seqAt k d (mPair (w 0) (w 1))
  have hf : Delta0Function f := .seq hI0 (.const k) (.const d)
    (.pair hI0 (.var 0) (.var 1))
  let F : (Fin 2 → M) → M := fun w ↦ if f w < k then f w else 0
  have hF : Delta0Function F := hf.ite (hf.lt (.const k)) (.const 0)
  have hcolor (w : Fin 2 → M) : F w < k := by
    dsimp only [F]
    split_ifs with h
    · exact h
    · exact hk
  have hagree (s t : M) (hst : s < t) (ht : t < y)
      (hsH : bitM H s = 1) (htH : bitM H t = 1) :
      ∃ z < B, PairWitness ρ v s t (F ![s, t]) z := by
    have hq : mPair s t < D := mPair_lt_pairIndexBound hI0 (hst.trans ht).le ht.le
    obtain ⟨i, hi, z, hz, hρz⟩ := hclique s t hst ht hsH htH
    have hri : R ![mPair s t, i] := by
      simpa only [R, Matrix.cons_val_zero, Matrix.cons_val_one,
        mUnpair1_mPair hI0, mUnpair2_mPair hI0] using (show
          ∃ z < B, PairWitness ρ v s t i z from ⟨z, hz, hρz⟩)
    have hsel := hds (mPair s t) hq
      ⟨i, hi.trans (lt_exp2 k), (hQs _ hq i hi).mpr hri, hi⟩
    have hfbound : f ![s, t] < k := hsel.2
    have hff : F ![s, t] = f ![s, t] := by simp only [F, hfbound, ↓reduceIte]
    rw [hff]
    simpa only [R, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      (hQs _ hq _ hsel.2).mp hsel.1
  obtain ⟨i, hi, c, hc, hmembers⟩ :=
    coded_ramsey_in_mask hI0 (by omega : 0 < 2) F hF y H a k hk hcolor hsize
  obtain ⟨hcode, hbound, hinc, hhom⟩ := hc
  refine ⟨c, i, hi, hcode, hbound, hinc, ?_⟩
  intro j hj hja
  let x : Fin 2 → M := fun t ↦ seqAt y c (j t)
  have h01 : j 0 < j 1 := hj (by decide : (0 : Fin 2) < 1)
  obtain ⟨z, _hz, hρz⟩ := hagree (x 0) (x 1) (hinc _ _ h01 (hja 1))
    (hbound _ (hja 1)) (hmembers _ (hja 0)) (hmembers _ (hja 1))
  have hx : ![x 0, x 1] = x := by ext t; fin_cases t <;> rfl
  rw [hx, hhom j hj hja] at hρz
  apply (L2Formula.holds_ex _ _ _).mpr
  refine ⟨z, ?_⟩
  have henv : Fin.snoc (Fin.snoc (Fin.append v x) i) z =
      Fin.append v ![x 0, x 1, i, z] := by
    simp only [← Fin.append_snoc]
    congr 1
    ext t
    fin_cases t <;> rfl
  rw [henv]
  exact hρz

end Pigeonhole_Principle
