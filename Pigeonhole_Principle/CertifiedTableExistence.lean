module

public import Pigeonhole_Principle.CertifiedTableExactness
public import Pigeonhole_Principle.UnpairDefinability
public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_exactWitnessTable {n p : ℕ}
    (hI : ModelsFirstOrderISigma n M) (ρ : FOFormula (p + 2))
    (hρ : ρ.IsPi n) (v : Fin p → M) (a A W : M) :
    ∃ T : M, ExactWitnessTable ρ v a A W T := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hρdef : PiDefinable n (fun w : Fin 2 → M ↦
      FOHolds ρ (Fin.snoc (Fin.snoc v (w 0)) (w 1))) := by
    refine (PiDefinable.of_formula_params (q := 2) ρ hρ v).congr fun w ↦ ?_
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, append_two]
    rfl
  have hdecoded := hρdef.comp
    ![fun w : Fin 1 → M ↦ mUnpair1 (w 0), fun w ↦ mUnpair2 (w 0)]
    (by intro i; fin_cases i
        · exact Delta0Function.unpair1 hI0
        · exact Delta0Function.unpair2 hI0)
  have hguard : Delta0Definable (fun w : Fin 1 → M ↦
      mUnpair1 (w 0) < a ∧ bitM A (mUnpair1 (w 0)) = 1 ∧ mUnpair2 (w 0) < W) :=
    ((Delta0Function.unpair1 hI0).lt (.const a)).and
      (((Delta0Function.bit hI0 (.const A) (.unpair1 hI0)).eq (.const 1)).and
        ((Delta0Function.unpair2 hI0).lt (.const W)))
  obtain ⟨T, hT, hbits⟩ := (hdecoded.and_delta0 hguard).exists_bitmask hI (tableBound a W)
  refine ⟨T, ⟨hT, ?_⟩, ?_⟩
  · intro q hq hbit
    obtain ⟨_, hx, hA, hz⟩ := (hbits q hq).mp hbit
    exact ⟨mUnpair1 q, hx, mUnpair2 q, hz, hA, mPair_mUnpair hI0 q⟩
  · intro x hx hA z hz
    have h := hbits (mPair x z) (mPair_lt_tableBound hI0 hx hz)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hx, hA, hz, and_true] using h

theorem pi_negativeCertificate {n p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    (α : FOFormula (p + 3)) (hα : α.IsPi n) (v : Fin p → M) :
    PiDefinable n (fun w : Fin 2 → M ↦
      FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v (mUnpair1 (w 0)))
        (mUnpair2 (w 0))) (w 1))) := by
  have hαdef : PiDefinable n (fun w : Fin 3 → M ↦
      FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    refine (PiDefinable.of_formula_params (q := 3) α hα v).congr fun w ↦ ?_
    have hw : w = Fin.snoc (Fin.snoc ![w 0] (w 1)) (w 2) := by
      ext i; fin_cases i <;> rfl
    rw [hw, Fin.append_snoc, Fin.append_snoc, Fin.append_right_eq_snoc]
    rfl
  exact hαdef.comp
    ![fun w : Fin 2 → M ↦ mUnpair1 (w 0), fun w ↦ mUnpair2 (w 0), fun w ↦ w 1]
    (by intro i; fin_cases i
        · exact Delta0Function.unpairLeft hI0 (.var 0)
        · exact Delta0Function.unpairRight hI0 (.var 0)
        · exact Delta0Function.var 1)

theorem exists_certifiedTable {n p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (α : FOFormula (p + 3)) (hα : α.IsPi n) (v : Fin p → M)
    (hneg : ∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))
    (a A W : M) : ∃ T C : M, CertifiedTable ρ α v a A W T C := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨T, hT⟩ := exists_exactWitnessTable hI ρ hρ v a A W
  have hguard : Delta0Definable (fun w : Fin 2 → M ↦
      mUnpair1 (w 0) < a ∧ bitM A (mUnpair1 (w 0)) = 1 ∧
      mUnpair2 (w 0) < W ∧ bitM T (w 0) ≠ 1) :=
    ((Delta0Function.unpairLeft hI0 (.var 0)).lt (.const a)).and
      (((Delta0Function.bit hI0 (.const A) (.unpairLeft hI0 (.var 0))).eq (.const 1)).and
        (((Delta0Function.unpairRight hI0 (.var 0)).lt (.const W)).and
          ((Delta0Function.bit hI0 (.const T) (.var 0)).eq (.const 1)).not))
  have hcert := (pi_negativeCertificate hI0 α hα v).guard_delta0 hguard
  obtain ⟨K, c, hrow⟩ := hcert.exists_coded_witnesses (q := 0) hI ![] (tableBound a W) (by
    intro q _hq
    by_cases hg : mUnpair1 q < a ∧ bitM A (mUnpair1 q) = 1 ∧
        mUnpair2 q < W ∧ bitM T q ≠ 1
    · have hn : ¬ FOHolds ρ (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) := by
        intro hr
        have hb := (hT.2 _ hg.1 hg.2.1 _ hg.2.2.1).mpr hr
        rw [mPair_mUnpair hI0 q] at hb
        exact hg.2.2.2 hb
      obtain ⟨t, ht⟩ := (hneg _ _).mp hn
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ (hg h).elim⟩)
  refine ⟨T, exp2 K, hT.1, fun x hx hA z hz ↦ ⟨(hT.2 x hx hA z hz).mp, ?_⟩⟩
  intro hmissing
  have ht := hrow (mPair x z) (mPair_lt_tableBound hI0 hx hz)
  change (mUnpair1 (mPair x z) < a ∧ bitM A (mUnpair1 (mPair x z)) = 1 ∧
    mUnpair2 (mPair x z) < W ∧ bitM T (mPair x z) ≠ 1 →
      FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v (mUnpair1 (mPair x z)))
        (mUnpair2 (mPair x z))) (seqAt K c (mPair x z)))) at ht
  simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] at ht
  exact ⟨seqAt K c (mPair x z), seqAt_lt hI0 K c (mPair x z), ht ⟨hx, hA, hz, hmissing⟩⟩

end Pigeonhole_Principle
