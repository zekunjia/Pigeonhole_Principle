module

public import Pigeonhole_Principle.GraphSystems
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

structure InjectionStageFamily (φ : FOFormula (p + 3)) (v : Fin p → M) (h : M) where
  mask : M → M
  mask_lt : ∀ W, mask W < exp2 (2 * h)
  card_le : ∀ W, cardMask (2 * h) (mask W) ≤ h
  exact : ∀ W x, x < 2 * h → (bitM (mask W) x = 1 ↔
    ∃ t < W, mUnpair1 t < h ∧
      FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 t)) (mUnpair2 t)))

theorem exists_injectionStageFamily (hI : ModelsFirstOrderISigma n M)
    (φ : FOFormula (p + 3)) (hφ : φ.IsPi n) (v : Fin p → M) (h : M)
    (hinj : FormulaInjection φ.ex v (2 * h) h) :
    Nonempty (InjectionStageFamily φ v h) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let R : M → M → Prop := fun x t ↦ mUnpair1 t < h ∧
    FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 t)) (mUnpair2 t))
  have hφPi : PiDefinable n (fun w : Fin 3 → M ↦
      FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    refine (PiDefinable.of_formula_params (p := p) (q := 3) φ hφ v).congr fun w ↦ ?_
    have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw, append_three]
    rfl
  have hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)) := by
    have hc := hφPi.comp
      ![fun w : Fin 2 → M ↦ w 0, fun w ↦ mUnpair1 (w 1), fun w ↦ mUnpair2 (w 1)]
      (by intro i; fin_cases i
          · exact Delta0Function.var 0
          · exact Delta0Function.unpairLeft hI0 (.var 1)
          · exact Delta0Function.unpairRight hI0 (.var 1))
    exact (hc.and_delta0 ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.const h))).congr
      (fun _ ↦ and_comm)
  obtain ⟨A, hA, _, hfull⟩ := exists_full_mask hI0 (2 * h)
  obtain ⟨S, hSB, hSA, hSR⟩ := WitnessSystem.exists_of_pi hR (2 * h) A hA
  have hbound : ∀ x, S.Mem x → ∀ t, S.Rel x t → mUnpair1 t < h :=
    fun x _ t ht ↦ ((hSR x t).mp ht).1
  have hinject : ∀ x, S.Mem x → ∀ x', S.Mem x' → ∀ t t',
      S.Rel x t → S.Rel x' t' → mUnpair1 t = mUnpair1 t' → x = x' := by
    intro x hx x' hx' t t' ht ht' heq
    obtain ⟨hy, hmat⟩ := (hSR x t).mp ht
    obtain ⟨hy', hmat'⟩ := (hSR x' t').mp ht'
    have hgraph : FOHolds φ.ex (Fin.snoc (Fin.snoc v x) (mUnpair1 t)) := by
      rw [FOHolds, L2Formula.holds_ex]
      exact ⟨mUnpair2 t, hmat⟩
    have hgraph' : FOHolds φ.ex (Fin.snoc (Fin.snoc v x') (mUnpair1 t')) := by
      rw [FOHolds, L2Formula.holds_ex]
      exact ⟨mUnpair2 t', hmat'⟩
    exact (hinj.2 x (hSB ▸ hx.1) x' (hSB ▸ hx'.1)
      (mUnpair1 t) hy (mUnpair1 t') hy' hgraph hgraph').mpr heq
  choose D hD using fun W : M ↦ S.stage_exists hI W
  refine ⟨⟨D, ?_, ?_, ?_⟩⟩
  · intro W
    simpa only [hSB] using (hD W).1
  · intro W
    simpa only [hSB] using stage_card_le_of_witness_injection hI S mUnpair1
      (Delta0Function.unpair1 hI0) h hbound hinject (hD W)
  · intro W x hx
    have hxS : x < S.bound := hSB.symm ▸ hx
    rw [(hD W).2 x hxS]
    have hbit : bitM S.code x = 1 := hSA.symm ▸ hfull x hx
    simp only [hbit, true_and]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ hSR x t

namespace InjectionStageFamily

theorem mono {φ : FOFormula (p + 3)} {v : Fin p → M} {h : M}
    (A : InjectionStageFamily φ v h) (W V : M) (hWV : W ≤ V)
    (x : M) (hx : x < 2 * h) (hbit : bitM (A.mask W) x = 1) :
    bitM (A.mask V) x = 1 := by
  obtain ⟨t, ht, hrest⟩ := (A.exact W x hx).mp hbit
  exact (A.exact V x hx).mpr ⟨t, lt_of_lt_of_le ht hWV, hrest⟩

theorem contains_matrix (hI0 : ModelsISigma 0 M ∅)
    {φ : FOFormula (p + 3)} {v : Fin p → M} {h : M}
    (A : InjectionStageFamily φ v h) {x y z W : M}
    (hx : x < 2 * h) (hy : y < h) (hz : z < W)
    (hmat : FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z)) :
    bitM (A.mask (pairIndexBound (h + W))) x = 1 := by
  apply (A.exact _ x hx).mpr
  refine ⟨mPair y z, mPair_lt_pairIndexBound hI0
    (le_trans hy.le le_self_add) (le_trans hz.le le_add_self), ?_⟩
  simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hy hmat

end InjectionStageFamily

end Pigeonhole_Principle
