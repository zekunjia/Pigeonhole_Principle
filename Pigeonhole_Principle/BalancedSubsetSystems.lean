module

public import Pigeonhole_Principle.BalancedSubsetConcentration
public import Pigeonhole_Principle.GraphSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {n p : ℕ}

namespace BalancedSubset

theorem Family.exists_system (hI : ModelsFirstOrderISigma n M) {h : M}
    (F : Family h) (hh : 0 < h) (T : WitnessSystem n M)
    (hTb : T.bound = 2 * h) (hTfull : ∀ x < 2 * h, T.Mem x)
    (hT : T.Total)
    (hstage : ∀ W D, T.IsStage W D → cardMask T.bound D ≤ h) :
    ∃ S : WitnessSystem n M,
      S.bound = F.size ∧ (∀ e, S.Mem e ↔ e < F.size) ∧ S.Total ∧
      S.HalfConcentrated ∧
      (∀ W D, S.IsStage W D → cardMask S.bound D < F.size) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let R : M → M → Prop := fun e z ↦ mUnpair1 z < 2 * h ∧
    bitM (F.entry e) (mUnpair1 z) = 1 ∧ T.Rel (mUnpair1 z) (mUnpair2 z)
  have he : Delta0Function (fun w : Fin 2 → M ↦ F.entry (w 0)) :=
    (F.entry_definable hI0).comp ![fun w : Fin 2 → M ↦ w 0]
      (by intro i; fin_cases i; exact .var 0)
  have hp : Delta0Definable (fun w : Fin 2 → M ↦
      mUnpair1 (w 1) < 2 * h ∧ bitM (F.entry (w 0)) (mUnpair1 (w 1)) = 1) :=
    ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.const (2 * h))).and
      ((Delta0Function.bit hI0 he (.unpairLeft hI0 (.var 1))).eq (.const 1))
  have hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)) := by
    have hrel := T.pi_relation.comp
      ![fun w : Fin 2 → M ↦ mUnpair1 (w 1), fun w ↦ mUnpair2 (w 1)]
      (by intro i; fin_cases i
          · exact .unpairLeft hI0 (.var 1)
          · exact .unpairRight hI0 (.var 1))
    exact (hrel.and_delta0 hp).congr (fun _ ↦ by
      change (T.Rel _ _ ∧ (_ ∧ _)) ↔ (_ ∧ _ ∧ T.Rel _ _)
      tauto)
  obtain ⟨A, hA, hAc, hAs⟩ := exists_full_mask hI0 F.size
  obtain ⟨S, hSb, hSa, hSR⟩ := WitnessSystem.exists_of_pi hR F.size A hA
  have hfull (e : M) : S.Mem e ↔ e < F.size := by
    change (e < S.bound ∧ bitM S.code e = 1) ↔ e < F.size
    rw [hSb, hSa]
    exact ⟨And.left, fun he ↦ ⟨he, hAs e he⟩⟩
  have hhit (x : M) (hx : x < 2 * h) : ∃ z, ∀ e < F.size,
      bitM (F.entry e) x = 1 → S.Rel e z := by
    obtain ⟨w, hw⟩ := hT x (hTfull x hx)
    refine ⟨mPair x w, fun e _he hbit ↦ (hSR e _).mpr ?_⟩
    simpa only [R, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ⟨hx, hbit, hw⟩
  refine ⟨S, hSb, hfull, ?_, F.halfConcentrated_of_hits hI hh S
    (fun e he ↦ (hfull e).mp he) hhit, ?_⟩
  · intro e he
    have he' := (hfull e).mp he
    have hpos : 0 < cardMask (2 * h) (F.entry e) := by
      exact (F.entry_card e he').symm ▸ hh
    obtain ⟨x, hx, hbit, _hrank⟩ := exists_bit_at_rank hI0 (2 * h) (F.entry e) 0 hpos
    obtain ⟨z, hz⟩ := hhit x hx
    exact ⟨z, hz e he' hbit⟩
  · intro W D hD
    obtain ⟨J, hJ⟩ := T.stage_exists hI W
    have hJcard : cardMask (2 * h) J ≤ h := by simpa only [hTb] using hstage W J hJ
    obtain ⟨e, he, hmiss⟩ := F.exists_missed hI0 J hJcard
    have heS : e < S.bound := hSb.symm ▸ he
    have hDz : bitM D e = 0 := by
      rcases bitM_eq_zero_or_one hI0 D e with hzero | hone
      · exact hzero
      · obtain ⟨z, hz, hSz⟩ := ((hD.2 e heS).mp hone).2
        obtain ⟨hx, hbit, hTz⟩ := (hSR e z).mp hSz
        have hmem := hTfull _ hx
        have hJx : bitM J (mUnpair1 z) = 1 := (hJ.2 _ hmem.1).mpr
          ⟨hmem.2, mUnpair2 z, lt_of_le_of_lt (mUnpair2_le hI0 z) hz, hTz⟩
        exact (hmiss _ hx hbit hJx).elim
    have hproper := cardMask_lt_of_proper_subset hI0 S.bound D S.code hD.1
      (fun x hx hbit ↦ ((hD.2 x hx).mp hbit).1) e heS
      ((hfull e).mpr he).2 hDz
    simpa only [hSb, hSa, hAc] using hproper

private theorem mem_of_full_card (hI0 : ModelsISigma 0 M ∅)
    (S : WitnessSystem n M) (hcard : cardMask S.bound S.code = S.bound)
    (x : M) (hx : x < S.bound) : S.Mem x := by
  refine ⟨hx, ?_⟩
  rcases bitM_eq_zero_or_one hI0 S.code x with hzero | hone
  · obtain ⟨A, _hA, hAc, hAs⟩ := exists_full_mask hI0 S.bound
    have hlt := cardMask_lt_of_proper_subset hI0 S.bound S.code A S.code_lt
      (fun t ht _ ↦ hAs t ht) x hx (hAs x hx) hzero
    rw [hcard, hAc] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hone

end BalancedSubset

theorem exists_balancedSubsetSystem_of_formulaInjection
    (hI : ModelsFirstOrderISigma n M) (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) (v : Fin p → M) (h : M) (hh : 0 < h)
    (hinj : FormulaInjection θ v (2 * h) h) :
    ∃ b : M, 0 < b ∧ ∃ S : WitnessSystem n M,
      S.bound = b + 1 ∧ (∀ e, S.Mem e ↔ e < b + 1) ∧ S.Total ∧
      S.HalfConcentrated ∧
      (∀ W D, S.IsStage W D → cardMask S.bound D ≤ b) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨T, hTb, hTc, hT, hval, hinjective⟩ :=
    exists_graphSystem_of_formulaInjection hI0 θ hθ v (2 * h) h hinj
  have hTfull (x : M) (hx : x < 2 * h) : T.Mem x :=
    BalancedSubset.mem_of_full_card hI0 T (hTc.trans hTb.symm) x (hTb.symm ▸ hx)
  have hstages (W D : M) (hD : T.IsStage W D) : cardMask T.bound D ≤ h :=
    stage_card_le_of_witness_injection hI T mUnpair1 (Delta0Function.unpair1 hI0)
      h hval hinjective hD
  obtain ⟨F⟩ := BalancedSubset.exists_family hI0 h hh
  obtain ⟨S, hSb, hfull, hSt, hSc, hstage⟩ := F.exists_system hI hh T hTb hTfull hT hstages
  have hOne : (1 : M) ≤ F.size := le_trans (le_of_lt one_lt_two) F.size_two
  obtain ⟨b, hb⟩ := exists_add_of_le hOne
  have hsize : F.size = b + 1 := by simpa only [add_comm] using hb
  have hbpos : 0 < b := by
    have htwo : (1 : M) + 1 ≤ b + 1 := by
      simpa only [one_add_one_eq_two, ← hsize] using F.size_two
    exact lt_of_lt_of_le zero_lt_one (add_le_add_iff_right 1 |>.mp htwo)
  refine ⟨b, hbpos, S, hSb.trans hsize, ?_, hSt, hSc, ?_⟩
  · intro e
    simpa only [hsize] using hfull e
  · intro W D hD
    apply lt_add_one_iff.mp
    simpa only [hsize] using hstage W D hD

end Pigeonhole_Principle
