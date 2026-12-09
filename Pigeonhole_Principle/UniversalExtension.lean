module

public import Pigeonhole_Principle.UniversalWitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {n p : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

def HasEveryInputWPHPExtension (n : ℕ) (ρ : FOFormula (p + 2)) (v : Fin p → M) : Prop :=
  ∃ (N : Type u) (arith : ExpArith N),
    let _ : ExpArith N := arith
    ∃ (e : M → N) (_he : IsSigmaElementary (n + 2) e),
      ModelsFirstOrderISigma (n + 1) N ∧ ModelsWPHP (n + 2) N ∧
      FormulaEveryInputHasWitness ρ (e ∘ v)

theorem HC_of_formulaEveryInput
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    {e : M → N} (he : IsSigmaElementary (n + 2) e)
    (hW : ModelsWPHP (n + 2) N)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (ht : FormulaEveryInputHasWitness ρ (e ∘ v)) :
    HalfConcentratedOnAllIntervals ρ hρ v := by
  intro b _hb A hA _hfull
  let S := intervalSystem ρ hρ v b A hA
  have htotal : (S.map he).Total := fun x _ ↦ ht x
  exact (concentration_of_total_in_weakPigeonhole_extension hM hN he hW S htotal).1

theorem HC_of_hasEveryInputWPHPExtension
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (h : HasEveryInputWPHPExtension n ρ v) :
    HalfConcentratedOnAllIntervals ρ hρ v := by
  obtain ⟨N, arith, e, he, hN, hW, ht⟩ := h
  let _ : ExpArith N := arith
  exact HC_of_formulaEveryInput hM hN he hW ρ hρ v ht

theorem formulaEveryInput_of_HC
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    {e : M → N} (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e)
    (hpres : ∀ S : WitnessSystem (n + 1) M,
      S.Concentrated → (S.map he).Concentrated)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (hHC : HalfConcentratedOnAllIntervals ρ hρ v) :
    FormulaEveryInputHasWitness ρ (e ∘ v) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  intro x
  obtain ⟨a, hxa⟩ := hcof x
  have hp : 0 < a + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one a)
  have hxb : x < e (a + 1) := lt_of_le_of_lt hxa
    ((he.lt_iff a (a + 1)).mp (ExpArith.lt_add_one a))
  obtain ⟨A, hA⟩ := exists_fullIntervalCode hM0 (a + 1)
  let S := intervalSystem ρ hρ v (a + 1) A hA.1
  have hs : S.HalfConcentrated := hHC (a + 1) hp A hA.1 hA.2
  have ht := (hpres S (hs.concentrated hM0)).total hN0
  exact ht x ((intervalSystem_map_mem_iff he hM0 hN0 ρ hρ v hA x).mpr hxb)

theorem HC_iff_formulaEveryInput_of_wphp
    (hM : ModelsFirstOrderISigma (n + 1) M) (hW : ModelsWPHP (n + 2) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) :
    HalfConcentratedOnAllIntervals ρ hρ v ↔ FormulaEveryInputHasWitness ρ v := by
  constructor
  · exact HalfConcentratedOnAllIntervals.total ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)
  · intro ht
    exact HC_of_formulaEveryInput hM hM (IsSigmaElementary.refl (n + 2)) hW ρ hρ v ht

theorem universal_missing_input_bound
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (hnot : ¬ HalfConcentratedOnAllIntervals ρ hρ v) :
    ∃ b : M, 0 < b ∧
      ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
        (e : M → N) (_he : IsSigmaElementary (n + 2) e) (_hW : ModelsWPHP (n + 2) N),
        ∃ x : N, x < e b ∧
          ∀ z : N, ¬ FOHolds ρ (Fin.snoc (Fin.snoc (e ∘ v) x) z) := by
  classical
  unfold HalfConcentratedOnAllIntervals at hnot
  push Not at hnot
  obtain ⟨b, hb, A, hA, _hfull, hhalf⟩ := hnot
  refine ⟨b, hb, fun N _ hN e he hW ↦ ?_⟩
  obtain ⟨x, hx, hnone⟩ := exists_element_without_witness_of_not_half_concentrated hM hN he hW
    (intervalSystem ρ hρ v b A hA) hhalf
  exact ⟨x, hx.1, hnone⟩

variable [Countable M]

theorem universal_extension_core
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    ∃ (K : Type u) (arith : ExpArith K),
      let _ : ExpArith K := arith
      ∃ (e : M → K) (_he : IsSigmaElementary (n + 2) e),
        Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧ ModelsWPHP (n + 2) K ∧
        IsCofinalMap e ∧ (∀ I ∈ cuts, LeavesCutUnfilled e I) ∧
        ∀ {p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M),
          (FormulaEveryInputHasWitness ρ (e ∘ v) ↔ HasEveryInputWPHPExtension n ρ v) ∧
          (FormulaEveryInputHasWitness ρ (e ∘ v) ↔ HalfConcentratedOnAllIntervals ρ hρ v) := by
  let systems : Set (WitnessSystem (n + 1) M) := {S | S.HalfConcentrated}
  obtain ⟨K, arith, e, he, hKcount, hK, hW, hcof, hsystems, hCut⟩ :=
    exists_common_extension_of_half_concentrated_systems hM systems cuts hcount hcuts (fun _ hS ↦ hS)
  let _ : ExpArith K := arith
  have hpres : ∀ S : WitnessSystem (n + 1) M,
      S.Concentrated → (S.map he).Concentrated :=
    fun S hS ↦ (hsystems S hS.halfConcentrated).1
  refine ⟨K, arith, e, he, hKcount, hK, hW, hcof, hCut, fun {p} ρ hρ v ↦ ?_⟩
  have hHC : FormulaEveryInputHasWitness ρ (e ∘ v) ↔
      HalfConcentratedOnAllIntervals ρ hρ v :=
    ⟨HC_of_formulaEveryInput hM hK he hW ρ hρ v,
      formulaEveryInput_of_HC hM hK he hcof hpres ρ hρ v⟩
  refine ⟨⟨fun ht ↦ ⟨K, arith, e, he, hK, hW, ht⟩, ?_⟩, hHC⟩
  intro h
  exact hHC.mpr (HC_of_hasEveryInputWPHPExtension hM ρ hρ v h)

end Pigeonhole_Principle
