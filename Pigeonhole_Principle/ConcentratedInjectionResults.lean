module

public import Pigeonhole_Principle.PresentedInjectionSystems
public import Pigeonhole_Principle.ComparisonBoundsAndPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem ModelsHalfConcentratedPHP.excludes_intervalSystem
    (hS : ModelsHalfConcentratedPHP n M) (hI : ModelsFirstOrderISigma n M)
    (b : M) (hb : 0 < b) (S : WitnessSystem n M)
    (hdom : ∀ x : M, S.Mem x ↔ x < b + 1) (hhalf : S.HalfConcentrated)
    (hstage : ∀ W D : M, S.IsStage W D → cardMask S.bound D ≤ b) : False := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hTotal : S.Total := hhalf.total hI0
  obtain ⟨T, _hTb, _hTc, hMem, hT, hThalf, hRank⟩ :=
    exists_concentrated_rankSystem hI S hTotal hhalf
  have ht : ∀ x < S.bound, bitM S.code x = 1 → ∃ z, S.Rel x z :=
    fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩
  have hStages : ∀ W : M, ∃ D : M,
      (∀ x < S.bound, bitM D x = 1 ↔ bitM S.code x = 1 ∧ ∃ z < W, S.Rel x z) ∧
        cardMask S.bound D ≤ b := by
    intro W
    obtain ⟨D, hD⟩ := S.stage_exists hI W
    exact ⟨D, hD.2, hstage W D hD⟩
  have hbound : ∀ x, T.Mem x → ∀ z, T.Rel x z → mUnpair1 z < b := by
    intro x hx z hz
    rw [hRank x hx z hz]
    exact witnessRank_lt_of_stage_bound hI S.pi_relation ht hStages
      ((hMem x).mp hx).1 ((hMem x).mp hx).2
  have hfun : ∀ x, T.Mem x → ∀ x', T.Mem x' → ∀ z z',
      T.Rel x z → T.Rel x' z' → (x = x' ↔ mUnpair1 z = mUnpair1 z') := by
    intro x hx x' hx' z z' hz hz'
    rw [hRank x hx z hz, hRank x' hx' z' hz']
    constructor
    · exact fun heq ↦ congrArg (witnessRank hI S.pi_relation S.bound S.code ht) heq
    · exact witnessRank_injective hI S.pi_relation ht ((hMem x).mp hx) ((hMem x').mp hx')
  obtain ⟨p, η, hη, v, hF, hgraph⟩ := exists_presented_concentratedInjection hI T
    (b + 1) b (fun x ↦ (hMem x).trans (hdom x)) hT hThalf hbound hfun
  exact hS hI0 p η hη v b (by simpa only [zero_add] using add_one_le_iff.mpr hb) hgraph hF

theorem modelsCollection_of_halfConcentratedPHP
    (hI : ModelsFirstOrderISigma n M) (hS : ModelsHalfConcentratedPHP n M) :
    ModelsFirstOrderBSigma (n + 1) M := by
  classical
  apply modelsCollection_of_php hI
  by_contra hnot
  obtain ⟨p, θ, hθ, v, b, hb, hinj⟩ := exists_formulaInjection_of_not_modelsPHP hnot
  obtain ⟨S, _hB, hdom, hT, hstage⟩ :=
    exists_full_graphSystem_of_formulaInjection hI θ hθ v (b + 1) b hinj
  by_cases hhalf : S.HalfConcentrated
  · exact hS.excludes_intervalSystem hI b hb S hdom hhalf hstage
  · have hnW : ¬ ModelsWPHP (n + 1) M := by
      intro hW
      exact hhalf (((wphp_iff_allTotalConcentrated hI).mp hW S hT).halfConcentrated)
    unfold ModelsWPHP at hnW
    push Not at hnW
    obtain ⟨q, φ, hφ, w, h, hh, hinj'⟩ := hnW
    obtain ⟨b', hb', T, _hTb, hTdom, _hTtotal, hThalf, hTstage⟩ :=
      exists_balancedSubsetSystem_of_formulaInjection hI φ hφ w h hh hinj'
    exact hS.excludes_intervalSystem hI b' hb' T hTdom hThalf hTstage

theorem modelsHalfConcentratedPHP_of_collection
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M) :
    ModelsHalfConcentratedPHP n M := by
  intro _hI0 p η hη v b _hb _hhalf
  exact modelsPHP_of_collection hI hB η.ex (L2Formula.IsSigma.of_isPi hη).ex v b

/-- Over IΣₙ, Σₙ₊₁ collection is equivalent to excluding definable injections [0, b + 1) → [0,
b) whose Πₙ graph witnesses are half-concentrated. -/
theorem collection_iff_half_concentrated_injection_exclusion (hI : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderBSigma (n + 1) M ↔ ModelsHalfConcentratedPHP n M :=
  ⟨modelsHalfConcentratedPHP_of_collection hI, modelsCollection_of_halfConcentratedPHP hI⟩

end Pigeonhole_Principle
