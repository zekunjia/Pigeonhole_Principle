module

public import Pigeonhole_Principle.BoundedOracleOpenApproximations
public import Pigeonhole_Principle.TreeEscapeRequests

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree

universe u

variable {M : Type u} [ExpArith M]

def OpenApproxTree {p : ℕ} {θ : OracleFormula (p + 2)}
    (hθ : θ.IsSigma0) (params : Fin p → M) (Z : Set M) (e σ : M) : Prop :=
  Valid σ ∧ ¬ BoundedOracleOpenApprox hθ params Z e σ

theorem openApproxTree_definable (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦ OpenApproxTree hθ params Z (v 0) (v 1)) :=
  (OracleDelta0Definable.of_delta0 ((valid_definable hI0).reindex ![1])).and
    (boundedOracleOpenApprox_definable hI0 hθ params Z).not

theorem openApproxTree_isTree (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (Z : Set M) (e : M) : IsTree (OpenApproxTree hθ params Z e) := by
  intro σ hσ
  exact ⟨hσ.1, fun τ hp ↦ ⟨hp.1, fun ht ↦ hσ.2 (ht.mono hI0 hp)⟩⟩

theorem openApproxTree_decision (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (Z Y : Set M) (hY : Amenable Y) (i a s ρ : M)
    (hρlen : length ρ = s) (hρ : PrefixSet ρ Y)
    (hgood : ∀ e < a, GoodLevel (OpenApproxTree hθ params Z e) (i + e + 2) s)
    (havoid : ∀ σ w : M, PrefixSet σ Y → ¬ TreeEscapeRequest (OpenApproxTree hθ params Z) i σ w)
    (e : M) (he : e < a) :
    BoundedOracleOpenApprox hθ params Z e ρ ↔
      ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z Y) := by
  constructor
  · exact fun h ↦ h.sound hI0 hρ
  · intro htrue
    obtain ⟨σ, hσY, hσ⟩ := boundedOracleOpenApprox_complete hI0 hθ params Z Y hY e htrue
    rcases hσY.comparable hI0 hρ with hσρ | hρσ
    · exact hσ.mono hI0 hσρ
    · by_contra hn
      have hlen : s ≤ length σ := hρlen ▸ hρσ.2.2.1
      have hrestrict : restrict σ s = ρ := by
        simpa only [hρlen] using ((prefix_iff_restrict hI0).mp hρσ).2.2
      apply havoid σ (mPair e s) hσY
      simp only [TreeEscapeRequest, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      refine ⟨⟨hσY.1, hlen, ?_, ?_⟩, hgood e he⟩
      · rw [hrestrict]
        exact ⟨hρ.1, hn⟩
      · exact fun hT ↦ hT.2 hσ

theorem truth_masks_of_avoids_treeEscape {Z Y : Set M}
    (hI : ModelsOracleISigma 1 M Z) (hY : Amenable Y)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (i : M)
    (havoid : ∀ σ w : M, PrefixSet σ Y → ¬ TreeEscapeRequest (OpenApproxTree hθ params Z) i σ w)
    (a : M) :
    ∃ A < exp2 a, ∀ e < a, bitM A e = 1 ↔
      ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨s, hs⟩ := exists_common_good_levels hI (openApproxTree_definable hI0 hθ params Z)
    (openApproxTree_isTree hI0 hθ params Z) i a
  obtain ⟨ρ, hρlen, hρ⟩ := hY s
  have hpred : OracleDelta0Definable Z (fun v : Fin 1 → M ↦
      BoundedOracleOpenApprox hθ params Z (v 0) ρ) :=
    (boundedOracleOpenApprox_definable hI0 hθ params Z).comp
      ![fun v : Fin 1 → M ↦ v 0, fun _ ↦ ρ]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .const ρ)
  obtain ⟨A, hA, hbits⟩ := hpred.exists_bitmask hI.zero a
  refine ⟨A, hA, fun e he ↦ (hbits e he).trans ?_⟩
  exact openApproxTree_decision hI0 hθ params Z Y hY i a s ρ hρlen hρ hs havoid e he

end Pigeonhole_Principle
