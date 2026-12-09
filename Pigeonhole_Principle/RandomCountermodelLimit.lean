module

public import Pigeonhole_Principle.RandomInjectionUnion
public import Pigeonhole_Principle.OneRandomExpansion
public import Pigeonhole_Principle.SafeRandomPrefixUnion
public import Pigeonhole_Principle.CertificateElementaryTransfer
public import Pigeonhole_Principle.OracleMultitapeExpansion

@[expose] public section

namespace Pigeonhole_Principle.ArithmeticChain

open BinaryString Randomness

universe u

theorem amenable_random_of_stage_prefixes (C : ArithmeticChain.{u} 2)
    (hI : ∀ t, ModelsFirstOrderISigma 1 (C.Model t))
    (c : C.Model 0) (σ : ∀ t, C.Model t)
    (valid : ∀ t, Valid (σ t))
    (step : ∀ t, Prefix (C.transition t (t+1) (Nat.le_succ t) (σ t)) (σ (t+1)))
    (lengths : ∀ t (x : C.Model t), ∃ s, ∃ h : t ≤ s, C.transition t s h x < length (σ s))
    (safe : ∀ t l, l ≤ length (σ t) → ∀ w : C.Model t,
      ¬Cert (Certificate.universalIndex.eval Fin.elim0) ∅ (C.transition 0 t (Nat.zero_le t) c)
        (restrict (σ t) l) w) :
    ∃ Y : Set C.Limit, Amenable Y ∧ Rand Y ∅ := by
  have hL : ModelsFirstOrderISigma 1 C.Limit := C.limit_modelsISigma (by decide : 1 ≤ 2) hI
  have I₀ (t : ℕ) : ModelsISigma 0 (C.Model t) ∅ := (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (hI t))
  have L₀ : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 _).mp hL.zero
  let τ (t : ℕ) := C.of t (σ t)
  apply exists_amenable_random_of_safe_prefixes hL (σ := τ) (C.of 0 c)
  · intro t
    exact (IsSigmaElementary.binaryString_valid_iff (C.of_elementary t) (I₀ t) L₀ _).mp (valid t)
  · intro t
    have h := (IsSigmaElementary.binaryString_prefix_iff (C.of_elementary (t+1)) (I₀ _) L₀ _ _).mp (step t)
    simpa only [τ, C.of_transition] using h
  · intro b
    obtain ⟨t, x, rfl⟩ := C.exists_of b
    obtain ⟨s, hts, hs⟩ := lengths t x
    refine ⟨s, ?_⟩
    have h := (C.of_lt_of s _ _).mpr hs
    simpa only [τ, C.of_transition, IsSigmaElementary.map_binaryString_length
      (C.of_elementary s) (I₀ s) L₀] using h
  · intro t
    have h := IsSigmaElementary.universalPrefixSafety (C.of_elementary t) (I₀ t) L₀ _ _ (safe t)
    simpa only [τ, C.of_transition] using h

theorem countable_random_countermodel_of_stage_data (C : ArithmeticChain.{u} 2)
    [Countable C.Limit] (hI : ∀ t, ModelsFirstOrderISigma 1 (C.Model t))
    (c : C.Model 0) (σ : ∀ t, C.Model t)
    (valid : ∀ t, Valid (σ t))
    (step : ∀ t, Prefix (C.transition t (t+1) (Nat.le_succ t) (σ t)) (σ (t+1)))
    (lengths : ∀ t (x : C.Model t), ∃ s, ∃ h : t ≤ s, C.transition t s h x < length (σ s))
    (safe : ∀ t l, l ≤ length (σ t) → ∀ w : C.Model t,
      ¬Cert (Certificate.universalIndex.eval Fin.elim0) ∅ (C.transition 0 t (Nat.zero_le t) c)
        (restrict (σ t) l) w)
    (d p : ∀ j : ℕ, C.Model (j+1))
    (sources : ∀ a : C.Limit, ∃ j, a ≤ C.of (j+1) (d j))
    (inj : ∀ j t (h : j+1 ≤ t), FormulaInjection universalGraphFormula.{u}
      ![C.transition (j+1) t h (p j)] (C.transition (j+1) t h (d j))
      (C.transition (j+1) t h (C.transition 0 (j+1) (Nat.zero_le _) c))) :
    ∃ S : Set (Set C.Limit), S.Countable ∧ ModelsRCA0 C.Limit S ∧
      OracleMultitape.ModelsRAN C.Limit S ∧
      (∀ y : C.Limit, ∃ q, FormulaInjection universalGraphFormula.{u} ![q] y (C.of 0 c)) ∧
      ¬FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → C.Limit) := by
  obtain ⟨Y, hY, hR⟩ := C.amenable_random_of_stage_prefixes hI c σ valid step lengths safe
  have hL : ModelsFirstOrderISigma 1 C.Limit := C.limit_modelsISigma (by decide : 1 ≤ 2) hI
  obtain ⟨S, hSc, hRCA, hRAN⟩ := exists_countable_randomness_expansion_of_amenable_random hL hY hR
  have hj j := C.injection_of_tail universalGraphFormula_sigma2 (j+1) (p j) (d j) _ (inj j)
  simp only [C.of_transition] at hj
  have hneg := not_gamma_of_cofinal_injections (C.of 0 c) _ _ sources hj
  exact ⟨S,hSc,hRCA,(OracleMultitape.modelsRAN_iff_arithmetic hRCA).mpr hRAN,hneg⟩

end Pigeonhole_Principle.ArithmeticChain
