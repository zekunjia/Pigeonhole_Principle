module

public import Pigeonhole_Principle.PairRefinementUltrafilter
public import Pigeonhole_Principle.UltrapowerMissingPairs
public import Pigeonhole_Principle.UltrapowerRobustness
public import Pigeonhole_Principle.CountableChainPreservation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]

structure RobustPairExtension {n : ℕ} (hn : 1 ≤ n)
    (hM : ModelsFirstOrderISigma n M) (e : A → M) (δ : A) where
  Model : Type u
  arith : ExpArith Model
  countable : Countable Model
  induction : let _ : ExpArith Model := arith; ModelsFirstOrderISigma n Model
  embed : M → Model
  elementary : @IsSigmaElementary M Model _ arith (n + 1) embed
  cofinal : let _ : ExpArith Model := arith; IsCofinalMap embed
  robust : let _ : ExpArith Model := arith
    ∀ (Φ : FOFormula 3), Φ.IsPi n → ∀ p : M,
      RobustIn (hM.mono hn) e (e δ) Φ p →
        RobustIn (induction.mono hn) (embed ∘ e) (embed (e δ)) Φ (embed p)

attribute [instance] RobustPairExtension.arith RobustPairExtension.countable

noncomputable def RobustPairExtension.identity {n : ℕ} (hn : 1 ≤ n)
    [Countable M] (hM : ModelsFirstOrderISigma n M) (e : A → M) (δ : A) :
    RobustPairExtension hn hM e δ where
  Model := M
  arith := inferInstance
  countable := inferInstance
  induction := hM
  embed := id
  elementary := IsSigmaElementary.refl (n + 1)
  cofinal := IsCofinalMap.refl
  robust := fun _ _ _ h ↦ h

theorem exists_robust_pair_extension {n p : ℕ} (hn : 1 ≤ n)
    [Countable A] [Countable M]
    (hA1 : ModelsFirstOrderISigma 1 A) (hM : ModelsFirstOrderISigma n M)
    (e : A → M) (he : IsSigmaElementary (n + 1) e)
    (δ β x : A) (hβ : TowerBudget δ β) (hx : 2 ≤ e x)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k : M)
    (hno : ∀ B H : M, H < exp2 (e (towerM hA1 β x)) →
      e (towerM hA1 3 x) ≤ cardMask (e (towerM hA1 β x)) H →
        ¬ PairClique (e (towerM hA1 β x)) H (ResolvedPairAt ρ v k B)) :
    ∃ E : RobustPairExtension hn hM e δ, let _ : ExpArith E.Model := E.arith
      ∃ a b : E.Model, a < b ∧ b < E.embed (e (towerM hA1 β x)) ∧
        ∀ i < E.embed k, ∀ z,
          ¬ PairWitness ρ (E.embed ∘ v) a b i z := by
  let y := e (towerM hA1 β x)
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  obtain ⟨U, hvalid, havoid, hrob⟩ := exists_pair_refinement_ultrafilter
    hA1 (hM.mono hn) hM e he (by omega) δ β x hβ hx y rfl
    (fun B a b ↦ ResolvedPairAt ρ v k B a b)
    (fun B ↦ pi_resolvedPairAt hM ρ hρ v k B) hno
  let D := pairIndexBound y
  let E : RobustPairExtension hn hM e δ := {
    Model := CodedUltrapower.Carrier D U hI0
    arith := inferInstance
    countable := inferInstance
    induction := CodedUltrapower.modelsFirstOrderISigma D U hI0 hM
    embed := CodedUltrapower.embed D U hI0
    elementary := CodedUltrapower.embed_isSigmaElementary D U hI0 hM
    cofinal := fun t ↦ by
      obtain ⟨b, hb⟩ := CodedUltrapower.cofinal D U hI0 t
      exact ⟨b, hb.le⟩
    robust := fun Φ hΦ p hp ↦ CodedUltrapower.robustIn_of_requirements
      hn D U hI0 hM e (e δ) Φ hΦ p (hrob Φ p hp)
  }
  exact ⟨E, CodedUltrapower.exists_missing_pair hM ρ hρ v k y U hI0 hvalid havoid⟩

end Pigeonhole_Principle
