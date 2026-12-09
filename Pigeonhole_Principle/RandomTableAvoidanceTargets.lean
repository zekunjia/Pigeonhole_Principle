module

public import Pigeonhole_Principle.RandomTableAvoidance
public import Pigeonhole_Principle.InternalCoverBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem tableAvoid_target_definable (hI0 : ModelsISigma 0 M ∅) (K B S : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ TableAvoid K B (v 0) S (v 1)) := by
  have hb : Delta0Definable (fun v : Fin 3 → M ↦ bitM B (v 2) = 1) :=
    (Delta0Function.bit hI0 (.const B) (.var 2)).eq (.const 1)
  have hn : Delta0Definable (fun v : Fin 3 → M ↦ seqAt K (v 1) (v 2) ≠ v 0) :=
    ((Delta0Function.seq hI0 (.const K) (.var 1) (.var 2)).eq (.var 0)).not
  exact ((hb.imp hn).bounded_all (.const S)).congr (fun _ ↦ Iff.rfl)

theorem exists_tableAvoidTargetMasks (hI0 : ModelsISigma 0 M ∅) (K B S : M) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ a : M, C a < exp2 (exp2 (K * S))) ∧
      ∀ a g, g < exp2 (K * S) →
        (bitM (C a) g = 1 ↔ TableAvoid K B a S g) := by
  obtain ⟨F, hF, hFb, hFs⟩ := (tableAvoid_target_definable hI0 K B S).exists_bitmask_function
    hI0 (exp2 (K * S))
  refine ⟨fun a ↦ F ![a], hF.congr (fun v ↦ congrArg F (by ext j; fin_cases j; rfl)),
    fun a ↦ hFb ![a], ?_⟩
  intro a g hg
  exact hFs ![a] g hg

theorem tableAvoid_cover_card (hI0 : ModelsISigma 0 M ∅) (K B S W : M)
    (havoid : ∀ g < exp2 (K * S), bitM W g = 1 →
      ∃ a < exp2 K, TableAvoid K B a S g) :
    powerM (exp2 K) (cardMask S B) * cardMask (exp2 (K * S)) W ≤
      exp2 K * powerM (subM (exp2 K) 1) (cardMask S B) * exp2 (K * S) := by
  obtain ⟨C, hC, _hCb, hCs⟩ := exists_tableAvoidTargetMasks hI0 K B S
  have hcover : ∀ g < exp2 (K * S), bitM W g = 1 → ∃ a < exp2 K, bitM (C a) g = 1 := by
    intro g hg hWg
    obtain ⟨a, ha, hav⟩ := havoid g hg hWg
    exact ⟨a, ha, (hCs a g hg).mpr hav⟩
  have hbound : ∀ a < exp2 K,
      powerM (exp2 K) (cardMask S B) * cardMask (exp2 (K * S)) (C a) ≤
        powerM (subM (exp2 K) 1) (cardMask S B) * exp2 (K * S) := by
    intro a ha
    rw [mul_comm]
    exact (tableAvoid_card hI0 K B a S (C a) ha (hCs a)).le
  have hh := weighted_card_le_of_cover hI0 (exp2 (K * S)) W (exp2 K)
    (powerM (exp2 K) (cardMask S B))
    (powerM (subM (exp2 K) 1) (cardMask S B) * exp2 (K * S))
    (exp2_pos K) C hC hcover hbound
  simpa only [mul_assoc] using hh

theorem tableAvoid_target_card (hI0 : ModelsISigma 0 M ∅) (K B S W : M)
    (h : M → M)
    (hbound : ∀ g < exp2 (K * S), bitM W g = 1 → h g < exp2 K)
    (havoid : ∀ g < exp2 (K * S), bitM W g = 1 → TableAvoid K B (h g) S g) :
    powerM (exp2 K) (cardMask S B) * cardMask (exp2 (K * S)) W ≤
      exp2 K * powerM (subM (exp2 K) 1) (cardMask S B) * exp2 (K * S) := by
  apply tableAvoid_cover_card hI0 K B S W
  intro g hg hWg
  exact ⟨h g, hbound g hg hWg, havoid g hg hWg⟩

end Pigeonhole_Principle
