module

public import Pigeonhole_Principle.WitnessRanks

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem sigma_isLeastRelWitness {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1))) :
    SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦ IsLeastRelWitness R (w 0) (w 1)) := by
  have hnot : SigmaDefinable n (fun w : Fin 3 → M ↦ ¬ R (w 0) (w 2)) :=
    (hR.reindex ![0, 2]).not
  have hmin : SigmaDefinable n (fun w : Fin 2 → M ↦ ∀ z < w 1, ¬ R (w 0) z) :=
    (hnot.bounded_all hI (.var 1)).congr (fun _ ↦ Iff.rfl)
  exact (hR.sigma_succ.and (hmin.mono (Nat.le_succ n))).congr (fun _ ↦ Iff.rfl)

theorem sigma_exactWitnessPredecessorCode {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) :
    SigmaDefinable (n + 1) (fun w : Fin 3 → M ↦
      ∀ u < B, bitM (w 2) u = 1 ↔ WitnessPredecessor R A (mPair (w 1) (w 0)) u) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hPred : PiDefinable n (fun w : Fin 4 → M ↦
      WitnessPredecessor R A (mPair (w 1) (w 0)) (w 3)) :=
    (pi_witnessPredecessor hI hR).comp
      ![(fun _ : Fin 4 → M ↦ A), (fun w ↦ mPair (w 1) (w 0)), (fun w ↦ w 3)]
      (by
        intro j
        fin_cases j
        · exact .const A
        · exact Delta0Function.pair hI0 (.var 1) (.var 0)
        · exact .var 3)
  have hBit : Delta0Definable (fun w : Fin 4 → M ↦ bitM (w 2) (w 3) = 1) :=
    (Delta0Function.bit hI0 (.var 2) (.var 3)).eq (.const 1)
  have hForward : PiDefinable n (fun w : Fin 3 → M ↦
      ∀ u < B, bitM (w 2) u = 1 → WitnessPredecessor R A (mPair (w 1) (w 0)) u) :=
    ((hPred.guard_delta0 hBit).bounded_all (.const B)).congr (fun _ ↦ Iff.rfl)
  have hBack : SigmaDefinable n (fun w : Fin 3 → M ↦
      ∀ u < B, WitnessPredecessor R A (mPair (w 1) (w 0)) u → bitM (w 2) u = 1) :=
    ((hPred.not.or_delta0 hBit).bounded_all hI (.const B)).congr (fun w ↦ by
      change (∀ u < B, ¬ WitnessPredecessor R A (mPair (w 1) (w 0)) u ∨ bitM (w 2) u = 1) ↔
        (∀ u < B, WitnessPredecessor R A (mPair (w 1) (w 0)) u → bitM (w 2) u = 1)
      simp only [imp_iff_not_or])
  exact (hForward.sigma_succ.and (hBack.mono (Nat.le_succ n))).congr (fun _ ↦ by
    constructor
    · rintro ⟨hf, hb⟩ u hu
      exact ⟨hf u hu, hb u hu⟩
    · intro h
      exact ⟨fun u hu ↦ (h u hu).mp, fun u hu ↦ (h u hu).mpr⟩)

theorem sigma_witnessRankRelation {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) :
    SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦ WitnessRankRelation R B A (w 0) (w 1)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hLeast : SigmaDefinable (n + 1) (fun w : Fin 4 → M ↦
      IsLeastRelWitness R (w 0) (w 2)) :=
    (sigma_isLeastRelWitness hI hR).reindex ![0, 2]
  have hExact : SigmaDefinable (n + 1) (fun w : Fin 4 → M ↦
      ∀ u < B, bitM (w 3) u = 1 ↔ WitnessPredecessor R A (mPair (w 2) (w 0)) u) :=
    (sigma_exactWitnessPredecessorCode hI hR B A).reindex ![0, 2, 3]
  have hCode : Delta0Definable (fun w : Fin 4 → M ↦ w 3 < exp2 B) :=
    (Delta0Function.var 3).lt (.const (exp2 B))
  have hCard : Delta0Definable (fun w : Fin 4 → M ↦ cardMask B (w 3) = w 1) :=
    (Delta0Function.card hI0 (.const B) (.var 3)).eq (.var 1)
  have hBody : SigmaDefinable (n + 1) (fun w : Fin 4 → M ↦
      IsLeastRelWitness R (w 0) (w 2) ∧ w 3 < exp2 B ∧
        (∀ u < B, bitM (w 3) u = 1 ↔ WitnessPredecessor R A (mPair (w 2) (w 0)) u) ∧
        cardMask B (w 3) = w 1) :=
    ((hLeast.and hExact).and_delta0 (hCode.and hCard)).congr (fun _ ↦ by tauto)
  have hEx : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦ ∃ z C : M,
      IsLeastRelWitness R (w 0) z ∧ C < exp2 B ∧
        (∀ u < B, bitM C u = 1 ↔ WitnessPredecessor R A (mPair z (w 0)) u) ∧
        cardMask B C = w 1) := hBody.ex.ex.congr (fun _ ↦ Iff.rfl)
  have hMem : Delta0Definable (fun w : Fin 2 → M ↦ w 0 < B ∧ bitM A (w 0) = 1) :=
    ((Delta0Function.var 0).lt (.const B)).and
      ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1))
  exact (hEx.and_delta0 hMem).congr (fun _ ↦ by
    simp only [WitnessRankRelation]
    tauto)

end Pigeonhole_Principle
