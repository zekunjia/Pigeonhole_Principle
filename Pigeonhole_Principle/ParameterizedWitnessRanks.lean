module

public import Pigeonhole_Principle.RankedInjection

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem PiDefinable.specialize_family
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2)))
    (q : M) : PiDefinable n (fun w : Fin 2 → M ↦ R q (w 0) (w 1)) :=
  (hR.comp ![(fun _ : Fin 2 → M ↦ q), (fun w ↦ w 0), (fun w ↦ w 1)]
    (by intro i; fin_cases i; exact .const q; exact .var 0; exact .var 1)).congr
      (fun _ ↦ Iff.rfl)

theorem pi_parameterizedWitnessPredecessor (hI : ModelsFirstOrderISigma n M)
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) :
    PiDefinable n (fun w : Fin 4 → M ↦
      WitnessPredecessor (R (w 0)) (w 1) (w 2) (w 3)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hr : PiDefinable n (fun w : Fin 5 → M ↦ R (w 0) (w 3) (w 4)) :=
    (hR.reindex ![0, 3, 4]).congr (fun _ ↦ Iff.rfl)
  have hp : Delta0Definable (fun w : Fin 5 → M ↦ mPair (w 4) (w 3) < w 2) :=
    (Delta0Function.pair hI0 (.var 4) (.var 3)).lt (.var 2)
  have he : PiDefinable n (fun w : Fin 4 → M ↦
      ∃ z < w 2, R (w 0) (w 3) z ∧ mPair z (w 3) < w 2) :=
    ((hr.and_delta0 hp).bounded_ex hI (.var 2)).congr (fun _ ↦ Iff.rfl)
  have hb : Delta0Definable (fun w : Fin 4 → M ↦ bitM (w 1) (w 3) = 1) :=
    (Delta0Function.bit hI0 (.var 1) (.var 3)).eq (.const 1)
  exact (he.and_delta0 hb).congr (fun _ ↦ by
    simp only [WitnessPredecessor]
    aesop)

theorem sigma_parameterizedLeastWitness (hI : ModelsFirstOrderISigma n M)
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) :
    SigmaDefinable (n + 1) (fun w : Fin 3 → M ↦
      IsLeastRelWitness (R (w 0)) (w 1) (w 2)) := by
  have hn : SigmaDefinable n (fun w : Fin 4 → M ↦ ¬ R (w 0) (w 1) (w 3)) :=
    ((hR.reindex ![0, 1, 3]).not).congr (fun _ ↦ Iff.rfl)
  have hm : SigmaDefinable n (fun w : Fin 3 → M ↦
      ∀ z < w 2, ¬ R (w 0) (w 1) z) :=
    (hn.bounded_all hI (.var 2)).congr (fun _ ↦ Iff.rfl)
  exact (hR.sigma_succ.and (hm.mono (Nat.le_succ n))).congr
    (fun _ ↦ Iff.rfl)

theorem sigma_parameterizedPredecessorCode (hI : ModelsFirstOrderISigma n M)
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) :
    SigmaDefinable (n + 1) (fun w : Fin 6 → M ↦
      ∀ u < w 1, bitM (w 5) u = 1 ↔
        WitnessPredecessor (R (w 0)) (w 2) (mPair (w 4) (w 3)) u) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : PiDefinable n (fun w : Fin 7 → M ↦
      WitnessPredecessor (R (w 0)) (w 2) (mPair (w 4) (w 3)) (w 6)) :=
    ((pi_parameterizedWitnessPredecessor hI hR).comp
      ![(fun w : Fin 7 → M ↦ w 0), (fun w ↦ w 2),
        (fun w ↦ mPair (w 4) (w 3)), (fun w ↦ w 6)]
      (by
        intro i
        fin_cases i
        · exact .var 0
        · exact .var 2
        · exact Delta0Function.pair hI0 (.var 4) (.var 3)
        · exact .var 6)).congr (fun _ ↦ Iff.rfl)
  have hb : Delta0Definable (fun w : Fin 7 → M ↦ bitM (w 5) (w 6) = 1) :=
    (Delta0Function.bit hI0 (.var 5) (.var 6)).eq (.const 1)
  have hf := (hp.guard_delta0 hb).bounded_all (.var 1)
  have hr := (hp.not.or_delta0 hb).bounded_all hI (.var 1)
  exact (hf.sigma_succ.and (hr.mono (Nat.le_succ n))).congr (fun w ↦ by
    change ((∀ u < w 1, bitM (w 5) u = 1 →
      WitnessPredecessor (R (w 0)) (w 2) (mPair (w 4) (w 3)) u) ∧
      (∀ u < w 1, ¬ WitnessPredecessor (R (w 0)) (w 2)
        (mPair (w 4) (w 3)) u ∨ bitM (w 5) u = 1)) ↔ _
    simp only [← imp_iff_not_or]
    constructor
    · rintro ⟨hf, hr⟩ u hu
      exact ⟨hf u hu, hr u hu⟩
    · intro h
      exact ⟨fun u hu ↦ (h u hu).mp, fun u hu ↦ (h u hu).mpr⟩)

theorem sigma_parameterizedWitnessRankRelation (hI : ModelsFirstOrderISigma n M)
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) :
    SigmaDefinable (n + 1) (fun w : Fin 5 → M ↦
      WitnessRankRelation (R (w 0)) (w 1) (w 2) (w 3) (w 4)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hl : SigmaDefinable (n + 1) (fun w : Fin 7 → M ↦
      IsLeastRelWitness (R (w 0)) (w 3) (w 5)) :=
    ((sigma_parameterizedLeastWitness hI hR).reindex ![0, 3, 5]).congr
      (fun _ ↦ Iff.rfl)
  have he : SigmaDefinable (n + 1) (fun w : Fin 7 → M ↦
      ∀ u < w 1, bitM (w 6) u = 1 ↔
        WitnessPredecessor (R (w 0)) (w 2) (mPair (w 5) (w 3)) u) :=
    ((sigma_parameterizedPredecessorCode hI hR).reindex ![0, 1, 2, 3, 5, 6]).congr
      (fun _ ↦ Iff.rfl)
  have hc : Delta0Definable (fun w : Fin 7 → M ↦ w 6 < exp2 (w 1)) :=
    (Delta0Function.var 6).lt ((TermDefinable.var 1).exp2.delta0Function)
  have hk : Delta0Definable (fun w : Fin 7 → M ↦ cardMask (w 1) (w 6) = w 4) :=
    (Delta0Function.card hI0 (.var 1) (.var 6)).eq (.var 4)
  have hb : SigmaDefinable (n + 1) (fun w : Fin 7 → M ↦
      IsLeastRelWitness (R (w 0)) (w 3) (w 5) ∧ w 6 < exp2 (w 1) ∧
        (∀ u < w 1, bitM (w 6) u = 1 ↔
          WitnessPredecessor (R (w 0)) (w 2) (mPair (w 5) (w 3)) u) ∧
        cardMask (w 1) (w 6) = w 4) :=
    ((hl.and he).and_delta0 (hc.and hk)).congr (fun _ ↦ by tauto)
  have hex : SigmaDefinable (n + 1) (fun w : Fin 5 → M ↦ ∃ z C : M,
      IsLeastRelWitness (R (w 0)) (w 3) z ∧ C < exp2 (w 1) ∧
        (∀ u < w 1, bitM C u = 1 ↔
          WitnessPredecessor (R (w 0)) (w 2) (mPair z (w 3)) u) ∧
        cardMask (w 1) C = w 4) := hb.ex.ex.congr (fun _ ↦ Iff.rfl)
  have hm : Delta0Definable (fun w : Fin 5 → M ↦
      w 3 < w 1 ∧ bitM (w 2) (w 3) = 1) :=
    ((Delta0Function.var 3).lt (.var 1)).and
      ((Delta0Function.bit hI0 (.var 2) (.var 3)).eq (.const 1))
  exact (hex.and_delta0 hm).congr (fun _ ↦ by
    simp only [WitnessRankRelation]
    tauto)

end Pigeonhole_Principle
