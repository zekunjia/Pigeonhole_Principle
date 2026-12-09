module

public import Pigeonhole_Principle.PairReservoirs
public import Pigeonhole_Principle.CountableRefinementUltrafilter

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M] [Countable A] [Countable M]

theorem exists_pair_refinement_ultrafilter
    (hA1 : ModelsFirstOrderISigma 1 A) (hM1 : ModelsFirstOrderISigma 1 M)
    {k n : ℕ} (hM : ModelsFirstOrderISigma n M)
    (e : A → M) (he : IsSigmaElementary k e) (hk : 1 ≤ k)
    (δ β x : A) (hβ : TowerBudget δ β) (hx : 2 ≤ e x)
    (y : M) (hy : y = e (towerM hA1 β x))
    (P : M → M → M → Prop)
    (hP : ∀ B, PiDefinable n (fun v : Fin 2 → M ↦ P B (v 0) (v 1)))
    (hno : ∀ B H : M, H < exp2 y →
      e (towerM hA1 3 x) ≤ cardMask y H → ¬ PairClique y H (P B)) :
    ∃ U : Ultrafilter {q : M // q < pairIndexBound y},
      {q | mUnpair1 q.val < mUnpair2 q.val ∧ mUnpair2 q.val < y} ∈ U ∧
      (∀ B : M, {q | ¬ P B (mUnpair1 q.val) (mUnpair2 q.val)} ∈ U) ∧
      ∀ (Φ : FOFormula 3) (p : M), RobustIn hM1 e (e δ) Φ p →
        ∀ (h : ℕ) (L l : A), RobustWidths hM1 (e δ) (h : M) (e L) (e l) →
          ∀ F : M, ∃ W Z : M, Selection (h : M) (e L) W (e l) ∧
            {q | ArrayWitnessList Φ p (h : M) (e L) W
              (rowAt F q.val) (rowAt Z q.val)} ∈ U := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM1.zero
  let C := PairReservoir hA1 e δ x y
  let Req := M ⊕ (FOFormula 3 × M × ℕ × A × A × M)
  let Good : Req → C → Prop := fun r R ↦ match r with
    | Sum.inl B => PairClique y R.mask (fun u v ↦ ¬ P B u v)
    | Sum.inr (Φ, p, h, L, l, F) =>
      RobustIn hM1 e (e δ) Φ p → RobustWidths hM1 (e δ) (h : M) (e L) (e l) →
        ∃ W Z : M, Selection (h : M) (e L) W (e l) ∧
          ∀ u v : M, u < v → v < y → bitM R.mask u = 1 → bitM R.mask v = 1 →
            ArrayWitnessList Φ p (h : M) (e L) W
              (rowAt F (mPair u v)) (rowAt Z (mPair u v))
  have hstep (R : C) (r : Req) : ∃ S : C, S.support ⊆ R.support ∧ Good r S := by
    rcases r with B | ⟨Φ, p, h, L, l, F⟩
    · obtain ⟨S, hsub, hS⟩ := R.refine_avoid he hM (P B) (hP B) (hno B)
      exact ⟨S, R.support_mono S hsub, hS⟩
    · by_cases hv : RobustIn hM1 e (e δ) Φ p ∧
          RobustWidths hM1 (e δ) (h : M) (e L) (e l)
      · obtain ⟨S, hsub, hS⟩ := R.refine_array he hk hM1 hx Φ p hv.1 h L l hv.2 F
        exact ⟨S, R.support_mono S hsub, fun _ _ ↦ hS⟩
      · exact ⟨R, Set.Subset.rfl, fun hrob hwidth ↦ (hv ⟨hrob, hwidth⟩).elim⟩
  obtain ⟨initial⟩ := PairReservoir.exists_initial (hA1 := hA1) hI0 β hβ hy
  obtain ⟨U, hUinitial, hUreq⟩ := exists_ultrafilter_of_countable_refinements
    (C := C) (R := Req) PairReservoir.support
    (fun R ↦ R.support_nonempty he hx hI0) Good hstep initial
  refine ⟨U, Filter.mem_of_superset hUinitial (fun _ hq ↦ ⟨hq.1, hq.2.1⟩), ?_, ?_⟩
  · intro B
    obtain ⟨R, hR, hRU⟩ := hUreq (Sum.inl B)
    exact Filter.mem_of_superset hRU fun q hq ↦
      hR (mUnpair1 q.val) (mUnpair2 q.val) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  · intro Φ p hrob h L l hwidth F
    obtain ⟨R, hR, hRU⟩ := hUreq (Sum.inr (Φ, p, h, L, l, F))
    obtain ⟨W, Z, hW, hZ⟩ := hR hrob hwidth
    refine ⟨W, Z, hW, Filter.mem_of_superset hRU ?_⟩
    intro q hq
    have h := hZ (mUnpair1 q.val) (mUnpair2 q.val) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    simpa only [Set.mem_ofPred_eq, mPair_mUnpair hI0] using h

end Pigeonhole_Principle
