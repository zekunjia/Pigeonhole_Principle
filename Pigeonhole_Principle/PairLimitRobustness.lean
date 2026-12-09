module

public import Pigeonhole_Principle.PairChainResults
public import Pigeonhole_Principle.ArrayWitnessTransfer

@[expose] public section

namespace Pigeonhole_Principle.PairSchedule

universe u

variable {n : ℕ} {A : Type u} [ExpArith A] [Countable A]
  (hn : 1 ≤ n) (hA : ModelsFirstOrderISigma n A) (δ β : A) (hβ : TowerBudget δ β)

theorem limit_robust (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p : A)
    (hp : RobustIn (hA.mono hn) id δ Φ p) :
    RobustIn (ModelsFirstOrderISigma.mono (limit_induction hn hA δ β hβ) hn)
      ((chain hn hA δ β hβ).of 0) ((chain hn hA δ β hβ).of 0 δ)
      Φ ((chain hn hA δ β hβ).of 0 p) := by
  let C := chain hn hA δ β hβ
  have hK : ModelsFirstOrderISigma n C.Limit := limit_induction hn hA δ β hβ
  have hK0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 _).mp hK.zero
  change RobustIn (hK.mono hn) (C.of 0 : A → C.Limit) (C.of 0 δ) Φ (C.of 0 p)
  intro h L l hwidth a
  obtain ⟨t, a, rfl⟩ := C.exists_of a
  let S := stage hn hA δ β hβ t
  have hM1 : ModelsFirstOrderISigma 1 (C.Model t) :=
    ModelsFirstOrderISigma.mono S.induction hn
  have hM0 : ModelsISigma 0 (C.Model t) ∅ := (modelsFirstOrderISigma_iff 0 _).mp hM1.zero
  have he : IsSigmaElementary (n + 1) (C.of t) := C.of_elementary t
  have horig (x : A) : C.of t (S.original x) = C.of 0 x :=
    congrFun (of_comp_original hn hA δ β hβ t) x
  have htarget : RobustWidths (hK.mono hn) (C.of t (S.original δ))
      (C.of t (h : C.Model t)) (C.of t (S.original L)) (C.of t (S.original l)) := by
    erw [horig δ, horig L, horig l, he.map_natCast]
    exact hwidth
  have hsource := IsSigmaElementary.robustWidths_reflect he (by omega)
    hM1 (hK.mono hn) (S.original δ) (h : C.Model t) (S.original L) (S.original l) htarget
  obtain ⟨W, Z, hW, hZ⟩ := S.robust (hA.mono hn) hM1 Φ hΦ p hp h L l hsource a
  refine ⟨C.of t W, C.of t Z, ?_, ?_⟩
  · have ht := (he.selection_iff hM0 hK0 (h : C.Model t) (S.original L) W (S.original l)).mp hW
    erw [he.map_natCast, horig L, horig l] at ht
    exact ht
  · have ht := (he.arrayWitnessList_iff (Nat.le_succ n) hM0 hK0 Φ hΦ
      (S.original p) (h : C.Model t) (S.original L) W a Z).mp hZ
    erw [he.map_natCast, horig p, horig L] at ht
    exact ht

end Pigeonhole_Principle.PairSchedule
