module

public import Pigeonhole_Principle.CodedWeights
public import Pigeonhole_Principle.UnitConcentration
public import Pigeonhole_Principle.WitnessSystemCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

namespace WitnessSystem

theorem exists_pullback (S : WitnessSystem n M) (hS : S.Total)
    (L D : M) (hD : D < exp2 L) (owner : M → M)
    (ho : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hmap : ∀ p < L, bitM D p = 1 → S.Mem (owner p)) :
    ∃ T : WitnessSystem n M, T.bound = L ∧ T.code = D ∧
      (∀ p z, T.Rel p z ↔ S.Rel (owner p) z) ∧ T.Total := by
  have ho' : Delta0Function (fun v : Fin 2 → M ↦ owner (v 0)) :=
    ho.reindex (fun _ ↦ 0)
  have hR : PiDefinable n (fun v : Fin 2 → M ↦ S.Rel (owner (v 0)) (v 1)) :=
    (S.pi_relation.comp ![(fun v : Fin 2 → M ↦ owner (v 0)), (fun v ↦ v 1)]
      (by intro i; fin_cases i; exact ho'; exact .var 1)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨T, hB, hA, hrel⟩ := exists_of_pi (R := fun p z ↦ S.Rel (owner p) z) hR L D hD
  refine ⟨T, hB, hA, hrel, fun p hp ↦ ?_⟩
  have hp' : p < L ∧ bitM D p = 1 := by simpa only [Mem, hB, hA] using hp
  obtain ⟨z, hz⟩ := hS (owner p) (hmap p hp'.1 hp'.2)
  exact ⟨z, (hrel p z).mpr hz⟩

def IsWeightedRemaining (S : WitnessSystem n M) (μ : CodedWeight S.bound S.code)
    (W E : M) : Prop :=
  E < exp2 μ.copyBound ∧ ∀ p < μ.copyBound,
    bitM E p = 1 ↔ bitM μ.copies p = 1 ∧ ¬ ∃ z < W, S.Rel (mUnpair1 p) z

/-- For every positive coded weight and every standard k ≥ 1, some bound leaves less than 1/k
of the total weight on elements without a witness below it. -/
def Concentrated (S : WitnessSystem n M) : Prop :=
  ∀ μ : CodedWeight S.bound S.code, 0 < μ.norm →
    ∀ k : ℕ, 0 < k → ∃ W E : M, S.IsWeightedRemaining μ W E ∧
      (k : M) * cardMask μ.copyBound E < μ.norm

end WitnessSystem

def AllTotalConcentrated (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ S : WitnessSystem n M, S.Total → S.Concentrated

theorem AllTotalUnitHalf.allTotalConcentrated
    (hhalf : AllTotalUnitHalf n M) (hI0 : ModelsISigma 0 M ∅) :
    AllTotalConcentrated n M := by
  intro S hS μ hpos k _hk
  obtain ⟨T, hB, hA, hrel, hT⟩ := S.exists_pullback hS μ.copyBound μ.copies
    μ.copies_lt mUnpair1 (Delta0Function.unpair1 hI0)
    (fun p hp hbit ↦ μ.mem_owner hp hbit)
  have hTpos : 0 < cardMask T.bound T.code := by
    simpa only [hB, hA, CodedWeight.norm] using hpos
  obtain ⟨W, E, hE, hsmall⟩ := hhalf.unit_concentration T hT hTpos k
  refine ⟨W, E, ⟨?_, ?_⟩, ?_⟩
  · simpa only [hB] using hE.1
  · intro p hp
    have hpT : p < T.bound := hB.symm ▸ hp
    simpa only [hA, hrel] using hE.2 p hpT
  · simpa only [hB, hA, CodedWeight.norm] using hsmall

end Pigeonhole_Principle
