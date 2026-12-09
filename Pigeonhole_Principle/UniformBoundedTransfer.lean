module

public import Pigeonhole_Principle.UniformBoundedPrimitives
public import Pigeonhole_Principle.CodedUltrapowerLos

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem IsSigmaElementary.map_uniformBoundedFunction {k r : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (F : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    e (F.eval v) = F.eval (e ∘ v) := by
  have hs : FOHolds F.graph (Fin.snoc v (F.eval v)) := (F.graph_iff hM0 v _).mpr rfl
  have ht := (he.delta0 F.graph_delta0 _).mp hs
  rw [Fin.comp_snoc] at ht
  exact ((F.graph_iff hN0 (e ∘ v) _).mp ht).symm

namespace CodedUltrapower

variable (D : M) (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅)

theorem uniformFunction_ofDefinable {r : ℕ} (F : UniformBoundedFunction.{u} r)
    (f : Fin r → (Fin 1 → M) → M) (hf : ∀ j, Delta0Function (f j)) :
    F.eval (fun j ↦ ofDefinable D U hI0 (hf j)) =
      ofDefinable D U hI0 ((F.delta0 hI0).comp f hf) := by
  have hG := (F.delta0 hI0).comp f hf
  have hl := hasLos_snoc D U hI0 (hasLos_delta0 D U hI0 F.graph_delta0) f hf hG
  have hh : FOHolds F.graph (Fin.snoc (fun j ↦ ofDefinable D U hI0 (hf j))
      (ofDefinable D U hI0 hG)) := hl.mpr (Filter.Eventually.of_forall fun i ↦
        (F.graph_iff hI0 (fun j ↦ f j ![i.val]) _).mpr rfl)
  exact (F.graph_iff (modelsISigma_zero D U hI0) _ _).mp hh

noncomputable def ofPackedRow (F : M) : Carrier D U hI0 :=
  ofDefinable D U hI0 (Delta0Function.rowAt hI0 (.const F) (.var 0))

theorem ofPackedRow_pair (K c : M) : ofPackedRow D U hI0 (mPair K c) = ofRow D U hI0 K c := by
  apply Subtype.ext
  apply (ArithGerm.ofFunction_eq_iff U).mpr
  exact Filter.Eventually.of_forall fun i ↦ rowAt_pair hI0 K c i.val

theorem ofPackedRow_surjective : Function.Surjective (ofPackedRow D U hI0) := by
  intro a
  obtain ⟨⟨K, c⟩, hc⟩ := ofRow_surjective D U hI0 a
  exact ⟨mPair K c, (ofPackedRow_pair D U hI0 K c).trans hc⟩

end CodedUltrapower

end Pigeonhole_Principle
