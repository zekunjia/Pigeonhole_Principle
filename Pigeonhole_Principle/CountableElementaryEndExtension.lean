module

public import Pigeonhole_Principle.DefinableEndLos
public import Pigeonhole_Principle.DefinableCofinalUltrafilter

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace DefinableEndExtension

variable {M : Type u} [ExpArith M] (hPA : ModelsFirstOrderPA M) (U : Ultrafilter M)

theorem modelsFirstOrderPA : ModelsFirstOrderPA (Carrier hPA U) := by
  intro m φ v h0 hs x
  have hsource (w : Fin m → M) : FOHolds (inductionInstance φ) w :=
    (holds_inductionInstance_iff φ w).mpr (hPA φ w)
  exact (holds_inductionInstance_iff φ v).mp
    (all_valuations_transfer hPA U (inductionInstance φ) hsource v) h0 hs x

theorem diagonal_above_constants (hU : (U : Filter M) ≤ Filter.atTop) (a : M) :
    embed hPA U a < diagonal hPA U := by
  apply (ofRep_lt_iff hPA U _ _).mpr
  exact ((Filter.eventually_ge_atTop (a + 1)).filter_mono hU).mono
    fun _ hi ↦ lt_of_lt_of_le (ExpArith.lt_add_one a) hi

theorem embed_initial
    (hcomplete : ∀ (r : Representative M) (a : M),
      (∀ᶠ x in (U : Filter M), r.eval hPA x < a) →
        ∃ b < a, ∀ᶠ x in (U : Filter M), r.eval hPA x = b)
    (a : M) (y : Carrier hPA U) (hy : y ≤ embed hPA U a) :
    ∃ b : M, embed hPA U b = y := by
  obtain ⟨r, rfl⟩ := ofRep_surjective hPA U y
  have hbound : ∀ᶠ x in (U : Filter M), r.eval hPA x < a + 1 :=
    ((ofRep_le_iff hPA U r (Representative.constant a)).mp hy).mono
      (fun _ hx ↦ lt_of_le_of_lt hx (ExpArith.lt_add_one a))
  obtain ⟨b, _hb, heq⟩ := hcomplete r (a + 1) hbound
  exact ⟨b, (ofRep_eq_iff hPA U (Representative.constant b) r).mpr
    (heq.mono fun _ hx ↦ hx.symm)⟩

end DefinableEndExtension

theorem exists_countable_proper_elementary_end_extension
    {M : Type u} [ExpArith M] [Countable M] (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N),
      let _ : ExpArith N := arith
      ∃ (e : M → N) (_he : IsFirstOrderElementary e),
        Countable N ∧ ModelsFirstOrderPA N ∧
          (∀ (a : M) (y : N), y ≤ e a → ∃ b : M, e b = y) ∧
          ∃ c : N, ∀ a : M, e a < c := by
  obtain ⟨U, hU, hcomplete⟩ := exists_complete_cofinal_ultrafilter hPA
    (fun r : DefinableEndExtension.Representative M ↦ r.eval hPA)
    (fun r ↦ r.eval_definable hPA)
  exact ⟨DefinableEndExtension.Carrier hPA U, inferInstance,
    DefinableEndExtension.embed hPA U, DefinableEndExtension.embed_elementary hPA U,
    inferInstance, DefinableEndExtension.modelsFirstOrderPA hPA U,
    DefinableEndExtension.embed_initial hPA U hcomplete,
    DefinableEndExtension.diagonal hPA U,
    DefinableEndExtension.diagonal_above_constants hPA U hU⟩

end Pigeonhole_Principle
