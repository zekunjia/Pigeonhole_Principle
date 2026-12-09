module

public import Pigeonhole_Principle.CodedWeightPushforward
public import Pigeonhole_Principle.IndividualConcentration

@[expose] public section

namespace Pigeonhole_Principle.WitnessSystem

open ExpArith

variable {m n : ℕ} {M : Type*} [ExpArith M]

theorem halfConcentrated_of_bounded_witness_reduction
    (hI : ModelsFirstOrderISigma m M)
    (S : WitnessSystem n M) (T : WitnessSystem m M)
    (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hmap : ∀ x, T.Mem x → S.Mem (f x))
    (hred : ∀ B : M, ∃ V : M, ∀ x, T.Mem x →
      (∃ w < B, S.Rel (f x) w) → ∃ z < V, T.Rel x z)
    (hS : S.HalfConcentrated) : T.HalfConcentrated := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro μ hpos
  have hfc : Delta0Function (fun v : Fin 1 → M ↦ f (mUnpair1 (v 0))) :=
    (hf.comp ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0))]
      (by intro i; fin_cases i; exact Delta0Function.unpair1 hI0)).congr (fun _ ↦ rfl)
  obtain ⟨G⟩ := exists_codedWeightPushforward hI0 μ.copyBound μ.copies
    S.bound S.code (fun p ↦ f (mUnpair1 p)) hfc
    (fun p hp hbit ↦ hmap _ (μ.mem_owner hp hbit))
  have hnorm : G.weight.norm = μ.norm := G.norm_eq
  have hνpos : 0 < G.weight.norm := by rw [hnorm]; exact hpos
  obtain ⟨B, F, hF, hsmall⟩ := hS G.weight hνpos
  obtain ⟨V, hV⟩ := hred B
  obtain ⟨H, hH⟩ := T.remaining_exists hI V
  obtain ⟨E, hE⟩ := T.weightedRemaining_of_remaining hI0 μ hH
  have hle : cardMask μ.copyBound E ≤ cardMask G.weight.copyBound F := by
    apply cardMask_le_of_definable_injection hI0 μ.copyBound E G.weight.copyBound F
      G.copyMap G.definable
    · intro p hp hbit
      exact G.bound p hp ((hE.2 p hp).mp hbit).1
    · intro p hp hbit
      obtain ⟨hcopy, hnone⟩ := (hE.2 p hp).mp hbit
      have hGb := G.bound p hp hcopy
      apply (hF.2 _ hGb).mpr
      refine ⟨(G.image _ hGb).mpr ⟨p, hp, hcopy, rfl⟩, ?_⟩
      rw [G.owner p]
      exact fun hex ↦ hnone (hV _ (μ.mem_owner hp hcopy) hex)
    · intro p hp hbit q hq hqbit heq
      exact G.injective p hp ((hE.2 p hp).mp hbit).1
        q hq ((hE.2 q hq).mp hqbit).1 heq
  refine ⟨V, E, hE, ?_⟩
  rw [hnorm] at hsmall
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle zero_le) hsmall

theorem concentrated_of_bounded_witness_reduction
    (hI : ModelsFirstOrderISigma m M)
    (S : WitnessSystem n M) (T : WitnessSystem m M)
    (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hmap : ∀ x, T.Mem x → S.Mem (f x))
    (hred : ∀ B : M, ∃ V : M, ∀ x, T.Mem x →
      (∃ w < B, S.Rel (f x) w) → ∃ z < V, T.Rel x z)
    (hS : S.HalfConcentrated) : T.Concentrated :=
  (halfConcentrated_of_bounded_witness_reduction hI S T f hf hmap hred hS).concentrated
    ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)

theorem halfConcentrated_of_witness_pullback
    (hI : ModelsFirstOrderISigma m M)
    (S : WitnessSystem n M) (T : WitnessSystem m M)
    (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hmap : ∀ x, T.Mem x → S.Mem (f x))
    (hrel : ∀ x, T.Mem x → ∀ z, S.Rel (f x) z → T.Rel x z)
    (hS : S.HalfConcentrated) : T.HalfConcentrated := by
  apply halfConcentrated_of_bounded_witness_reduction hI S T f hf hmap _ hS
  intro B
  exact ⟨B, fun x hx ⟨z, hz, hr⟩ ↦ ⟨z, hz, hrel x hx z hr⟩⟩

end Pigeonhole_Principle.WitnessSystem
