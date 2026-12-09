module

public import Pigeonhole_Principle.HalfMeasureConsequences

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison.Ordinary

open Randomness FirstOrderProof OrdinaryRelative SecondOrderProof

/-- The first-order consequences of IΣ₁ with the cardinality principle for Σ₂ formulas. -/
noncomputable def C : Set Sentence := consequences (ordinaryFirstOrderTheory.{0} CBase)
/-- The first-order consequences of IΣ₁ with the weak pigeonhole principle for Σ₂ formulas. -/
noncomputable def W : Set Sentence := consequences (ordinaryFirstOrderTheory.{0} WBase)

private theorem sentence_mem {T : SecondOrderProof.Theory} (φ : Sentence)
    (hb : OrdinaryBaseTheory ⊆ T) (ho : ∀ θ ∈ T, SecondOrderIsOrdinary θ) :
    φ ∈ consequences T ↔ translate φ.val ∈ consequences T := by
  change OrdinaryHenkinBridge.CalculusProvable T (.arith φ.val) ↔
    OrdinaryHenkinBridge.CalculusProvable T (.arith (ordinaryEquivalent.{0} φ.val))
  rw [OrdinaryHenkinBridge.calculusProvable_iff_semantic hb ho (show SecondOrderIsOrdinary (.arith φ.val) from φ.property),
    OrdinaryHenkinBridge.calculusProvable_iff_semantic hb ho (show SecondOrderIsOrdinary (.arith (ordinaryEquivalent.{0} φ.val))
      from ordinaryEquivalent_isOrdinary _)]
  constructor
  · intro h M _ S hi hm
    exact (holds_ordinaryEquivalent hi φ.val Fin.elim0 Fin.elim0).mpr (h M S hi hm)
  · intro h M _ S hi hm
    exact (holds_ordinaryEquivalent hi φ.val Fin.elim0 Fin.elim0).mp (h M S hi hm)

private theorem ordinary_pure (T : FirstOrderProof.Theory) (hb : ISigmaTheory 1 ⊆ T) (φ : Sentence) :
    φ ∈ consequences (ordinaryFirstOrderTheory.{0} T) ↔ φ.val ∈ Cn T :=
  (sentence_mem φ (ordinaryBaseTheory_subset_firstOrder T) (fun _ h ↦ ordinaryFirstOrderTheory_isOrdinary h)).trans
    (OrdinaryHenkinBridge.calculusProvable_firstOrder_iff hb φ.val)

theorem mem_g (φ : Sentence) : φ ∈ G ↔ φ.val ∈ FirstOrderComparison.G :=
  ordinary_pure GPHPBaseTheory (fun _ h ↦ Or.inl h) φ

theorem mem_c (φ : Sentence) : φ ∈ C ↔ φ.val ∈ FirstOrderComparison.C :=
  ordinary_pure CBase (fun _ h ↦ Or.inl h) φ

theorem mem_w (φ : Sentence) : φ ∈ W ↔ φ.val ∈ FirstOrderComparison.W :=
  ordinary_pure WBase (fun _ h ↦ Or.inl h) φ

theorem mem_h (φ : Sentence) : φ ∈ H ↔ φ.val ∈ FirstOrderComparison.H :=
  (sentence_mem φ ordinaryBaseTheory_subset_rca0RAN (fun _ h ↦ ordinaryRCA0RANTheory_isOrdinary h)).trans
    (translate_mem_h _)

/-- Over IΣ₁, both generalized pigeonhole for Σ₂ formulas and the first-order consequences of
RCA₀ with relative 2-randomness lie between the Σ₂ cardinality and weak pigeonhole
theories. -/
theorem cardinality_and_weakPigeonhole_bound_first_order_theories : (C ⊆ H ∧ H ⊆ W) ∧ (C ⊆ G ∧ G ⊆ W) :=
  ⟨⟨fun φ h ↦ (mem_h _).mpr (c_subset_h ((mem_c φ).mp h)),
    fun φ h ↦ (mem_w _).mpr (h_subset_w ((mem_h φ).mp h))⟩,
    ⟨fun φ h ↦ (mem_g _).mpr (c_subset_g ((mem_c φ).mp h)),
    fun φ h ↦ (mem_w _).mpr (g_subset_w ((mem_g φ).mp h))⟩⟩

theorem strict_theory_bounds_and_incomparability :
    (C ⊂ H ∧ H ⊂ W) ∧ (C ⊂ G ∧ G ⊂ W) ∧ (¬ H ⊆ G) ∧ (¬ G ⊆ H) := by
  obtain ⟨⟨ch,hw⟩,cg,gw⟩ := cardinality_and_weakPigeonhole_bound_first_order_theories
  obtain ⟨_,_,ngh,nhg⟩ := generalizedPigeonhole_randomness_incomparable
  exact ⟨⟨Set.ssubset_iff_subset_ne.mpr ⟨ch,fun e ↦ nhg (e ▸ cg)⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hw,fun e ↦ ngh (e.symm ▸ gw)⟩⟩,
    ⟨Set.ssubset_iff_subset_ne.mpr ⟨cg,fun e ↦ ngh (e ▸ ch)⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨gw,fun e ↦ nhg (e.symm ▸ hw)⟩⟩,nhg,ngh⟩

end Pigeonhole_Principle.FirstOrderComparison.Ordinary
