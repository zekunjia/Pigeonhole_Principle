module

public import Pigeonhole_Principle.StarBlockSchemes
public import Pigeonhole_Principle.CodedSetOperations
public import Pigeonhole_Principle.UniformColorFamilies

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem singleton_mask_bits (hI0 : ModelsISigma 0 M ∅) (x y : M) :
    bitM (exp2 x) y = 1 ↔ y = x := by
  have h := (insert_bit hI0 (x + 1) 0 x (exp2_pos _) (ExpArith.lt_add_one x)
    (bitM_zero x)).2.2 y
  simpa only [zero_add, bitM_zero, zero_ne_one, or_false] using h

theorem singleton_mask_card (hI0 : ModelsISigma 0 M ∅) {B x : M} (hx : x < B) :
    cardMask B (exp2 x) = 1 := by
  have h := (insert_bit hI0 B 0 x (exp2_pos _) hx (bitM_zero x)).2.1
  simpa only [zero_add, cardMask_zero hI0] using h

theorem exists_singleton_blocks (hI0 : ModelsISigma 0 M ∅) (B R D : M)
    (hsize : D ≤ cardMask B R) : ∃ X : M, IsBlockSequence B R D 1 X := by
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B R D hsize
  have hf : Delta0Function (fun w : Fin 1 → M ↦ exp2 (seqAt B e (w 0))) :=
    (Delta0Function.seqEntry hI0 (.const B) (.const e) (.var 0)).exp2
  obtain ⟨X, hX, hrow⟩ := hf.exists_seq_code hI0 B D (by
    intro j hj
    exact exp2_strictMono (hentry j hj).1)
  have hrow' : ∀ j < D, seqAt B X j = exp2 (seqAt B e j) := hrow
  refine ⟨X, hX, ?_, ?_⟩
  · intro j hj
    rw [hrow' j hj]
    refine ⟨singleton_mask_card hI0 (hentry j hj).1, ?_⟩
    intro x _hx hbit
    rw [(singleton_mask_bits hI0 _ _).mp hbit]
    exact (hentry j hj).2.1
  · intro j hj k hk hne x _hx hbits
    rw [hrow' j hj, hrow' k hk, singleton_mask_bits hI0, singleton_mask_bits hI0] at hbits
    have heq := hbits.1.symm.trans hbits.2
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact ne_of_lt (hinc j k hjk hk) heq
    · exact ne_of_lt (hinc k j hkj hj) heq.symm

namespace PresentedColoring

theorem GoodBlockPoint.persistent {P : PresentedColoring n M}
    (hI0 : ModelsISigma 0 M ∅) {R O t k x : M} (hk : 0 < k)
    (h : P.GoodBlockPoint R O t k x) : P.PersistentOutgoingStar R O x := by
  obtain ⟨i, hi, hall⟩ := h.2
  refine ⟨i, hi, fun B ↦ ?_⟩
  obtain ⟨Y, _hY, hcard, K, Z, _hZ, hy⟩ := hall B
  obtain ⟨y, hyB, hYy, _hmin⟩ := exists_least_bit hI0 P.bound Y (hcard.symm ▸ hk)
  have hstar := hy y hyB hYy
  exact ⟨y, hstar.1, hstar.2.1,
    (P.witness_iff_rel x y i).mp ⟨seqAt K Z y, hstar.2.2⟩⟩

theorem BlockConclusion.star {P : PresentedColoring n M}
    (hI0 : ModelsISigma 0 M ∅) {D : M} (h : P.BlockConclusion D 1 1 1) :
    P.StarConclusion D := by
  intro R hR hsub O hO hsize
  obtain ⟨X, hX⟩ := exists_singleton_blocks hI0 P.bound R D hsize
  obtain ⟨j, hj, hgood⟩ := h R hR hsub O hO X hX
  have hc := (hX.2.1 j hj).1
  obtain ⟨x, hx, hmem, _hmin⟩ := exists_least_bit hI0 P.bound (seqAt P.bound X j)
    (hc.symm ▸ zero_lt_one)
  exact ⟨x, hx, (hX.2.1 j hj).2 x hx hmem,
    (hgood x hx hmem).persistent hI0 zero_lt_one⟩

theorem not_persistent_of_resolved_star (P : PresentedColoring n M)
    {R O x : M}
    (hresolved : ∃ B : M, ∀ y < P.bound, y ≠ x → P.Resolved B x y) :
    ¬ P.PersistentOutgoingStar R O x := by
  obtain ⟨B, hB⟩ := hresolved
  rintro ⟨i, _hi, hall⟩
  obtain ⟨y, hxy, hun, _hc⟩ := hall B
  exact hun (hB y hxy.2.1 hxy.2.2.2.2.1.symm)

end PresentedColoring

theorem BlockSentence.star {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {ρ : FOFormula (p + 4)} {hρ : ρ.IsPi n} (h : BlockSentence (M := M) ρ hρ) :
    StarSentence (M := M) ρ hρ := by
  intro a ha
  obtain ⟨D, hD⟩ := h a ha 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  exact ⟨D, fun v B A hA hP hno ↦ (hD v B A hA hP hno).star hI0⟩

theorem RestrictedBlockSentence.star {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {ρ : FOFormula (p + 4)} {hρ : ρ.IsPi n} (h : RestrictedBlockSentence hI0 ρ hρ) :
    RestrictedStarSentence hI0 ρ hρ := by
  intro a ha
  obtain ⟨D, hD⟩ := h a ha 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  exact ⟨D, fun v B A hA hP hno hrest ↦ (hD v B A hA hP hno hrest).star hI0⟩

theorem StarSentence.restricted {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {ρ : FOFormula (p + 4)} {hρ : ρ.IsPi n} (h : StarSentence (M := M) ρ hρ) :
    RestrictedStarSentence hI0 ρ hρ := by
  intro a ha
  obtain ⟨N, hN⟩ := h a ha
  exact ⟨N, fun v B A hA hP hno _hrest ↦ hN v B A hA hP hno⟩

theorem BlockSentence.restricted {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {ρ : FOFormula (p + 4)} {hρ : ρ.IsPi n} (h : BlockSentence (M := M) ρ hρ) :
    RestrictedBlockSentence hI0 ρ hρ := by
  intro a ha t k l ht hk hl
  obtain ⟨D, hD⟩ := h a ha t k l ht hk hl
  exact ⟨D, fun v B A hA hP hno _hrest ↦ hD v B A hA hP hno⟩

theorem ModelsBlock.star (hI0 : ModelsISigma 0 M ∅) (h : ModelsBlock n M) :
    ModelsStar n M := fun ρ hρ ↦ (h ρ hρ).star hI0

theorem ModelsRestrictedBlock.star (hI0 : ModelsISigma 0 M ∅)
    (h : ModelsRestrictedBlock n M hI0) : ModelsRestrictedStar n M hI0 :=
  fun ρ hρ ↦ (h ρ hρ).star hI0

theorem ModelsStar.restricted (hI0 : ModelsISigma 0 M ∅) (h : ModelsStar n M) :
    ModelsRestrictedStar n M hI0 := fun ρ hρ ↦ (h ρ hρ).restricted hI0

theorem ModelsBlock.restricted (hI0 : ModelsISigma 0 M ∅) (h : ModelsBlock n M) :
    ModelsRestrictedBlock n M hI0 := fun ρ hρ ↦ (h ρ hρ).restricted hI0

end Pigeonhole_Principle
