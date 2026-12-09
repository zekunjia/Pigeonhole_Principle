module

public import Pigeonhole_Principle.PairColor
public import Pigeonhole_Principle.CodedSetOperations

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem MaskSubset.refl (B A : M) : MaskSubset B A A := fun _ _ h ↦ h

theorem MaskSubset.trans {B A D H : M}
    (hHD : MaskSubset B H D) (hDA : MaskSubset B D A) : MaskSubset B H A :=
  fun x hx hbit ↦ hDA x hx (hHD x hx hbit)

theorem PairHomogeneous.mono {B H D C i : M}
    (hhom : PairHomogeneous B D C i) (hsub : MaskSubset B H D) :
    PairHomogeneous B H C i := by
  intro x hx y hy hHx hHy hxy
  exact hhom x hx y hy (hsub x hx hHx) (hsub y hy hHy) hxy

theorem HasHomogeneousMask.mono {B C A D a i : M}
    (hhom : HasHomogeneousMask B C D a i) (hsub : MaskSubset B D A) :
    HasHomogeneousMask B C A a i := by
  obtain ⟨H, hH, hcard, hHD, hcol⟩ := hhom
  exact ⟨H, hH, hcard, hHD.trans hsub, hcol⟩

theorem HasHomogeneousMask.zero (hI0 : ModelsISigma 0 M ∅) (B C A i : M) :
    HasHomogeneousMask B C A 0 i := by
  refine ⟨0, exp2_pos B, cardMask_zero hI0 B, ?_, ?_⟩
  · intro x _ hbit
    exact (zero_ne_one ((bitM_zero x).symm.trans hbit)).elim
  · intro x _ _ _ hbit
    exact (zero_ne_one ((bitM_zero x).symm.trans hbit)).elim

theorem pairHomogeneous_insert_least (hI0 : ModelsISigma 0 M ∅)
    (B H C i x : M) (hH : H < exp2 B) (hx : x < B)
    (hhom : PairHomogeneous B H C i)
    (hgreater : ∀ t < B, bitM H t = 1 → x < t)
    (hstar : ∀ t < B, bitM H t = 1 → pairColor C x t = i) :
    PairHomogeneous B (H + exp2 x) C i := by
  have hzero : bitM H x = 0 := by
    rcases bitM_eq_zero_or_one hI0 H x with hz | ho
    · exact hz
    · exact (lt_irrefl x (hgreater x hx ho)).elim
  obtain ⟨_, _, hbits⟩ := insert_bit hI0 B H x hH hx hzero
  intro p hp q hq hHp hHq hpq
  rcases (hbits p).mp hHp with hpx | hpH
  · subst p
    rcases (hbits q).mp hHq with hqx | hqH
    · subst q
      exact (lt_irrefl _ hpq).elim
    · exact hstar q hq hqH
  · rcases (hbits q).mp hHq with hqx | hqH
    · subst q
      exact (not_lt_of_ge (le_of_lt (hgreater p hp hpH)) hpq).elim
    · exact hhom p hp q hq hpH hqH hpq

theorem HasHomogeneousMask.extend_least (hI0 : ModelsISigma 0 M ∅)
    {B C A D a i x : M} (hhom : HasHomogeneousMask B C D a i)
    (hsub : MaskSubset B D A) (hx : x < B) (hxA : bitM A x = 1)
    (hgreater : ∀ t < B, bitM D t = 1 → x < t)
    (hstar : ∀ t < B, bitM D t = 1 → pairColor C x t = i) :
    HasHomogeneousMask B C A (a + 1) i := by
  obtain ⟨H, hH, hcard, hHD, hcol⟩ := hhom
  have hzero : bitM H x = 0 := by
    rcases bitM_eq_zero_or_one hI0 H x with hz | ho
    · exact hz
    · exact (lt_irrefl x (hgreater x hx (hHD x hx ho))).elim
  obtain ⟨hbound, hcard', hbits⟩ := insert_bit hI0 B H x hH hx hzero
  refine ⟨H + exp2 x, hbound, by rw [hcard', hcard], ?_, ?_⟩
  · intro t ht hbit
    rcases (hbits t).mp hbit with htx | hHt
    · simpa only [htx] using hxA
    · exact hsub t ht (hHD t ht hHt)
  · exact pairHomogeneous_insert_least hI0 B H C i x hH hx hcol
      (fun t ht hbit ↦ hgreater t ht (hHD t ht hbit))
      (fun t ht hbit ↦ hstar t ht (hHD t ht hbit))

end Pigeonhole_Principle
