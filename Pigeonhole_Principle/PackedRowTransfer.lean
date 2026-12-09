module

public import Pigeonhole_Principle.CodedPairProductRows
public import Pigeonhole_Principle.CofinalHullWitnessBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M] {e : A → M} {k : ℕ}

theorem IsSigmaElementary.map_mUnpair1 (he : IsSigmaElementary k e)
    (hA0 : ModelsISigma 0 A ∅) (hM0 : ModelsISigma 0 M ∅) (x : A) :
    e (mUnpair1 x) = mUnpair1 (e x) := by
  calc
    e (mUnpair1 x) = mUnpair1 (mPair (e (mUnpair1 x)) (e (mUnpair2 x))) :=
      (mUnpair1_mPair hM0 _ _).symm
    _ = mUnpair1 (e x) := by rw [← he.map_mPair hA0 hM0, mPair_mUnpair hA0]

theorem IsSigmaElementary.map_mUnpair2 (he : IsSigmaElementary k e)
    (hA0 : ModelsISigma 0 A ∅) (hM0 : ModelsISigma 0 M ∅) (x : A) :
    e (mUnpair2 x) = mUnpair2 (e x) := by
  calc
    e (mUnpair2 x) = mUnpair2 (mPair (e (mUnpair1 x)) (e (mUnpair2 x))) :=
      (mUnpair2_mPair hM0 _ _).symm
    _ = mUnpair2 (e x) := by rw [← he.map_mPair hA0 hM0, mPair_mUnpair hA0]

theorem IsSigmaElementary.map_rowAt (he : IsSigmaElementary k e)
    (hA0 : ModelsISigma 0 A ∅) (hM0 : ModelsISigma 0 M ∅) (R j : A) :
    e (rowAt R j) = rowAt (e R) (e j) := by
  rw [rowAt, rowAt, he.map_seqAt hA0 hM0, he.map_mUnpair1 hA0 hM0,
    he.map_mUnpair2 hA0 hM0]

theorem Delta0Function.exists_packed_row {f : (Fin 1 → M) → M}
    (hf : Delta0Function f) (hI0 : ModelsISigma 0 M ∅) (b : M) :
    ∃ R : M, ∀ j < b, Pigeonhole_Principle.rowAt R j = f ![j] := by
  obtain ⟨K, c, _hc, hs⟩ := hf.exists_interval_code hI0 b
  exact ⟨ExpArith.mPair K c, fun j hj ↦ (rowAt_pair hI0 K c j).trans (hs j hj)⟩

theorem exists_fin_cast_of_lt_natCast (n : ℕ) {j : M} (hj : j < (n : M)) :
    ∃ i : Fin n, (i.val : M) = j := by
  induction n with
  | zero => rw [Nat.cast_zero] at hj; exact (not_lt_of_ge zero_le hj).elim
  | succ n ih =>
    rw [Nat.cast_add_one] at hj
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hlt | heq
    · obtain ⟨i, hi⟩ := ih hlt
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, heq.symm⟩

theorem exists_mapped_row_cons (he : IsSigmaElementary k e)
    (hA0 : ModelsISigma 0 A ∅) (hM0 : ModelsISigma 0 M ∅)
    (h : ℕ) (L x : A) :
    ∃ T : A, rowAt (e T) 0 = e x ∧
      ∀ j < (h : M), rowAt (e T) (j + 1) = rowAt (e L) j := by
  obtain ⟨T, hT0, hT⟩ := exists_row_cons hA0 (h : A) L x
  refine ⟨T, ?_, ?_⟩
  · have ht := congrArg e hT0
    simpa only [he.map_rowAt hA0 hM0, he.map_zero] using ht
  · intro j hj
    obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
    have hiA : (i.val : A) < (h : A) := natCast_strictMono i.isLt
    have ht := congrArg e (hT (i.val : A) hiA)
    simpa only [he.map_rowAt hA0 hM0, he.map_add, he.map_one, he.map_natCast] using ht

end Pigeonhole_Principle
