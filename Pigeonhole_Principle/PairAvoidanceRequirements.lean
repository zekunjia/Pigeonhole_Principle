module

public import Pigeonhole_Principle.ExponentialPairRamsey
public import Pigeonhole_Principle.PackedRowTransfer
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def PairClique (y H : M) (R : M → M → Prop) : Prop :=
  ∀ u v : M, u < v → v < y → bitM H u = 1 → bitM H v = 1 → R u v

theorem exists_pair_avoiding_mask {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (R : M → M → Prop) (hR : PiDefinable n (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (y Y a t : M) (hY : Y < exp2 y) (ha : t ≤ a)
    (hsize : exp2 (2 * a) ≤ cardMask y Y)
    (hno : ∀ H < exp2 y, t ≤ cardMask y H → ¬ PairClique y H R) :
    ∃ H < exp2 y, cardMask y H = a ∧ MaskSubset y H Y ∧
      PairClique y H (fun u v ↦ ¬ R u v) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hP : PiDefinable n (fun v : Fin 1 → M ↦ R (mUnpair1 (v 0)) (mUnpair2 (v 0))) :=
    (hR.comp ![fun v : Fin 1 → M ↦ mUnpair1 (v 0), fun v ↦ mUnpair2 (v 0)]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 0)
          · exact .unpairRight hI0 (.var 0))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨C, _hC, hCs⟩ := hP.exists_bitmask hI (pairIndexBound y)
  have hcolor (u v : M) (huv : u < v) (hv : v < y) :
      pairColor C u v = 1 ↔ R u v := by
    have hpair := mPair_lt_pairIndexBound hI0 (huv.trans hv).le hv.le
    simpa only [pairColor, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
      Matrix.cons_val_zero] using hCs (mPair u v) hpair
  obtain ⟨i, hi, H, hH, hcard, hsub, hhom⟩ :=
    coded_ramsey_pairs_exponential hI0 y C Y a hY hsize
  obtain ⟨j, hj⟩ := exists_fin_cast_of_lt_natCast 2 (by simpa only [Nat.cast_ofNat] using hi)
  fin_cases j
  · have hi0 : i = 0 := by simpa only [Fin.val_zero, Nat.cast_zero] using hj.symm
    rw [hi0] at hhom
    refine ⟨H, hH, hcard, hsub, ?_⟩
    intro u v huv hv huH hvH hRuv
    have hh := hhom u (huv.trans hv) v hv huH hvH huv
    exact zero_ne_one (hh.symm.trans ((hcolor u v huv hv).mpr hRuv))
  · have hi1 : i = 1 := by simpa using hj.symm
    rw [hi1] at hhom
    apply False.elim (hno H hH (hcard.symm ▸ ha) ?_)
    intro u v huv hv huH hvH
    exact (hcolor u v huv hv).mp (hhom u (huv.trans hv) v hv huH hvH huv)

end Pigeonhole_Principle
