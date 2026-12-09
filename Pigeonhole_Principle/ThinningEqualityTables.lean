module

public import Pigeonhole_Principle.CliqueTransfer
public import Pigeonhole_Principle.BitmaskFunction
public import Pigeonhole_Principle.TupleCoding
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

abbrev ComponentSlot := Fin 3 × Fin 4 × Fin 4
abbrev EqualitySlot := ComponentSlot × ComponentSlot

noncomputable def equalitySlotEquiv : EqualitySlot ≃ Fin 2304 :=
  Fintype.equivFinOfCardEq (by simp [EqualitySlot, ComponentSlot])

variable {M : Type*} [ExpArith M]

theorem exists_equality_table_color (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c)) (k : M) :
    ∃ C : (Fin 4 → M) → M, Delta0Function C ∧
      (∀ v, C v < exp2 (2304 * pairIndexBound k)) ∧
      ∀ v w, C v = C w → ∀ ℓ < k, ∀ m < k,
        ∀ c c' : Fin 3, ∀ i j p q : Fin 4,
          (G c ![ℓ, v i, v j] = G c' ![m, v p, v q] ↔
            G c ![ℓ, w i, w j] = G c' ![m, w p, w q]) := by
  classical
  have hpred (σ : EqualitySlot) : Delta0Definable (fun v : Fin 5 → M ↦
      G σ.1.1 ![mUnpair1 (v (Fin.last 4)), v σ.1.2.1.castSucc, v σ.1.2.2.castSucc] =
        G σ.2.1 ![mUnpair2 (v (Fin.last 4)), v σ.2.2.1.castSucc, v σ.2.2.2.castSucc]) :=
    (delta0_comp_three (hG σ.1.1) (.unpairLeft hI0 (.var 4))
      (.var σ.1.2.1.castSucc) (.var σ.1.2.2.castSucc)).eq
      (delta0_comp_three (hG σ.2.1) (.unpairRight hI0 (.var 4))
        (.var σ.2.2.1.castSucc) (.var σ.2.2.2.castSucc))
  choose E hE hEb hEs using fun σ ↦ (hpred σ).exists_bitmask_function hI0 (pairIndexBound k)
  let C : (Fin 4 → M) → M := fun v ↦
    tupleCode (pairIndexBound k) (fun i : Fin 2304 ↦ E (equalitySlotEquiv.symm i) v)
  have hC : Delta0Function C := .tupleCode (.const _) (fun i ↦ hE (equalitySlotEquiv.symm i))
  have hCb : ∀ v, C v < exp2 (2304 * pairIndexBound k) := by
    intro v
    simpa only [Nat.cast_ofNat, mul_comm] using
      tupleCode_lt hI0 (pairIndexBound k)
        (fun i : Fin 2304 ↦ E (equalitySlotEquiv.symm i) v)
        (fun i ↦ hEb (equalitySlotEquiv.symm i) v)
  have hbits (σ : EqualitySlot) (v : Fin 4 → M) (ℓ m : M) (hℓ : ℓ < k) (hm : m < k) :
      bitM (E σ v) (mPair ℓ m) = 1 ↔
        G σ.1.1 ![ℓ, v σ.1.2.1, v σ.1.2.2] =
          G σ.2.1 ![m, v σ.2.2.1, v σ.2.2.2] := by
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      hEs σ v (mPair ℓ m) (mPair_lt_pairIndexBound hI0 hℓ.le hm.le)
  refine ⟨C, hC, hCb, fun v w he ℓ hℓ m hm c c' i j p q ↦ ?_⟩
  let σ : EqualitySlot := ((c, i, j), (c', p, q))
  have hblock : E σ v = E σ w := by
    have hcv := seqAt_tupleCode hI0 (pairIndexBound k)
      (fun t : Fin 2304 ↦ E (equalitySlotEquiv.symm t) v)
      (fun t ↦ hEb (equalitySlotEquiv.symm t) v) (equalitySlotEquiv σ)
    have hcw := seqAt_tupleCode hI0 (pairIndexBound k)
      (fun t : Fin 2304 ↦ E (equalitySlotEquiv.symm t) w)
      (fun t ↦ hEb (equalitySlotEquiv.symm t) w) (equalitySlotEquiv σ)
    change seqAt (pairIndexBound k) (C v) _ = _ at hcv
    change seqAt (pairIndexBound k) (C w) _ = _ at hcw
    rw [he] at hcv
    simpa only [Equiv.symm_apply_apply] using hcv.symm.trans hcw
  exact (hbits σ v ℓ m hℓ hm).symm.trans
    ((by rw [hblock] : bitM (E σ v) (mPair ℓ m) = 1 ↔
      bitM (E σ w) (mPair ℓ m) = 1).trans (hbits σ w ℓ m hℓ hm))

end Pigeonhole_Principle.Thinning
