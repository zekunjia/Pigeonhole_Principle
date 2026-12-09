module

public import Pigeonhole_Principle.ThinningFourPairs
public import Pigeonhole_Principle.ThinningTailLabels

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

noncomputable def frozenFamily (K e : M) (G : ProductFamily (h + 1) M) : ProductFamily h M :=
  fun c v ↦
    let q := v (Fin.last (h + h))
    let p := seqAt K e (modM q 6)
    G c (Fin.snoc
      (Fin.append (Fin.cons (mUnpair1 p) (fun j : Fin h ↦ v (Fin.castAdd h j).castSucc))
        (Fin.cons (mUnpair2 p) (fun j : Fin h ↦ v (Fin.natAdd h j).castSucc)))
      (divM q 6))

theorem delta0_frozenFamily (hI0 : ModelsISigma 0 M ∅) (K e : M)
    (G : ProductFamily (h + 1) M) (hG : ∀ c, Delta0Function (G c)) (c : Fin 3) :
    Delta0Function (frozenFamily K e G c) := by
  have hp : Delta0Function (fun v : Fin (h + h + 1) → M ↦
      seqAt K e (modM (v (Fin.last (h + h))) 6)) :=
    .seq hI0 (.const K) (.const e) (delta0_remainder hI0 (.var _) (.const 6))
  have hx (j : Fin (h + 1)) : Delta0Function (fun v : Fin (h + h + 1) → M ↦
      (Fin.cons (mUnpair1 (seqAt K e (modM (v (Fin.last (h + h))) 6)))
        (fun i : Fin h ↦ v (Fin.castAdd h i).castSucc) : Fin (h + 1) → M) j) := by
    cases j using Fin.cases with
    | zero => exact .unpairLeft hI0 hp
    | succ j => exact .var _
  have hy (j : Fin (h + 1)) : Delta0Function (fun v : Fin (h + h + 1) → M ↦
      (Fin.cons (mUnpair2 (seqAt K e (modM (v (Fin.last (h + h))) 6)))
        (fun i : Fin h ↦ v (Fin.natAdd h i).castSucc) : Fin (h + 1) → M) j) := by
    cases j using Fin.cases with
    | zero => exact .unpairRight hI0 hp
    | succ j => exact .var _
  exact delta0_product_evaluation hG hx hy (Delta0Function.quotient hI0 (.var _) (.const 6)) c

theorem frozenFamily_eval (hI0 : ModelsISigma 0 M ∅) (K e : M)
    (G : ProductFamily (h + 1) M) (ℓ j : M) (hj : j < 6)
    (p : Pair M) (hp : seqAt K e j = mPair p.left p.right) (s : Fin h → Pair M) :
    productValue (frozenFamily K e G) (6 * ℓ + j) s = productValue G ℓ (Fin.cons p s) := by
  have hdm := divM_eq_and_modM_eq (a := 6 * ℓ + j) (q := ℓ) (r := j) rfl hj
  have hl : (fun i : Fin (h + 1) ↦ ((Fin.cons p s : Fin (h + 1) → Pair M) i).left) =
      Fin.cons p.left (fun i ↦ (s i).left) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hr : (fun i : Fin (h + 1) ↦ ((Fin.cons p s : Fin (h + 1) → Pair M) i).right) =
      Fin.cons p.right (fun i ↦ (s i).right) := by
    funext i
    cases i using Fin.cases <;> rfl
  funext c
  simp only [productValue, productVector, frozenFamily, Fin.snoc_last,
    Fin.snoc_castSucc, Fin.append_left, Fin.append_right, hdm.1, hdm.2, hp,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0, hl, hr]

theorem quotient_six_lt (hI0 : ModelsISigma 0 M ∅) {q k : M} (hq : q < 6 * k) : divM q 6 < k := by
  by_contra hn
  have he := mul_divM_add_modM hI0 (a := q) (by norm_num : (0 : M) < 6)
  have hle : 6 * k ≤ q :=
    (mul_le_mul_of_nonneg_left (not_lt.mp hn) zero_le).trans (le_self_add.trans he.le)
  exact not_lt_of_ge hle hq

theorem frozenFamily_maps (hI0 : ModelsISigma 0 M ∅) {B V : Fin h → M}
    (B₀ W₀ k d K e : M) (P : FourIn (maskSet B₀ W₀))
    (hrow : ∀ j : Fin 6, seqAt K e (j.val : M) = mPair (P.pairs j).left (P.pairs j).right)
    (G : ProductFamily (h + 1) M)
    (hG : ProductMaps G k (Fin.cons B₀ B) (Fin.cons W₀ V) d) :
    ProductMaps (frozenFamily K e G) (6 * k) B V d := by
  intro q hq s hs
  have hr : modM q 6 < 6 := modM_lt hI0 (by norm_num : (0 : M) < 6)
  obtain ⟨j, hj⟩ := exists_fin_cast_of_lt_natCast 6 (by simpa only [Nat.cast_ofNat] using hr)
  have hm : BoxMem (Fin.cons B₀ B) (Fin.cons W₀ V) (Fin.cons (P.pairs j) s) := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨P.support_subset (P.pairs_mem j).1, P.support_subset (P.pairs_mem j).2⟩
    | succ i => exact hs i
  have hmaps := hG _ (quotient_six_lt hI0 hq) _ hm
  have hqeq : q = 6 * divM q 6 + (j.val : M) := by
    rw [hj]
    exact (mul_divM_add_modM hI0 (a := q) (by norm_num : (0 : M) < 6)).symm
  have he := frozenFamily_eval hI0 K e G (divM q 6) (j.val : M)
    (by simpa only [hj] using hr) (P.pairs j) (hrow j) s
  rw [← hqeq] at he
  rw [he]
  exact hmaps

theorem frozenFamily_covers (hI0 : ModelsISigma 0 M ∅) {B₀ W₀ : M}
    (P : FourIn (maskSet B₀ W₀)) (k K e : M)
    (hrow : ∀ j : Fin 6, seqAt K e (j.val : M) = mPair (P.pairs j).left (P.pairs j).right)
    (G : ProductFamily (h + 1) M) (ℓ : M) (hℓ : ℓ < k) (p : Pair M) (hp : p.In P.support)
    (s : Fin h → Pair M) :
    ∃ q < 6 * k, productValue (frozenFamily K e G) q s = productValue G ℓ (Fin.cons p s) := by
  obtain ⟨j, rfl⟩ := P.pairs_cover p hp
  have hj : (j.val : M) < 6 := by
    simpa only [Nat.cast_ofNat] using ExpArith.natCast_strictMono j.isLt
  refine ⟨6 * ℓ + (j.val : M), ?_, frozenFamily_eval hI0 K e G ℓ (j.val : M) hj _ (hrow j) s⟩
  simpa only [mul_comm] using labelCode_lt hℓ hj

end Pigeonhole_Principle.Thinning
