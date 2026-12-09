module

public import Pigeonhole_Principle.ThinningOneLevel

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

def permuteFamily (G : ProductFamily h M) (e : Fin h ≃ Fin h) : ProductFamily h M :=
  fun c v ↦ G c (Fin.snoc
    (Fin.append (fun j ↦ v (Fin.castAdd h (e.symm j)).castSucc)
      (fun j ↦ v (Fin.natAdd h (e.symm j)).castSucc)) (v (Fin.last (h + h))))

theorem delta0_permuteFamily (G : ProductFamily h M) (e : Fin h ≃ Fin h)
    (hG : ∀ c, Delta0Function (G c)) (c : Fin 3) : Delta0Function (permuteFamily G e c) :=
  delta0_product_evaluation hG (fun _j ↦ .var _) (fun _j ↦ .var _) (.var _) c

theorem permuteFamily_eval (G : ProductFamily h M) (e : Fin h ≃ Fin h)
    (ℓ : M) (s : Fin h → Pair M) :
    productValue (permuteFamily G e) ℓ s = productValue G ℓ (s ∘ e.symm) := by
  funext c
  simp only [productValue, productVector, permuteFamily, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.append_left, Fin.append_right, Function.comp_apply]

theorem BoxMem.permute {B V : Fin h → M} {s : Fin h → Pair M}
    (hs : BoxMem B V s) (e : Fin h ≃ Fin h) : BoxMem (B ∘ e) (V ∘ e) (s ∘ e) :=
  fun j ↦ hs (e j)

theorem ProductMaps.permute {G : ProductFamily h M} {k d : M} {B V : Fin h → M}
    (hG : ProductMaps G k B V d) (e : Fin h ≃ Fin h) :
    ProductMaps (permuteFamily G e) k (B ∘ e) (V ∘ e) d := by
  intro ℓ hℓ s hs
  have hm : BoxMem B V (s ∘ e.symm) := by
    intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs (e.symm j)
  rw [permuteFamily_eval]
  exact hG ℓ hℓ _ hm

theorem ProductImageClique.permute {G : ProductFamily h M} {k : M} {B V : Fin h → M}
    {S : Set M} (hC : ProductImageClique G k B V S) (e : Fin h ≃ Fin h) :
    ProductImageClique (permuteFamily G e) k (B ∘ e) (V ∘ e) S := by
  intro T
  obtain ⟨ℓ, hℓ, s, hs, he⟩ := hC T
  have hseq : (s ∘ e) ∘ e.symm = s := by funext j; simp
  refine ⟨ℓ, hℓ, s ∘ e, hs.permute e, fun c ↦ ?_⟩
  rw [congrFun (permuteFamily_eval G e ℓ (s ∘ e)) c, hseq]
  exact he c

theorem ProductImageClique.unpermute {G : ProductFamily h M} {k : M} {B V : Fin h → M}
    {S : Set M} (e : Fin h ≃ Fin h)
    (hC : ProductImageClique (permuteFamily G e) k (B ∘ e) (V ∘ e) S) :
    ProductImageClique G k B V S := by
  intro T
  obtain ⟨ℓ, hℓ, s, hs, he⟩ := hC T
  refine ⟨ℓ, hℓ, s ∘ e.symm, ?_, fun c ↦ ?_⟩
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs (e.symm j)
  · rw [← congrFun (permuteFamily_eval G e ℓ s) c]
    exact he c

theorem productCliqueBound_permute_iff (G : ProductFamily h M) (e : Fin h ≃ Fin h)
    (k : M) (B V : Fin h → M) (d C : M) :
    ProductCliqueBound (permuteFamily G e) k (B ∘ e) (V ∘ e) d C ↔
      ProductCliqueBound G k B V d C := by
  constructor
  · intro hC H hH hc
    exact hC H hH (hc.permute e)
  · intro hC H hH hc
    exact hC H hH (hc.unpermute e)

theorem productCliqueBound_zero (hI0 : ModelsISigma 0 M ∅) (k : ℕ) (hk : 1 ≤ k)
    (G : ProductFamily 0 M) (B V : Fin 0 → M) (d : M) :
    ProductCliqueBound G (k : M) B V d (3 * (k : M)) := by
  classical
  intro H _hH hC
  by_cases hc : cardMask d H ≤ 2
  · apply hc.trans
    have hkM : (1 : M) ≤ (k : M) := by
      simpa only [Nat.cast_one] using ExpArith.natCast_strictMono.monotone hk
    calc (2 : M) ≤ 3 := by norm_num
         _ = 3 * 1 := (mul_one _).symm
         _ ≤ 3 * (k : M) := mul_le_mul_of_nonneg_left hkM zero_le
  · have hc3 : 3 ≤ cardMask d H := by
      have hh : (2 : M) + 1 ≤ cardMask d H := add_one_le_iff.mpr (lt_of_not_ge hc)
      simpa only [show (2 : M) + 1 = 3 by norm_num] using hh
    obtain ⟨T⟩ := exists_tripleIn_mask hI0 d H hc3
    let f : Fin k × Fin 3 → M := fun p ↦ productValue G (p.1.val : M) Fin.elim0 p.2
    let S : Finset M := Finset.univ.image f
    have hS : S.card ≤ k * 3 := by
      calc S.card ≤ (Finset.univ : Finset (Fin k × Fin 3)).card := Finset.card_image_le
           _ = k * 3 := by simp
    have hsub : maskSet d H ⊆ (S : Set M) := by
      intro x hx
      obtain ⟨ℓ, hℓ, s, _hs, c, he⟩ := hC.exists_occurrence T hx
      obtain ⟨j, hj⟩ := exists_fin_cast_of_lt_natCast k hℓ
      have hs0 : s = Fin.elim0 := funext fun i ↦ i.elim0
      apply Finset.mem_image.mpr
      refine ⟨(j, c), Finset.mem_univ _, ?_⟩
      simpa only [f, hj, hs0] using he
    apply (cardMask_le_finset_card hI0 d H S hsub).trans
    have hcast : (S.card : M) ≤ ((k * 3 : ℕ) : M) :=
      ExpArith.natCast_strictMono.monotone hS
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hcast

end Pigeonhole_Principle.Thinning
