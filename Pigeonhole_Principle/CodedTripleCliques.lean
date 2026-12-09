module

public import Pigeonhole_Principle.CodedPairProductDefinability
public import Pigeonhole_Principle.DefinableCardinality

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def tripleIndexBound (d : M) : M := tripleCode d d d + 1

theorem tripleCode_lt_bound (hI0 : ModelsISigma 0 M ∅)
    {d x y z : M} (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d) :
    tripleCode x y z < tripleIndexBound d := by
  apply lt_of_le_of_lt _ (ExpArith.lt_add_one _)
  exact le_trans (mPair_mono_left hI0 hx)
    (mPair_mono_right hI0 (le_trans (mPair_mono_left hI0 hy) (mPair_mono_right hI0 hz)))

theorem TripleBelow.lt_bound (hI0 : ModelsISigma 0 M ∅) {d τ : M}
    (hτ : TripleBelow d τ) : τ < tripleIndexBound d := by
  rw [← tripleCode_components hI0 τ]
  exact tripleCode_lt_bound hI0 (le_of_lt (lt_trans hτ.1 (lt_trans hτ.2.1 hτ.2.2)))
    (le_of_lt (lt_trans hτ.2.1 hτ.2.2)) hτ.2.2.le

def TripleSet (d R : M) : Prop :=
  R < exp2 (tripleIndexBound d) ∧
    ∀ τ < tripleIndexBound d, bitM R τ = 1 → TripleBelow d τ

def IsTripleClique (d R H : M) : Prop :=
  ∀ x < d, ∀ y < d, ∀ z < d, x < y → y < z →
    bitM H x = 1 → bitM H y = 1 → bitM H z = 1 →
      bitM R (tripleCode x y z) = 1

def CliqueBound (d R C : M) : Prop :=
  ∀ H < exp2 d, IsTripleClique d R H → cardMask d H ≤ C

theorem IsTripleClique.mono_graph {d R Q H : M}
    (h : IsTripleClique d R H)
    (hRQ : ∀ x < d, ∀ y < d, ∀ z < d, x < y → y < z →
      bitM R (tripleCode x y z) = 1 → bitM Q (tripleCode x y z) = 1) :
    IsTripleClique d Q H := by
  intro x hx y hy z hz hxy hyz hHx hHy hHz
  exact hRQ x hx y hy z hz hxy hyz (h x hx y hy z hz hxy hyz hHx hHy hHz)

theorem IsTripleClique.mono_vertices {d R H H' : M}
    (h : IsTripleClique d R H) (hsub : MaskSubset d H' H) :
    IsTripleClique d R H' := by
  intro x hx y hy z hz hxy hyz hHx hHy hHz
  exact h x hx y hy z hz hxy hyz (hsub x hx hHx) (hsub y hy hHy) (hsub z hz hHz)

theorem CliqueBound.mono_graph {d R Q C : M} (h : CliqueBound d Q C)
    (hRQ : ∀ x < d, ∀ y < d, ∀ z < d, x < y → y < z →
      bitM R (tripleCode x y z) = 1 → bitM Q (tripleCode x y z) = 1) :
    CliqueBound d R C := fun H hH hcl ↦ h H hH (hcl.mono_graph hRQ)

theorem CliqueBound.mono_bound {d R C C' : M}
    (h : CliqueBound d R C) (hCC' : C ≤ C') : CliqueBound d R C' :=
  fun H hH hcl ↦ le_trans (h H hH hcl) hCC'

theorem cliqueBound_of_vertex_bound (hI0 : ModelsISigma 0 M ∅) (d R : M) :
    CliqueBound d R d := by
  intro H _hH _hcl
  exact cardMask_le hI0 d H

theorem Delta0Function.tripleIndexBound {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {d : (Fin q → M) → M} (hd : Delta0Function d) :
    Delta0Function (fun v ↦ tripleIndexBound (d v)) :=
  (hd.tripleCode hI0 hd hd).add (.const 1)

theorem delta0_isTripleClique (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 3 → M ↦ IsTripleClique (v 0) (v 1) (v 2)) := by
  have ht : Delta0Function (fun v : Fin 6 → M ↦ tripleCode (v 3) (v 4) (v 5)) :=
    .tripleCode hI0 (.var 3) (.var 4) (.var 5)
  have hb : Delta0Definable (fun v : Fin 6 → M ↦
      v 3 < v 4 → v 4 < v 5 → bitM (v 2) (v 3) = 1 →
      bitM (v 2) (v 4) = 1 → bitM (v 2) (v 5) = 1 → bitM (v 1) (tripleCode (v 3) (v 4) (v 5)) = 1) :=
    ((Delta0Function.var 3).lt (.var 4)).imp
      (((Delta0Function.var 4).lt (.var 5)).imp
        (((Delta0Function.bit hI0 (.var 2) (.var 3)).eq (.const 1)).imp
          (((Delta0Function.bit hI0 (.var 2) (.var 4)).eq (.const 1)).imp
            (((Delta0Function.bit hI0 (.var 2) (.var 5)).eq (.const 1)).imp
              ((Delta0Function.bit hI0 (.var 1) ht).eq (.const 1))))))
  exact (((hb.bounded_all (TermDefinable.var (0 : Fin 5))).bounded_all
    (TermDefinable.var (0 : Fin 4))).bounded_all
    (TermDefinable.var (0 : Fin 3))).congr (fun _ ↦ Iff.rfl)

theorem delta0_cliqueBound (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 3 → M ↦ CliqueBound (v 0) (v 1) (v 2)) := by
  have hc : Delta0Function (fun v : Fin 4 → M ↦ cardMask (v 0) (v 3)) :=
    .card hI0 (.var 0) (.var 3)
  have hb : Delta0Definable (fun v : Fin 4 → M ↦
      IsTripleClique (v 0) (v 1) (v 3) → cardMask (v 0) (v 3) ≤ v 2) :=
    ((delta0_isTripleClique hI0).reindex ![0, 1, 3]).imp (hc.le (.var 2))
  exact (hb.bounded_all_function ((Delta0Function.var (0 : Fin 3)).exp2)).congr
    (fun _ ↦ Iff.rfl)

theorem delta0_tripleSet (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ TripleSet (v 0) (v 1)) := by
  have hbound : Delta0Function (fun v : Fin 2 → M ↦ tripleIndexBound (v 0)) :=
    .tripleIndexBound hI0 (.var 0)
  have hb : Delta0Definable (fun v : Fin 3 → M ↦
      bitM (v 1) (v 2) = 1 → TripleBelow (v 0) (v 2)) :=
    ((Delta0Function.bit hI0 (.var 1) (.var 2)).eq (.const 1)).imp
      ((delta0_tripleBelow hI0).reindex ![0, 2])
  exact (((Delta0Function.var 1).lt hbound.exp2).and
    (hb.bounded_all_function hbound)).congr (fun _ ↦ Iff.rfl)

def ProductTripleImage (h L W k F τ : M) : Prop :=
  ∃ i < k, ∃ π < pairProductBound h L,
    SelectedPairProduct h L W π ∧ rowAt (rowAt F i) π = τ

def ProductTripleMaps (h L W k F d : M) : Prop :=
  ∀ i < k, ∀ π : M, SelectedPairProduct h L W π → TripleBelow d (rowAt (rowAt F i) π)

theorem ProductTripleImage.tripleBelow {h L W k F d τ : M}
    (hF : ProductTripleMaps h L W k F d) (hτ : ProductTripleImage h L W k F τ) :
    TripleBelow d τ := by
  obtain ⟨i, hi, π, _hπ, hs, rfl⟩ := hτ
  exact hF i hi π hs

theorem ProductTripleImage.mono {h L U V k F τ : M}
    (hUV : SelectionRefines h L U V) (hτ : ProductTripleImage h L U k F τ) :
    ProductTripleImage h L V k F τ := by
  obtain ⟨i, hi, π, hπ, hs, he⟩ := hτ
  exact ⟨i, hi, π, hπ, hs.mono hUV, he⟩

theorem delta0_productTripleImage (hI0 : ModelsISigma 0 M ∅) (h L W k F : M) :
    Delta0Definable (fun v : Fin 1 → M ↦ ProductTripleImage h L W k F (v 0)) := by
  have hs : Delta0Definable (fun v : Fin 3 → M ↦ SelectedPairProduct h L W (v 2)) :=
    (delta0_selectedPairProduct hI0).comp
      ![fun _ : Fin 3 → M ↦ h, fun _ ↦ L, fun _ ↦ W, fun v ↦ v 2]
      (by intro j; fin_cases j; exact .const _; exact .const _; exact .const _; exact .var 2)
  have he : Delta0Definable (fun v : Fin 3 → M ↦ rowAt (rowAt F (v 1)) (v 2) = v 0) :=
    (Delta0Function.rowAt hI0 (.rowAt hI0 (.const F) (.var 1)) (.var 2)).eq (.var 0)
  exact (((hs.and he).bounded_ex (.const (pairProductBound h L))).bounded_ex
    (.const k)).congr (fun _ ↦ Iff.rfl)

theorem exists_productTripleImage_mask (hI0 : ModelsISigma 0 M ∅)
    (h L W k F d : M) (hF : ProductTripleMaps h L W k F d) :
    ∃ R : M, TripleSet d R ∧
      ∀ τ < tripleIndexBound d, bitM R τ = 1 ↔ ProductTripleImage h L W k F τ := by
  obtain ⟨R, hR, hbits⟩ := (delta0_productTripleImage hI0 h L W k F).exists_bitmask
    hI0 (tripleIndexBound d)
  exact ⟨R, ⟨hR, fun τ hτ hbit ↦ ((hbits τ hτ).mp hbit).tripleBelow hF⟩, hbits⟩

end Pigeonhole_Principle
