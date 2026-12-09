module

public import Pigeonhole_Principle.GroundTripleQueries
public import Pigeonhole_Principle.GeneralRamsey
public import Pigeonhole_Principle.CodedImageMasks
public import Pigeonhole_Principle.CodedUltrapowerSelection
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_triple_outside_coded_union (hI0 : ModelsISigma 0 M ∅)
    (E c σ k q R : M) (hk : 0 < k) (hσ : IncreasingRow c E σ)
    (hR : ∀ j < k, CliqueBound E (rowAt R j) q)
    (hsize : ramseyBound 3 (q + 1) k ≤ c) :
    ∃ τ < tripleIndexBound c, TripleBelow c τ ∧
      ∀ j < k, bitM (rowAt R j) (rowTriple σ τ) ≠ 1 := by
  classical
  by_contra hnot
  have hcover (τ : M) (hτ : TripleBelow c τ) :
      ∃ j < k, bitM (rowAt R j) (rowTriple σ τ) = 1 := by
    by_contra hn
    apply hnot
    exact ⟨τ, hτ.lt_bound hI0, hτ, fun j hj hh ↦ hn ⟨j, hj, hh⟩⟩
  have htr : Delta0Function (fun w : Fin 2 → M ↦ rowTriple σ (w 0)) :=
    .tripleCode hI0
      (.rowAt hI0 (.const σ) (.unpairLeft hI0 (.var 0)))
      (.rowAt hI0 (.const σ) (.unpairLeft hI0 (.unpairRight hI0 (.var 0))))
      (.rowAt hI0 (.const σ) (.unpairRight hI0 (.unpairRight hI0 (.var 0))))
  have hP : Delta0Definable (fun w : Fin 2 → M ↦
      bitM (rowAt R (w 1)) (rowTriple σ (w 0)) = 1 ∧ w 1 < k) :=
    ((Delta0Function.bit hI0 (.rowAt hI0 (.const R) (.var 1)) htr).eq (.const 1)).and
      ((Delta0Function.var 1).lt (.const k))
  obtain ⟨d, _hd, hds⟩ := hP.exists_partial_bounded_witnesses hI0 (tripleIndexBound c) k
  let f : (Fin 3 → M) → M := fun w ↦ seqAt k d (tripleCode (w 0) (w 1) (w 2))
  have hf : Delta0Function f := .seq hI0 (.const k) (.const d)
    (.tripleCode hI0 (.var 0) (.var 1) (.var 2))
  let F : (Fin 3 → M) → M := fun w ↦ if f w < k then f w else 0
  have hF : Delta0Function F := hf.ite (hf.lt (.const k)) (.const 0)
  have hcolor (w : Fin 3 → M) : F w < k := by
    dsimp only [F]
    split_ifs with h
    · exact h
    · exact hk
  have hagree (w : Fin 3 → M) (hw : StrictMono w) (hwb : ∀ i, w i < c) :
      bitM (rowAt R (F w)) (rowTriple σ (tripleCode (w 0) (w 1) (w 2))) = 1 := by
    have hτ : TripleBelow c (tripleCode (w 0) (w 1) (w 2)) := by
      simpa only [TripleBelow, tripleFirst_code hI0, tripleSecond_code hI0,
        tripleThird_code hI0] using And.intro (hw (by decide : (0 : Fin 3) < 1))
          (And.intro (hw (by decide : (1 : Fin 3) < 2)) (hwb 2))
    obtain ⟨j, hj, hbit⟩ := hcover _ hτ
    have hs := hds _ (hτ.lt_bound hI0) ⟨j, hj.trans (lt_exp2 k), hbit, hj⟩
    have hfk : f w < k := hs.2
    simpa only [F, hfk, ↓reduceIte, f, Matrix.cons_val_zero, Matrix.cons_val_one] using hs.1
  let B := ramseyBound 3 (q + 1) k
  obtain ⟨i, hi, D, _hD, hbound, hinc, hhom⟩ :=
    coded_ramsey_general hI0 (by omega : 0 < 3) F hF (q + 1) k hk hcolor
  let g : M → M := fun j ↦ rowAt σ (seqAt B D j)
  have hg : Delta0Function (fun w : Fin 1 → M ↦ g (w 0)) :=
    .rowAt hI0 (.const σ) (.seq hI0 (.const B) (.const D) (.var 0))
  have hgB (j : M) (hj : j < q + 1) : g j < E :=
    (hσ _ ((hbound j hj).trans_le hsize)).1
  have hginc (j l : M) (hjl : j < l) (hl : l < q + 1) : g j < g l :=
    (hσ _ ((hbound l hl).trans_le hsize)).2 _ (hinc j l hjl hl)
  have hgreflect (j l : M) (hj : j < q + 1) (hl : l < q + 1)
      (hgl : g j < g l) : j < l := by
    by_contra hn
    rcases eq_or_lt_of_le (not_lt.mp hn) with heq | hlt
    · subst l
      exact lt_irrefl _ hgl
    · exact lt_asymm hgl (hginc l j hlt hj)
  obtain ⟨A, _hA, hcardA, hAbits⟩ := exists_full_mask hI0 (q + 1)
  obtain ⟨H, hH, hcard, hHs⟩ := exists_injective_image_mask hI0 (q + 1) A E g hg
    (fun j hj _ ↦ hgB j hj) (fun j hj _ l hl _ heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hjl | hlj
      · exact (ne_of_lt (hginc j l hjl hl)) heq
      · exact (ne_of_lt (hginc l j hlj hj)) heq.symm)
  have hclique : IsTripleClique E (rowAt R i) H := by
    intro x hx y hy z hz hxy hyz hxH hyH hzH
    obtain ⟨j, hj, _hjA, rfl⟩ := (hHs x hx).mp hxH
    obtain ⟨l, hl, _hlA, rfl⟩ := (hHs y hy).mp hyH
    obtain ⟨m, hm, _hmA, rfl⟩ := (hHs z hz).mp hzH
    have hjl := hgreflect j l hj hl hxy
    have hlm := hgreflect l m hl hm hyz
    let w : Fin 3 → M := ![j, l, m]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hjl
      · exact hlm
    have hwb : ∀ t, w t < q + 1 := by
      intro t
      fin_cases t
      · exact hj
      · exact hl
      · exact hm
    have hv : StrictMono (fun t ↦ seqAt B D (w t)) :=
      fun s t hst ↦ hinc (w s) (w t) (hw hst) (hwb t)
    have hvb : ∀ t, seqAt B D (w t) < c :=
      fun t ↦ (hbound (w t) (hwb t)).trans_le hsize
    have hh := hagree (fun t ↦ seqAt B D (w t)) hv hvb
    rw [hhom w hw hwb] at hh
    simpa [rowTriple, tripleFirst_code hI0, tripleSecond_code hI0,
      tripleThird_code hI0, g, w] using hh
  have hsmall := hR i hi H hH hclique
  rw [hcard, hcardA] at hsmall
  exact (not_le_of_gt (ExpArith.lt_add_one q)) hsmall

end Pigeonhole_Principle.GroundTriples
