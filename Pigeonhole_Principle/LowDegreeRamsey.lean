module

public import Pigeonhole_Principle.LowDegreeRamseyCoding
public import Pigeonhole_Principle.LowDegreeRamseyTransfer

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

def lowDegreeRamseyBound (a t : M) : M := ramseyBound 2 (a + t + 1) 4

namespace PresentedColoring

theorem hasUnresolvedNeighbours_of_increasing_row (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (R O B x t K c : M)
    (hbound : ∀ j < t, seqAt K c j < P.bound)
    (hinc : ∀ j l : M, j < l → l < t → seqAt K c j < seqAt K c l)
    (hgood : ∀ j < t,
      OutEdge P.bound R O x (seqAt K c j) ∧ P.Unresolved B x (seqAt K c j)) :
    P.HasUnresolvedNeighbours R O B x t := by
  have hImage : Delta0Definable (fun w : Fin 1 → M ↦
      ∃ j < t, seqAt K c j = w 0) :=
    ((Delta0Function.seq hI0 (.const K) (.const c) (.var 1)).eq
      (.var 0)).bounded_ex (.const t)
  obtain ⟨Y, hY, hYs⟩ := hImage.exists_bitmask hI0 P.bound
  simp only [Matrix.cons_val_zero] at hYs
  refine ⟨Y, hY, cardMask_coded_image hI0 P.bound Y K c t hbound hinc hYs, ?_⟩
  intro y hy hYy
  obtain ⟨j, hj, rfl⟩ := (hYs y hy).mp hYy
  exact hgood j hj

theorem lowDegree_card_lt (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) {a t R O B W : M}
    (hno : P.NoHomogeneous a) (ha : 2 ≤ a) (ht : 0 < t)
    (hRsub : MaskSubset P.bound R P.code) (hOrient : IsOrientation P.bound R O)
    (hWsub : MaskSubset P.bound W R)
    (hlow : ∀ x < P.bound, bitM W x = 1 → ¬ P.HasUnresolvedNeighbours R O B x t) :
    cardMask P.bound W < lowDegreeRamseyBound a t := by
  classical
  by_contra hnot
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨C⟩ := LowDegreeRamsey.exists_resolutionCodes P hI B
  let q : M := a + t + 1
  let F : (Fin 2 → M) → M := fun v ↦ C.color O (v 0) (v 1)
  have hF : Delta0Function F := C.color_delta0 hI0 O
  have hsize : ramseyBound 2 q 4 ≤ cardMask P.bound W := le_of_not_gt hnot
  obtain ⟨i, _hi, d, _hd, hentry, hinc, hhom⟩ :=
    coded_ramsey_pairs_in_mask hI0 F hF P.bound W q 4 (by norm_num)
      (fun v ↦ C.color_lt_four O (v 0) (v 1)) hsize
  have haq : a ≤ q := le_trans le_self_add (ExpArith.lt_add_one (a + t)).le
  have htq : t < q := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one (a + t))
  have hzero : 0 < q := lt_trans ht htq
  have hone : (1 : M) < q := lt_of_lt_of_le one_lt_two (ha.trans haq)
  have hRmem (j : M) (hj : j < q) : bitM R (seqAt P.bound d j) = 1 :=
    hWsub _ (hentry j hj).1 (hentry j hj).2
  have hPmem (j : M) (hj : j < q) : bitM P.code (seqAt P.bound d j) = 1 :=
    hRsub _ (hentry j hj).1 (hRmem j hj)
  have hnoColor (i : M) (hi : i < 2)
      (hrel : ∀ j l : M, j < l → l < q →
        P.Rel (seqAt P.bound d j) (seqAt P.bound d l) i) : False := by
    apply hno
    refine ⟨seqPrefix P.bound d a, i, hi, seqPrefix_lt hI0 P.bound d a,
      fun j hj ↦ ?_, fun j l hjl hl ↦ ?_, fun j l hjl hl ↦ ?_⟩
    · rw [seqAt_seqPrefix hI0 hj]
      exact ⟨(hentry j (lt_of_lt_of_le hj haq)).1, hPmem j (lt_of_lt_of_le hj haq)⟩
    · rw [seqAt_seqPrefix hI0 (lt_trans hjl hl), seqAt_seqPrefix hI0 hl]
      exact hinc j l hjl (lt_of_lt_of_le hl haq)
    · rw [seqAt_seqPrefix hI0 (lt_trans hjl hl), seqAt_seqPrefix hI0 hl]
      exact hrel j l hjl (lt_of_lt_of_le hl haq)
  have hc01 : C.color O (seqAt P.bound d 0) (seqAt P.bound d 1) = i :=
    hhom 0 1 zero_lt_one hone
  have hicases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    simpa only [hc01] using C.color_cases O (seqAt P.bound d 0) (seqAt P.bound d 1)
  rcases hicases with rfl | rfl | rfl | rfl
  · apply hnoColor 0 ExpArith.two_pos
    intro j l hjl hl
    exact C.color_zero_rel O (hentry j (lt_trans hjl hl)).1 (hentry l hl).1
      (hinc j l hjl hl) (hhom j l hjl hl)
  · apply hnoColor 1 one_lt_two
    intro j l hjl hl
    exact C.color_one_rel O (hentry j (lt_trans hjl hl)).1 (hentry l hl).1
      (hinc j l hjl hl) (hhom j l hjl hl)
  · have hnext (j : M) (hj : j < t) : j + 1 < q :=
      lt_of_le_of_lt (add_one_le_iff.mpr hj) htq
    have hf : Delta0Function (fun w : Fin 1 → M ↦ seqAt P.bound d (w 0 + 1)) :=
      Delta0Function.seq hI0 (.const P.bound) (.const d)
        ((Delta0Function.var 0).add (.const 1))
    obtain ⟨e, _he, heq⟩ := hf.exists_seq_code hI0 P.bound t
      (fun j hj ↦ lt_trans (hentry (j + 1) (hnext j hj)).1 (lt_exp2 P.bound))
    apply hlow _ (hentry 0 hzero).1 (hentry 0 hzero).2
    apply P.hasUnresolvedNeighbours_of_increasing_row hI0 R O B
      (seqAt P.bound d 0) t P.bound e
    · intro j hj
      rw [heq j hj]
      exact (hentry (j + 1) (hnext j hj)).1
    · intro j l hjl hl
      rw [heq j (lt_trans hjl hl), heq l hl]
      exact hinc (j + 1) (l + 1) ((add_lt_add_iff_right 1).mpr hjl) (hnext l hl)
    · intro j hj
      rw [heq j hj]
      have hpos : (0 : M) < j + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one j)
      exact C.color_two_outgoing (hentry 0 hzero).1 (hentry (j + 1) (hnext j hj)).1
        (hRmem 0 hzero) (hRmem (j + 1) (hnext j hj))
        (hinc 0 (j + 1) hpos (hnext j hj)) (hhom 0 (j + 1) hpos (hnext j hj))
  · apply hlow _ (hentry t htq).1 (hentry t htq).2
    apply P.hasUnresolvedNeighbours_of_increasing_row hI0 R O B
      (seqAt P.bound d t) t P.bound d
    · exact fun j hj ↦ (hentry j (lt_trans hj htq)).1
    · exact fun j l hjl hl ↦ hinc j l hjl (lt_trans hl htq)
    · intro j hj
      exact C.color_three_outgoing hOrient (hentry j (lt_trans hj htq)).1
        (hentry t htq).1 (hRmem j (lt_trans hj htq)) (hRmem t htq)
        (hinc j t hj htq) (hhom j t hj htq)

theorem lowDegree_card_le (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) {a t R O B W : M}
    (hno : P.NoHomogeneous a) (ha : 2 ≤ a) (ht : 0 < t)
    (hRsub : MaskSubset P.bound R P.code) (hOrient : IsOrientation P.bound R O)
    (hWsub : MaskSubset P.bound W R)
    (hlow : ∀ x < P.bound, bitM W x = 1 → ¬ P.HasUnresolvedNeighbours R O B x t) :
    cardMask P.bound W ≤ lowDegreeRamseyBound a t :=
  (P.lowDegree_card_lt hI hno ha ht hRsub hOrient hWsub hlow).le

end PresentedColoring

end Pigeonhole_Principle
