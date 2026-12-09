module

public import Pigeonhole_Principle.ThinningSpacedSets

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_sequence_image_mask (hI0 : ModelsISigma 0 M ∅) (B K c n : M)
    (hb : ∀ j < n, seqAt K c j < B)
    (hi : ∀ j l : M, j < l → l < n → seqAt K c j < seqAt K c l) :
    ∃ H < exp2 B, cardMask B H = n ∧
      ∀ x < B, bitM H x = 1 ↔ ∃ j < n, seqAt K c j = x := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦ seqAt K c (v 1) = v 0) :=
    (Delta0Function.seq hI0 (.const K) (.const c) (.var 1)).eq (.var 0)
  obtain ⟨H, hH, hHs⟩ := (hp.bounded_ex (.const n)).exists_bitmask hI0 B
  exact ⟨H, hH, cardMask_coded_image hI0 B H K c n hb hi hHs, hHs⟩

def FourIn.ofTuple {S : Set M} (v : Fin 4 → M) (hv : StrictMono v)
    (hmem : ∀ i, v i ∈ S) : FourIn S :=
  ⟨v 0, v 1, v 2, v 3, hv (by decide), hv (by decide), hv (by decide),
    hmem 0, hmem 1, hmem 2, hmem 3⟩

theorem selected_index_lt {t j : M} (hj : j < t) : 5 * j + 4 < 5 * t + 8 := by
  exact (add_lt_add_left (mul_lt_mul_of_pos_left hj (by norm_num : (0 : M) < 5)) 4).trans_le
    (add_le_add_right (by norm_num : (4 : M) ≤ 8) _)

theorem selected_block_lt {t j : M} (hj : j < t) : (5 * j + 5) + 3 < 5 * t + 8 := by
  rw [show (5 * j + 5) + 3 = 5 * j + 8 by ring]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hj (by norm_num : (0 : M) < 5)) 8

theorem selected_block_before_next {j l : M} (hj : j < l) : 5 * j + 8 < 5 * l + 4 := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hj) (show (0 : M) ≤ 5 from zero_le)
  calc
    5 * j + 8 < 5 * j + 9 := add_lt_add_right (by norm_num : (8 : M) < 9) _
    _ = 5 * (j + 1) + 4 := by ring
    _ ≤ 5 * l + 4 := add_le_add_left hh 4

theorem sequence_images_spaced (B K c t Y W : M)
    (hb : ∀ j < 5 * t + 8, seqAt K c j < B)
    (hi : ∀ j l : M, j < l → l < 5 * t + 8 → seqAt K c j < seqAt K c l)
    (hY : ∀ x < B, bitM Y x = 1 ↔ ∃ j < 5 * t + 8, seqAt K c j = x)
    (hW : ∀ x < B, bitM W x = 1 ↔ ∃ j < t, seqAt K c (5 * j + 4) = x) :
    Spaced (maskSet B Y) (maskSet B W) := by
  have hentry (j : M) (hj : j < 5 * t + 8) : seqAt K c j ∈ maskSet B Y :=
    ⟨hb j hj, (hY _ (hb j hj)).mpr ⟨j, hj, rfl⟩⟩
  have hquad (a : M) (ha : a + 3 < 5 * t + 8) {S : Set M}
      (hm : ∀ i : Fin 4, seqAt K c (a + (i.val : M)) ∈ S) : Nonempty (FourIn S) := by
    have hib (i : Fin 4) : a + (i.val : M) < 5 * t + 8 := by
      have hcast : (i.val : M) ≤ 3 := by
        simpa only [Nat.cast_ofNat] using
          ExpArith.natCast_strictMono.monotone (Nat.le_of_lt_succ i.isLt)
      exact (add_le_add_right hcast a).trans_lt ha
    exact ⟨FourIn.ofTuple (fun i : Fin 4 ↦ seqAt K c (a + (i.val : M)))
      (fun i j hij ↦ hi _ _ (add_lt_add_right (ExpArith.natCast_strictMono hij) a) (hib j)) hm⟩
  have hcast (i : Fin 4) : (i.val : M) ≤ 3 := by
    simpa only [Nat.cast_ofNat] using
      ExpArith.natCast_strictMono.monotone (Nat.le_of_lt_succ i.isLt)
  have hselmono : StrictMonoOn (fun j ↦ seqAt K c (5 * j + 4)) {j | j < t} := by
    intro j _hj l hl hjl
    exact hi _ _ (add_lt_add_left (mul_lt_mul_of_pos_left hjl (by norm_num : (0 : M) < 5)) 4)
      (selected_index_lt hl)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := (hW x hx.1).mp hx.2
    exact hentry _ (selected_index_lt hj)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := (hW x hx.1).mp hx.2
    have hsel := selected_index_lt hj
    constructor
    · apply hquad (5 * j)
        ((add_lt_add_right (by norm_num : (3 : M) < 4) _).trans hsel)
      intro i
      have hidx : 5 * j + (i.val : M) < 5 * j + 4 :=
        add_lt_add_right ((hcast i).trans_lt (by norm_num : (3 : M) < 4)) _
      exact ⟨hentry _ (hidx.trans hsel), hi _ _ hidx hsel⟩
    · apply hquad (5 * j + 5) (selected_block_lt hj)
      intro i
      have hib : (5 * j + 5) + (i.val : M) < 5 * t + 8 :=
        (add_le_add_right (hcast i) _).trans_lt (selected_block_lt hj)
      have hidx : 5 * j + 4 < (5 * j + 5) + (i.val : M) :=
        (add_lt_add_right (by norm_num : (4 : M) < 5) _).trans_le le_self_add
      exact ⟨hentry _ hib, hi _ _ hidx hib⟩
  · intro x hx y hy hxy
    obtain ⟨j, hj, rfl⟩ := (hW x hx.1).mp hx.2
    obtain ⟨l, hl, rfl⟩ := (hW y hy.1).mp hy.2
    have hjl : j < l := (hselmono.lt_iff_lt hj hl).mp hxy
    apply hquad (5 * j + 5) (selected_block_lt hj)
    intro i
    have hib : (5 * j + 5) + (i.val : M) < 5 * t + 8 :=
      (add_le_add_right (hcast i) _).trans_lt (selected_block_lt hj)
    have hlo : 5 * j + 4 < (5 * j + 5) + (i.val : M) :=
      (add_lt_add_right (by norm_num : (4 : M) < 5) _).trans_le le_self_add
    have hhi : (5 * j + 5) + (i.val : M) < 5 * l + 4 := by
      calc
        (5 * j + 5) + (i.val : M) ≤ (5 * j + 5) + 3 := add_le_add_right (hcast i) _
        _ = 5 * j + 8 := by ring
        _ < 5 * l + 4 := selected_block_before_next hjl
    exact ⟨hentry _ hib, hi _ _ hlo hib, hi _ _ hhi (selected_index_lt hl)⟩

theorem exists_spaced_sequence_images (hI0 : ModelsISigma 0 M ∅) (B K c t : M)
    (hb : ∀ j < 5 * t + 8, seqAt K c j < B)
    (hi : ∀ j l : M, j < l → l < 5 * t + 8 → seqAt K c j < seqAt K c l) :
    ∃ Y < exp2 B, ∃ W < exp2 B,
      cardMask B Y = 5 * t + 8 ∧ cardMask B W = t ∧
      Spaced (maskSet B Y) (maskSet B W) ∧
      (∀ x < B, bitM Y x = 1 ↔ ∃ j < 5 * t + 8, seqAt K c j = x) ∧
      (∀ x < B, bitM W x = 1 ↔ ∃ j < t, seqAt K c (5 * j + 4) = x) := by
  obtain ⟨Y, hY, hYcard, hYs⟩ := exists_sequence_image_mask hI0 B K c (5 * t + 8) hb hi
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (5 * v 0 + 4)) :=
    .seq hI0 (.const K) (.const c) (((Delta0Function.const 5).mul (.var 0)).add (.const 4))
  obtain ⟨e, _he, hes⟩ := hf.exists_seq_code hI0 B t
    (fun j hj ↦ (hb _ (selected_index_lt hj)).trans (lt_exp2 B))
  have heq (j : M) (hj : j < t) : seqAt B e j = seqAt K c (5 * j + 4) := hes j hj
  have heb (j : M) (hj : j < t) : seqAt B e j < B := by
    rw [heq j hj]
    exact hb _ (selected_index_lt hj)
  have hei (j l : M) (hjl : j < l) (hl : l < t) : seqAt B e j < seqAt B e l := by
    rw [heq j (hjl.trans hl), heq l hl]
    exact hi _ _ (add_lt_add_left (mul_lt_mul_of_pos_left hjl (by norm_num : (0 : M) < 5)) 4)
      (selected_index_lt hl)
  obtain ⟨W, hW, hWcard, hWs⟩ := exists_sequence_image_mask hI0 B B e t heb hei
  have hWs' : ∀ x < B, bitM W x = 1 ↔ ∃ j < t, seqAt K c (5 * j + 4) = x := by
    intro x hx
    rw [hWs x hx]
    exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [heq j hj]
  exact ⟨Y, hY, W, hW, hYcard, hWcard, sequence_images_spaced B K c t Y W hb hi hYs hWs', hYs, hWs'⟩

end Pigeonhole_Principle.Thinning
