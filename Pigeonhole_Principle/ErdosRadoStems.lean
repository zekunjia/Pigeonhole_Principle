module

public import Pigeonhole_Principle.ErdosRadoProfiles

@[expose] public section

namespace Pigeonhole_Principle.ErdosRado

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def remainingPower (r : ℕ) (q k s : M) : M :=
  powerM k (subM (binomialM q (r : M)) (binomialM s (r : M)))

theorem remainingPower_step (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (q k s : M)
    (hs : s + 1 ≤ q) :
    remainingPower (r + 1) q k s =
      powerM k (binomialM s (r : M)) * remainingPower (r + 1) q k (s + 1) := by
  have hC := binomialM_mono_left hI0 hs ((r + 1 : ℕ) : M)
  have hB := binomialM_mono_left hI0
    ((ExpArith.lt_add_one s).le.trans hs) ((r + 1 : ℕ) : M)
  have hsum : binomialM s ((r + 1 : ℕ) : M) + binomialM s (r : M) =
      binomialM (s + 1) ((r + 1 : ℕ) : M) := by
    simpa only [Nat.cast_add_one] using (binomialM_succ_succ hI0 s (r : M)).symm
  have he : subM (binomialM q ((r + 1 : ℕ) : M)) (binomialM s ((r + 1 : ℕ) : M)) =
      binomialM s (r : M) +
        subM (binomialM q ((r + 1 : ℕ) : M)) (binomialM (s + 1) ((r + 1 : ℕ) : M)) := by
    apply (subM_eq_iff hB).mpr
    rw [← add_assoc, hsum, add_comm]
    exact subM_add_cancel hC
  unfold remainingPower
  rw [he, powerM_add hI0]

theorem remainingPower_pos (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (q k s : M)
    (hk : 0 < k) : 0 < remainingPower r q k s := powerM_pos hI0 hk _

theorem delete_budget {t E c d : M} (hE : 1 ≤ E)
    (hsize : ((t + 1) + 1) * E ≤ c) (hdel : d + 1 = c) :
    (t + 1) * E ≤ d := by
  apply (add_le_add_iff_right (1 : M)).mp
  calc
    (t + 1) * E + 1 ≤ (t + 1) * E + E := add_le_add_right hE _
    _ = ((t + 1) + 1) * E := by ring
    _ ≤ c := hsize
    _ = d + 1 := hdel.symm

def ExactStemExists (r : ℕ) (F : (Fin (r + 1) → M) → M)
    (B q k s : M) : Prop :=
  ∀ t ≤ q, s + t = q →
    ∃ α < exp2 (B * (q + 1)), ∃ A < exp2 B,
      α < exp2 (B * s) ∧ (t + 1) * remainingPower r q k s ≤ cardMask B A ∧
      GoodStem r F B α s A

theorem delta0_exactStemExists (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F) (B q k : M) :
    Delta0Definable (fun w : Fin 1 → M ↦ ExactStemExists r F B q k (w 0)) := by
  have hcode : Delta0Definable (fun w : Fin 4 → M ↦ w 2 < exp2 (B * w 0)) :=
    (Delta0Function.var 2).lt (((Delta0Function.const B).mul (.var 0)).exp2)
  have hrem : Delta0Function (fun w : Fin 4 → M ↦ remainingPower r q k (w 0)) :=
    (Delta0Function.const k).powerM hI0
      ((Delta0Function.const (binomialM q (r : M))).subM
        (Delta0Function.binomialM hI0 (.var 0) (.const (r : M))))
  have hsize : Delta0Definable (fun w : Fin 4 → M ↦
      (w 1 + 1) * remainingPower r q k (w 0) ≤ cardMask B (w 3)) :=
    (((Delta0Function.var 1).add (.const 1)).mul hrem).le
      (.card hI0 (.const B) (.var 3))
  have hgood : Delta0Definable (fun w : Fin 4 → M ↦ GoodStem r F B (w 2) (w 0) (w 3)) :=
    (delta0_goodStem hI0 hF B).reindex ![2, 0, 3]
  have hex := ((hcode.and (hsize.and hgood)).bounded_ex (.const (exp2 B))).bounded_ex
    (.const (exp2 (B * (q + 1))))
  have hsum : Delta0Definable (fun w : Fin 2 → M ↦ w 0 + w 1 = q) :=
    ((Delta0Function.var 0).add (.var 1)).eq (.const q)
  refine ((hsum.imp hex).bounded_all (.const (q + 1))).congr (fun w ↦ ?_)
  change (∀ t < q + 1, w 0 + t = q →
    ∃ α < exp2 (B * (q + 1)), ∃ A < exp2 B,
      α < exp2 (B * w 0) ∧ (t + 1) * remainingPower r q k (w 0) ≤ cardMask B A ∧
      GoodStem r F B α (w 0) A) ↔ _
  simp only [ExactStemExists, lt_add_one_iff]

theorem exactStem_zero (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (F : (Fin ((r + 1) + 1) → M) → M) (q k : M) :
    ExactStemExists (r + 1) F
      ((q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M))) q k 0 := by
  intro t _ht hsum
  have ht : t = q := by simpa only [zero_add] using hsum
  obtain ⟨A, hA, hAc, _hAs⟩ := exists_full_mask hI0
    ((q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M)))
  refine ⟨0, exp2_pos _, A, hA, exp2_pos _, ?_, goodStem_zero (Nat.succ_pos r) F _ A⟩
  have hz : binomialM (0 : M) ((r + 1 : ℕ) : M) = 0 :=
    binomialM_eq_zero_of_lt hI0 (Nat.cast_pos.mpr (Nat.succ_pos r))
  simp only [ht, remainingPower, hz, subM_zero, hAc, le_refl]

theorem ExactStemExists.step (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin ((r + 1) + 1) → M) → M} (hF : Delta0Function F)
    (hzero : ∀ v, ¬ StrictMono (fun j : Fin (r + 1) ↦ v j.castSucc) → F v = 0)
    {B q k s : M} (hk : 0 < k) (hcolor : ∀ v, F v < k)
    (hs : ExactStemExists (r + 1) F B q k s) :
    ExactStemExists (r + 1) F B q k (s + 1) := by
  intro t _ht hsum
  have hsQ : s + 1 ≤ q := by rw [← hsum]; exact le_add_of_nonneg_right zero_le
  have hsum' : s + (t + 1) = q := by
    simpa only [add_assoc, add_comm, add_left_comm] using hsum
  have htQ : t + 1 ≤ q := by rw [← hsum']; exact le_add_of_nonneg_left zero_le
  obtain ⟨α, _hαQ, A, hA, hα, hsize, hgood⟩ := hs (t + 1) htQ hsum'
  have hpow := remainingPower_pos hI0 (r + 1) q k s hk
  have hpos : 0 < cardMask B A := lt_of_lt_of_le
    (mul_pos (lt_of_le_of_lt zero_le (ExpArith.lt_add_one (t + 1))) hpow) hsize
  obtain ⟨p, hp, hpA, D, hD, hdel, hDbits⟩ := exists_delete_least_bit hI0 B A hA hpos
  have hbudget : (t + 1) * remainingPower (r + 1) q k s ≤ cardMask B D :=
    delete_budget (by simpa only [zero_add] using add_one_le_iff.mpr hpow) hsize hdel
  have hsizeD : powerM k (binomialM s (r : M)) *
      ((t + 1) * remainingPower (r + 1) q k (s + 1)) ≤ cardMask B D := by
    rw [remainingPower_step hI0 r q k s hsQ] at hbudget
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hbudget
  obtain ⟨β, hβ, hnew, hold, _hβbound, hβinc⟩ := exists_append_increasing
    hI0 B s α p hα hp hgood.1
      (fun j l hjl hl ↦ hgood.2.1 j (hjl.trans hl) l hl hjl)
      (fun j hj ↦ hgood.2.2.1 j hj p hp hpA)
  obtain ⟨H, hH, hHc, hHD, hprofile⟩ := exists_subset_profile_refinement hI0 hF
    B s α p D ((t + 1) * remainingPower (r + 1) q k (s + 1)) k hk hcolor hD hsizeD
  have hHA : MaskSubset B H A :=
    fun x hx hb ↦ ((hDbits x hx).mp (hHD x hx hb)).1
  have hgreater : ∀ x < B, bitM H x = 1 → p < x :=
    fun x hx hb ↦ ((hDbits x hx).mp (hHD x hx hb)).2
  refine ⟨β, hβ.trans_le (exp2_mono (mul_le_mul_of_nonneg_left
    (hsQ.trans (ExpArith.lt_add_one q).le) zero_le)), H, hH, hβ, hHc.ge, ?_⟩
  exact append_after_subset_refinement hzero hgood hp hpA hnew hold hβinc hHA hgreater hprofile

theorem exists_exact_goodStem (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin ((r + 1) + 1) → M) → M} (hF : Delta0Function F)
    (hzero : ∀ v, ¬ StrictMono (fun j : Fin (r + 1) ↦ v j.castSucc) → F v = 0)
    (q k : M) (hk : 0 < k) (hcolor : ∀ v, F v < k) :
    let B := (q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M))
    ∃ α < exp2 (B * (q + 1)), GoodStem (r + 1) F B α (q + 1) 0 := by
  let B := (q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M))
  have hall : ∀ s, ExactStemExists (r + 1) F B q k s :=
    (delta0_exactStemExists hI0 hF B q k).induction hI0
      (exactStem_zero hI0 r F q k) (fun _ hs ↦ hs.step hI0 hF hzero hk hcolor)
  obtain ⟨α, _hαQ, A, _hA, hα, hsize, hgood⟩ := hall q 0 zero_le (add_zero q)
  have hpos : 0 < cardMask B A := by
    have hsize' : (1 : M) ≤ cardMask B A := by
      simpa only [zero_add, remainingPower, subM_self, powerM_zero hI0, mul_one] using hsize
    exact one_pos.trans_le hsize'
  obtain ⟨p, hp, hpA, _hprank⟩ := exists_bit_at_rank hI0 B A 0 hpos
  obtain ⟨β, hβ, hnew, hold, _hβbound, _hβinc⟩ := exists_append_increasing
    hI0 B q α p hα hp hgood.1
      (fun j l hjl hl ↦ hgood.2.1 j (hjl.trans hl) l hl hjl)
      (fun j hj ↦ hgood.2.2.1 j hj p hp hpA)
  have hempty (x : M) (hb : bitM (0 : M) x = 1) : False :=
    zero_ne_one ((bitM_zero x).symm.trans hb)
  refine ⟨β, hβ, hgood.append_after_refinement hp hpA hnew hold
    (fun x _hx hb ↦ (hempty x hb).elim) (fun x _hx hb ↦ (hempty x hb).elim) ?_⟩
  intro _v _hv x _hx _y _hy hb
  exact (hempty x hb).elim

end Pigeonhole_Principle.ErdosRado
