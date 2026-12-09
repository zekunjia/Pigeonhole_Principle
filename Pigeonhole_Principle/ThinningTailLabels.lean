module

public import Pigeonhole_Principle.ThinningProductFamilies

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

structure BoxEnumeration (B V : Fin h → M) where
  code : Fin h → M
  entry : ∀ j i, i < cardMask (B j) (V j) →
    seqAt (B j) (code j) i < B j ∧ bitM (V j) (seqAt (B j) (code j) i) = 1
  increasing : ∀ j i l, i < l → l < cardMask (B j) (V j) →
    seqAt (B j) (code j) i < seqAt (B j) (code j) l
  covers : ∀ j x, x < B j → bitM (V j) x = 1 →
    ∃ i < cardMask (B j) (V j), seqAt (B j) (code j) i = x

theorem exists_boxEnumeration (hI0 : ModelsISigma 0 M ∅) (B V : Fin h → M) :
    Nonempty (BoxEnumeration B V) := by
  classical
  choose e _he hes hei using fun j ↦
    exists_coded_enumeration hI0 (B j) (V j) (cardMask (B j) (V j)) le_rfl
  exact ⟨⟨e, fun j i hi ↦ ⟨(hes j i hi).1, (hes j i hi).2.1⟩, hei,
    fun j ↦ coded_enumeration_covers hI0 (B j) (V j) (e j) (hes j)⟩⟩

def tailLabelRadix (h : ℕ) (t : M) : M := t ^ (h + h)
def tailLabelBound (h : ℕ) (k t : M) : M := k * tailLabelRadix h t

noncomputable def tailLabelMap (h : ℕ) (t z : M) : M := divM z (tailLabelRadix h t)
noncomputable def tailLabelTuple (h : ℕ) (t z : M) : Fin (h + h) → M :=
  radixDecode t (modM z (tailLabelRadix h t))
noncomputable def tailLabelLeft (h : ℕ) (t z : M) (j : Fin h) : M :=
  tailLabelTuple h t z (Fin.castAdd h j)
noncomputable def tailLabelRight (h : ℕ) (t z : M) (j : Fin h) : M :=
  tailLabelTuple h t z (Fin.natAdd h j)

def TailLabelValid (B V : Fin h → M) (k t z : M) : Prop :=
  tailLabelMap h t z < k ∧ ∀ j,
    tailLabelLeft h t z j < tailLabelRight h t z j ∧
      tailLabelRight h t z j < cardMask (B j) (V j)

theorem tailLabelBound_eq (h : ℕ) (k t : M) : tailLabelBound h k t = k * t ^ (2 * h) := by
  unfold tailLabelBound tailLabelRadix
  rw [show h + h = 2 * h by omega]

theorem labelCode_lt {k Q ℓ z : M} (hℓ : ℓ < k) (hz : z < Q) : Q * ℓ + z < k * Q := by
  calc
    Q * ℓ + z < Q * ℓ + Q := add_lt_add_right hz _
    _ = Q * (ℓ + 1) := by ring
    _ ≤ Q * k := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hℓ) zero_le
    _ = k * Q := mul_comm _ _

theorem exists_tail_label (hI0 : ModelsISigma 0 M ∅) {B V : Fin h → M}
    (E : BoxEnumeration B V) (k t : M) (ht : 0 < t)
    (hcard : ∀ j, cardMask (B j) (V j) ≤ t)
    (ℓ : M) (hℓ : ℓ < k) (s : Fin h → Pair M) (hs : BoxMem B V s) :
    ∃ z < tailLabelBound h k t, TailLabelValid B V k t z ∧ tailLabelMap h t z = ℓ ∧
      (∀ j, seqAt (B j) (E.code j) (tailLabelLeft h t z j) = (s j).left) ∧
      (∀ j, seqAt (B j) (E.code j) (tailLabelRight h t z j) = (s j).right) := by
  classical
  choose l hl hel using fun j ↦ E.covers j (s j).left (hs j).1.1 (hs j).1.2
  choose r hr her using fun j ↦ E.covers j (s j).right (hs j).2.1 (hs j).2.2
  have hlr (j : Fin h) : l j < r j := by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with hh | hh
    · have he := E.increasing j _ _ hh (hl j)
      rw [hel j, her j] at he
      exact (s j).increasing.not_gt he
    · have he : (s j).left = (s j).right :=
        (hel j).symm.trans ((congrArg (seqAt (B j) (E.code j)) hh.symm).trans (her j))
      exact (s j).increasing.ne he
  let v : Fin (h + h) → M := Fin.append l r
  have hv : ∀ j, v j < t := Fin.addCases
    (fun j ↦ by simpa only [v, Fin.append_left] using (hl j).trans_le (hcard j))
    (fun j ↦ by simpa only [v, Fin.append_right] using (hr j).trans_le (hcard j))
  let q := radixCode t v
  let Q := tailLabelRadix h t
  have hq : q < Q := radixCode_lt t ht v hv
  let z := Q * ℓ + q
  have hdm := divM_eq_and_modM_eq (a := z) (q := ℓ) (r := q) rfl hq
  have hmap : tailLabelMap h t z = ℓ := hdm.1
  have htuple : tailLabelTuple h t z = v := by
    unfold tailLabelTuple
    rw [hdm.2]
    exact radixDecode_code hI0 t ht v hv
  have hleft (j : Fin h) : tailLabelLeft h t z j = l j := by
    simp only [tailLabelLeft, htuple, v, Fin.append_left]
  have hright (j : Fin h) : tailLabelRight h t z j = r j := by
    simp only [tailLabelRight, htuple, v, Fin.append_right]
  refine ⟨z, labelCode_lt hℓ hq, ⟨by rw [hmap]; exact hℓ, ?_⟩, hmap, ?_, ?_⟩
  · intro j
    rw [hleft j, hright j]
    exact ⟨hlr j, hr j⟩
  · intro j
    rw [hleft j]
    exact hel j
  · intro j
    rw [hright j]
    exact her j

noncomputable def labelPairs {B V : Fin h → M} (E : BoxEnumeration B V)
    (k t z : M) (hz : TailLabelValid B V k t z) : Fin h → Pair M := fun j ↦
  ⟨seqAt (B j) (E.code j) (tailLabelLeft h t z j),
    seqAt (B j) (E.code j) (tailLabelRight h t z j),
    E.increasing j _ _ (hz.2 j).1 (hz.2 j).2⟩

theorem labelPairs_mem {B V : Fin h → M} (E : BoxEnumeration B V)
    (k t z : M) (hz : TailLabelValid B V k t z) : BoxMem B V (labelPairs E k t z hz) :=
  fun j ↦ ⟨E.entry j _ ((hz.2 j).1.trans (hz.2 j).2), E.entry j _ (hz.2 j).2⟩

theorem delta0_tailLabelMap (hI0 : ModelsISigma 0 M ∅) {n : ℕ} (h : ℕ) (t : M)
    {z : (Fin n → M) → M} (hz : Delta0Function z) :
    Delta0Function (fun v ↦ tailLabelMap h t (z v)) :=
  Delta0Function.quotient hI0 hz (.const _)

theorem delta0_tailLabelTuple (hI0 : ModelsISigma 0 M ∅) {n : ℕ} (h : ℕ) (t : M)
    {z : (Fin n → M) → M} (hz : Delta0Function z) (j : Fin (h + h)) :
    Delta0Function (fun v ↦ tailLabelTuple h t (z v) j) :=
  delta0_radixDecode hI0 (.const t) (delta0_remainder hI0 hz (.const _)) j

theorem delta0_tailLabelValid (hI0 : ModelsISigma 0 M ∅) {n : ℕ}
    (B V : Fin h → M) (k t : M) {z : (Fin n → M) → M} (hz : Delta0Function z) :
    Delta0Definable (fun v ↦ TailLabelValid B V k t (z v)) := by
  exact ((delta0_tailLabelMap hI0 h t hz).lt (.const k)).and
    (Delta0Definable.fin_all (fun j ↦
      ((delta0_tailLabelTuple hI0 h t hz (Fin.castAdd h j)).lt
        (delta0_tailLabelTuple hI0 h t hz (Fin.natAdd h j))).and
        ((delta0_tailLabelTuple hI0 h t hz (Fin.natAdd h j)).lt (.const _))))

end Pigeonhole_Principle.Thinning
