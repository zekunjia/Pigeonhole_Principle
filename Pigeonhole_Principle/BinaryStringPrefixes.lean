module

public import Pigeonhole_Principle.BinaryStringCoding

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem divM_divM (hI0 : ModelsISigma 0 M ∅) (a b c : M)
    (hb : 0 < b) (hc : 0 < c) : divM (divM a b) c = divM a (b * c) := by
  let q := divM (divM a b) c
  let r := modM (divM a b) c
  let d := modM a b
  have h1 : b * divM a b + d = a := mul_divM_add_modM hI0 hb
  have h2 : c * q + r = divM a b := mul_divM_add_modM hI0 hc
  have hrem : b * r + d < b * c := by
    calc b * r + d < b * r + b := add_lt_add_right (modM_lt hI0 hb) _
      _ = b * (r + 1) := by ring
      _ ≤ b * c := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr (modM_lt hI0 hc)) zero_le
  apply Eq.symm
  exact (divM_eq_and_modM_eq (q := q) (r := b * r + d) (by
    calc a = b * (c * q + r) + d := by rw [h2, h1]
      _ = (b * c) * q + (b * r + d) := by ring) hrem).1

theorem bitM_div_exp2 (hI0 : ModelsISigma 0 M ∅) (u d j : M) :
    bitM (divM u (exp2 d)) j = bitM u (d + j) := by
  rw [bitM_def, divM_divM hI0 u (exp2 d) (exp2 j) (exp2_pos d) (exp2_pos j),
    ← exp2_add]
  rfl

theorem divM_lt_of_lt_mul (hI0 : ModelsISigma 0 M ∅)
    {u b c : M} (hb : 0 < b) (hu : u < b * c) : divM u b < c := by
  by_contra h
  have hc : c ≤ divM u b := le_of_not_gt h
  have heq := mul_divM_add_modM hI0 (a := u) hb
  have hle : b * c ≤ u := calc
    b * c ≤ b * divM u b := mul_le_mul_of_nonneg_left hc zero_le
    _ ≤ b * divM u b + modM u b := le_self_add
    _ = u := heq
  exact not_lt_of_ge hle hu

noncomputable def restrict (σ l : M) : M :=
  mk l (divM (value σ) (exp2 (subM (length σ) l)))

theorem length_restrict (hI0 : ModelsISigma 0 M ∅) (σ l : M) :
    length (restrict σ l) = l := length_mk hI0 _ _

theorem valid_restrict (hI0 : ModelsISigma 0 M ∅) {σ l : M}
    (hσ : Valid σ) (hl : l ≤ length σ) : Valid (restrict σ l) := by
  apply valid_mk hI0
  apply divM_lt_of_lt_mul hI0 (exp2_pos _)
  simpa only [Valid, ← exp2_add, subM_add_cancel hl] using hσ

theorem bit_restrict (hI0 : ModelsISigma 0 M ∅) {σ l x : M}
    (hl : l ≤ length σ) (hx : x < l) : bit (restrict σ l) x = bit σ x := by
  simp only [restrict, bit, length_mk hI0, value_mk hI0]
  rw [bitM_div_exp2 hI0]
  congr 1
  symm
  apply (subM_eq_iff (add_one_le_iff.mpr (lt_of_lt_of_le hx hl))).mpr
  calc (x + 1) + (subM (length σ) l + reverseIndex l x) =
      subM (length σ) l + (reverseIndex l x + (x + 1)) := by ring
    _ = length σ := by rw [reverseIndex_add hx, subM_add_cancel hl]

theorem restrict_prefix (hI0 : ModelsISigma 0 M ∅) {σ l : M}
    (hσ : Valid σ) (hl : l ≤ length σ) : Prefix (restrict σ l) σ := by
  refine ⟨valid_restrict hI0 hσ hl, hσ, ?_, ?_⟩
  · simpa only [length_restrict hI0] using hl
  · intro x hx
    exact bit_restrict hI0 hl (by simpa only [length_restrict hI0] using hx)

theorem restrict_self (hI0 : ModelsISigma 0 M ∅) {σ : M} (hσ : Valid σ) :
    restrict σ (length σ) = σ :=
  ext hI0 (valid_restrict hI0 hσ le_rfl) hσ (length_restrict hI0 _ _)
    (fun x hx ↦ bit_restrict hI0 le_rfl (by simpa only [length_restrict hI0] using hx))

theorem prefix_iff_restrict (hI0 : ModelsISigma 0 M ∅) {σ τ : M} :
    Prefix σ τ ↔ Valid τ ∧ length σ ≤ length τ ∧ restrict τ (length σ) = σ := by
  constructor
  · intro h
    refine ⟨h.2.1, h.2.2.1, ?_⟩
    apply ext hI0 (valid_restrict hI0 h.2.1 h.2.2.1) h.1 (length_restrict hI0 _ _)
    intro x hx
    have hx' : x < length σ := by simpa only [length_restrict hI0] using hx
    exact (bit_restrict hI0 h.2.2.1 hx').trans (h.2.2.2 x hx').symm
  · rintro ⟨hτ, hlen, heq⟩
    exact heq ▸ restrict_prefix hI0 hτ hlen

theorem Prefix.same_length (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (h : Prefix σ τ) (hlen : length σ = length τ) : σ = τ :=
  ext hI0 h.1 h.2.1 hlen h.2.2.2

theorem Prefix.comparable {σ τ υ : M}
    (hσ : Prefix σ υ) (hτ : Prefix τ υ) : Prefix σ τ ∨ Prefix τ σ := by
  rcases le_total (length σ) (length τ) with hlen | hlen
  · left
    exact ⟨hσ.1, hτ.1, hlen, fun x hx ↦
      (hσ.2.2.2 x hx).trans (hτ.2.2.2 x (lt_of_lt_of_le hx hlen)).symm⟩
  · right
    exact ⟨hτ.1, hσ.1, hlen, fun x hx ↦
      (hτ.2.2.2 x hx).trans (hσ.2.2.2 x (lt_of_lt_of_le hx hlen)).symm⟩

theorem PrefixSet.comparable {σ τ : M} {Y : Set M}
    (hI0 : ModelsISigma 0 M ∅) (hσ : PrefixSet σ Y) (hτ : PrefixSet τ Y) :
    Prefix σ τ ∨ Prefix τ σ := by
  have heq (x : M) (hx : x < length σ) (hy : x < length τ) : bit σ x = bit τ x := by
    rcases bitM_eq_zero_or_one hI0 (value σ) (reverseIndex (length σ) x) with hs | hs <;>
      rcases bitM_eq_zero_or_one hI0 (value τ) (reverseIndex (length τ) x) with ht | ht
    · exact hs.trans ht.symm
    · exact (zero_ne_one (hs.symm.trans ((hσ.2 x hx).mpr ((hτ.2 x hy).mp ht)))).elim
    · exact (zero_ne_one (ht.symm.trans ((hτ.2 x hy).mpr ((hσ.2 x hx).mp hs)))).elim
    · exact hs.trans ht.symm
  rcases le_total (length σ) (length τ) with hlen | hlen
  · exact Or.inl ⟨hσ.1, hτ.1, hlen, fun x hx ↦ heq x hx (lt_of_lt_of_le hx hlen)⟩
  · exact Or.inr ⟨hτ.1, hσ.1, hlen, fun x hx ↦ (heq x (lt_of_lt_of_le hx hlen) hx).symm⟩

end Pigeonhole_Principle.BinaryString
