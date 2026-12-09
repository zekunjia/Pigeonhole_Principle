module

public import Pigeonhole_Principle.CodedStringLists
public import Pigeonhole_Principle.RankSupport

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem Prefix.value_le (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (h : Prefix σ τ) : value σ ≤ value τ := by
  have hp : Prefix σ (mk (length τ) (value τ)) := by
    simpa only [mk_length_value hI0] using h
  obtain ⟨r, _, hr⟩ := (prefix_at_level_iff hI0 h.2.1 h.2.2.1).mp hp
  have hone : 1 ≤ exp2 (subM (length τ) (length σ)) :=
    by simpa only [exp2_zero] using (exp2_mono (zero_le : (0 : M) ≤ subM (length τ) (length σ)))
  calc value σ = 1 * value σ := (one_mul _).symm
    _ ≤ exp2 (subM (length τ) (length σ)) * value σ :=
      mul_le_mul_of_nonneg_right hone zero_le
    _ ≤ exp2 (subM (length τ) (length σ)) * value σ + r := le_self_add
    _ = value τ := hr.symm

theorem Prefix.code_le (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (h : Prefix σ τ) : σ ≤ τ := by
  calc σ = mk (length σ) (value σ) := (mk_length_value hI0 σ).symm
    _ ≤ mk (length τ) (value σ) := mPair_mono_left hI0 h.2.2.1
    _ ≤ mk (length τ) (value τ) := mPair_mono_right hI0 (h.value_le hI0)
    _ = τ := mk_length_value hI0 τ

def IsMinimalString (B C σ : M) : Prop :=
  σ < B ∧ bitM C σ = 1 ∧ ∀ τ < B, bitM C τ = 1 → Prefix τ σ → τ = σ

theorem minimalString_definable (hI0 : ModelsISigma 0 M ∅) (B C : M) :
    Delta0Definable (fun v : Fin 1 → M ↦ IsMinimalString B C (v 0)) := by
  have hbit : Delta0Definable (fun v : Fin 2 → M ↦ bitM C (v 1) = 1) :=
    (Delta0Function.bit hI0 (.const C) (.var 1)).eq (.const 1)
  have hpre := (prefix_definable hI0).reindex (![1, 0] : Fin 2 → Fin 2)
  have heq : Delta0Definable (fun v : Fin 2 → M ↦ v 1 = v 0) :=
    (Delta0Function.var 1).eq (.var 0)
  exact (((Delta0Function.var 0).lt (.const B)).and
    (((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).and
      ((hbit.imp (hpre.imp heq)).bounded_all (.const B)))).congr (fun _ ↦ Iff.rfl)

theorem exists_minimal_prefix (hI0 : ModelsISigma 0 M ∅) {B C σ : M}
    (hvalid : ∀ τ < B, bitM C τ = 1 → Valid τ)
    (hσ : σ < B) (hCσ : bitM C σ = 1) :
    ∃ τ : M, IsMinimalString B C τ ∧ Prefix τ σ := by
  have hP : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 < B ∧ bitM C (v 0) = 1 ∧ Prefix (v 0) σ) :=
    ((Delta0Function.var 0).lt (.const B)).and
      (((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).and
        ((prefix_definable hI0).comp ![fun v : Fin 1 → M ↦ v 0, fun _ ↦ σ]
          (by intro j; fin_cases j; exact .var 0; exact .const σ)))
  obtain ⟨τ, ⟨hτ, hCτ, hτσ⟩, hmin⟩ := hP.exists_least hI0
    ⟨σ, hσ, hCσ, prefix_refl (hvalid σ hσ hCσ)⟩
  refine ⟨τ, ⟨hτ, hCτ, ?_⟩, hτσ⟩
  intro ρ hρ hCρ hρτ
  by_contra hne
  exact hmin ρ (lt_of_le_of_ne (hρτ.code_le hI0) hne) ⟨hρ, hCρ, hρτ.trans hτσ⟩

theorem exists_prefixFree_subcover (hI0 : ModelsISigma 0 M ∅) (B C : M)
    (hvalid : ∀ σ < B, bitM C σ = 1 → Valid σ) :
    ∃ H < exp2 B,
      (∀ σ < B, bitM H σ = 1 ↔ IsMinimalString B C σ) ∧
      (∀ σ < B, bitM C σ = 1 → ∃ τ < B, bitM H τ = 1 ∧ Prefix τ σ) ∧
      (∀ σ < B, ∀ τ < B, bitM H σ = 1 → bitM H τ = 1 → Prefix σ τ → σ = τ) := by
  obtain ⟨H, hH, hbits⟩ := (minimalString_definable hI0 B C).exists_bitmask hI0 B
  refine ⟨H, hH, hbits, ?_, ?_⟩
  · intro σ hσ hCσ
    obtain ⟨τ, hτ, hpre⟩ := exists_minimal_prefix hI0 hvalid hσ hCσ
    exact ⟨τ, hτ.1, (hbits τ hτ.1).mpr hτ, hpre⟩
  · intro σ hσ τ hτ hHσ hHτ hpre
    exact ((hbits τ hτ).mp hHτ).2.2 σ hσ ((hbits σ hσ).mp hHσ).2.1 hpre

theorem prefixFree_subcover_sequence (hI0 : ModelsISigma 0 M ∅) (B C : M)
    (hvalid : ∀ σ < B, bitM C σ = 1 → Valid σ) :
    ∃ c k : M, IsPrefixFreeList B c k ∧
      (∀ h < k, seqAt B c h < B ∧ bitM C (seqAt B c h) = 1) ∧
      (∀ σ < B, bitM C σ = 1 → ∃ h < k, Prefix (seqAt B c h) σ) := by
  obtain ⟨H, _hH, hbits, hcover, hfree⟩ := exists_prefixFree_subcover hI0 B C hvalid
  obtain ⟨c, hc, hentry, hinc⟩ := exists_coded_enumeration hI0 B H (cardMask B H) le_rfl
  have hmem (h : M) (hh : h < cardMask B H) := (hbits _ (hentry h hh).1).mp (hentry h hh).2.1
  refine ⟨c, cardMask B H, ⟨⟨hc, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro h hh
    exact hvalid _ (hmem h hh).1 (hmem h hh).2.1
  · intro h hh j hj hne hpre
    have heq := hfree _ (hentry h hh).1 _ (hentry j hj).1
      (hentry h hh).2.1 (hentry j hj).2.1 hpre
    rcases lt_trichotomy h j with hlt | he | hgt
    · exact (ne_of_lt (hinc h j hlt hj)) heq
    · exact hne he
    · exact (ne_of_lt (hinc j h hgt hh)) heq.symm
  · intro h hh
    exact ⟨(hmem h hh).1, (hmem h hh).2.1⟩
  · intro σ hσ hCσ
    obtain ⟨τ, hτ, hHτ, hpre⟩ := hcover σ hσ hCσ
    obtain ⟨h, hh, heq⟩ := coded_enumeration_covers hI0 B H c hentry τ hτ hHτ
    exact ⟨h, hh, heq.symm ▸ hpre⟩

end Pigeonhole_Principle.BinaryString
