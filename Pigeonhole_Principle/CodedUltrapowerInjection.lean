module

public import Pigeonhole_Principle.CodedUltrapowerLos
public import Pigeonhole_Principle.InjectionStages

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a}) (hI0 : ModelsISigma 0 M ∅)

def diagonal : Carrier a U hI0 := ofDefinable a U hI0 (Delta0Function.var 0)

theorem diagonal_lt_embed : diagonal a U hI0 < embed a U hI0 a :=
  (ofDefinable_lt_iff a U hI0 (.var 0) (.const a)).mpr
    (Filter.Eventually.of_forall fun i ↦ i.2)

theorem diagonal_has_no_image {n p : ℕ} (h : M)
    (U : Ultrafilter {i : M // i < 2 * h}) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma n M) (φ : FOFormula (p + 3)) (hφ : φ.IsPi n)
    (v : Fin p → M) (A : InjectionStageFamily φ v h)
    (havoid : ∀ W : M, {i | bitM (A.mask W) i.1 ≠ 1} ∈ U) :
    ∀ y : Carrier (2 * h) U hI0, y < embed (2 * h) U hI0 h →
      ∀ z : Carrier (2 * h) U hI0,
        ¬ FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc
          (embed (2 * h) U hI0 ∘ v) (diagonal (2 * h) U hI0)) y) z) := by
  intro y hy z hz
  obtain ⟨g, hg, rfl⟩ := exists_definable_representative (2 * h) U hI0 y
  obtain ⟨r, hr, rfl⟩ := exists_definable_representative (2 * h) U hI0 z
  obtain ⟨K, c, _, hc⟩ := hr.exists_interval_code hI0 (2 * h)
  let fs : Fin (p + 3) → (Fin 1 → M) → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun j _ ↦ v j) (fun w ↦ w 0)) g) r
  have hfs : ∀ j, Delta0Function (fs j) :=
    Delta0Function.snocFamily (Delta0Function.snocFamily
      (Delta0Function.snocFamily (fun j ↦ .const (v j)) (.var 0)) hg) hr
  have hvec : (fun j ↦ ofDefinable (2 * h) U hI0 (hfs j)) =
      Fin.snoc (Fin.snoc (Fin.snoc (embed (2 * h) U hI0 ∘ v)
        (diagonal (2 * h) U hI0)) (ofDefinable (2 * h) U hI0 hg))
          (ofDefinable (2 * h) U hI0 hr) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [ofDefinable, fs]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [ofDefinable, fs]
      | cast j =>
        cases j using Fin.lastCases <;> simp [ofDefinable, fs, diagonal, embed]
  have hm := (hasLos_pi (2 * h) U hI0 hM hφ fs hfs).mp (hvec.symm ▸ hz)
  have hye := (ofDefinable_lt_iff (2 * h) U hI0 hg (.const h)).mp hy
  have havev : ∀ᶠ i in (U : Filter {i : M // i < 2 * h}),
      bitM (A.mask (pairIndexBound (h + exp2 K))) i.1 ≠ 1 := havoid _
  obtain ⟨i, ⟨hmi, hyi⟩, hni⟩ := ((hm.and hye).and havev).exists
  apply hni
  have hri : r ![i.1] < exp2 K := by
    rw [← hc i.1 i.2]
    exact seqAt_lt hI0 K c i.1
  apply A.contains_matrix hI0 i.2 hyi hri
  have hsource : (fun j ↦ fs j ![i.1]) =
      Fin.snoc (Fin.snoc (Fin.snoc v i.1) (g ![i.1])) (r ![i.1]) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [fs]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [fs]
      | cast j =>
        cases j using Fin.lastCases <;> simp [fs]
  exact hsource ▸ hmi

theorem exists_missing_input {n p : ℕ} (h : M)
    (U : Ultrafilter {i : M // i < 2 * h}) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma n M) (φ : FOFormula (p + 3)) (hφ : φ.IsPi n)
    (v : Fin p → M) (A : InjectionStageFamily φ v h)
    (havoid : ∀ W : M, {i | bitM (A.mask W) i.1 ≠ 1} ∈ U) :
    ∃ x : Carrier (2 * h) U hI0, x < 2 * embed (2 * h) U hI0 h ∧
      ∀ y < embed (2 * h) U hI0 h,
        ¬ FOHolds φ.ex (Fin.snoc (Fin.snoc (embed (2 * h) U hI0 ∘ v) x) y) := by
  have he : IsSigmaElementary (n + 1) (embed (2 * h) U hI0) :=
    embed_isSigmaElementary (2 * h) U hI0 hM
  refine ⟨diagonal (2 * h) U hI0, ?_, ?_⟩
  · have hlt := diagonal_lt_embed (2 * h) U hI0
    have htwo : embed (2 * h) U hI0 2 = 2 := by simpa using he.map_natCast 2
    simpa only [he.map_mul, htwo] using hlt
  · intro y hy
    rw [FOHolds, L2Formula.holds_ex]
    rintro ⟨z, hz⟩
    exact diagonal_has_no_image h U hI0 hM φ hφ v A havoid y hy z hz

end CodedUltrapower

end Pigeonhole_Principle
