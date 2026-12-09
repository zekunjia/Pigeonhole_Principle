module

public import Pigeonhole_Principle.ComparisonPresentationProperties

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith ComparisonFormula

universe u

variable {n p : ℕ} {M : Type u} [ExpArith M]

namespace ComparisonPresentation

omit [ExpArith M] in
private theorem append_five (v : Fin p → M) (a b c d e : M) :
    Fin.append v ![a, b, c, d, e] =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d) e := by
  have ht : ![a, b, c, d, e] = Fin.snoc (Fin.snoc (Fin.snoc ![a, b] c) d) e := by
    ext i
    fin_cases i <;> rfl
  rw [ht, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc, append_two]

theorem pi_tableWitness (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) (s : M) :
    PiDefinable (n + 1) (fun w : Fin 1 → M ↦
      TableWitness ρ (negative.{u} ρ hρ) v s (w 0)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨ψ, hψ, hψiff⟩ := exists_certifiedTable_formula.{u}
    ρ (negative.{u} ρ hρ) hρ (negative_isPi ρ hρ)
  have htab : PiDefinable (n + 1) (fun w : Fin 5 → M ↦
      CertifiedTable ρ (negative.{u} ρ hρ) v (w 0) (w 1) (w 2) (w 3) (w 4)) := by
    refine (PiDefinable.of_formula_params (p := p) (q := 5) ψ hψ v).congr fun w ↦ ?_
    have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by ext i; fin_cases i <;> rfl
    rw [hw, append_five]
    exact hψiff M hI v _ _ _ _ _
  have hcomp := htab.comp
    ![fun _ : Fin 1 → M ↦ pairIndexBound s,
      fun w ↦ mUnpair1 (mUnpair2 (w 0)), fun w ↦ mUnpair1 (w 0),
      fun w ↦ mUnpair1 (mUnpair2 (mUnpair2 (w 0))),
      fun w ↦ mUnpair2 (mUnpair2 (mUnpair2 (w 0)))]
    (by intro j; fin_cases j
        · exact .const _
        · exact .unpairLeft hI0 (.unpairRight hI0 (.var 0))
        · exact .unpairLeft hI0 (.var 0)
        · exact .unpairLeft hI0 (.unpairRight hI0 (.unpairRight hI0 (.var 0)))
        · exact .unpairRight hI0 (.unpairRight hI0 (.unpairRight hI0 (.var 0))))
  have hf : Delta0Definable (fun w : Fin 1 → M ↦ FullPairMask s (mUnpair1 (mUnpair2 (w 0)))) := by
    have hb : Delta0Definable (fun w : Fin 2 → M ↦
        bitM (mUnpair1 (mUnpair2 (w 0))) (w 1) = 1) :=
      (Delta0Function.bit hI0 (.unpairLeft hI0 (.unpairRight hI0 (.var 0)))
        (.var 1)).eq (.const 1)
    exact ((Delta0Function.unpairLeft hI0 (.unpairRight hI0 (.var 0))).lt
      (.const (exp2 (pairIndexBound s)))).and (hb.bounded_all (.const (pairIndexBound s)))
  exact (hcomp.and_delta0 hf).congr (fun _ ↦ and_comm)

theorem exists_max_cutoff (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) (s W : M) :
    ∃ B : M,
      (∀ w < W, TableWitness ρ (negative.{u} ρ hρ) v s w → mUnpair1 w ≤ B) ∧
      ((B = 0 ∧ ∀ w < W, ¬ TableWitness ρ (negative.{u} ρ hρ) v s w) ∨
        ∃ w < W, TableWitness ρ (negative.{u} ρ hρ) v s w ∧ mUnpair1 w = B) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨V, _hV, hVs⟩ := (pi_tableWitness hI ρ hρ v s).exists_bitmask hI W
  by_cases hex : ∃ w < W, bitM V w = 1
  · have him : Delta0Definable (fun t : Fin 1 → M ↦
        ∃ w < W, bitM V w = 1 ∧ mUnpair1 w = t 0) := by
      have hp : Delta0Definable (fun t : Fin 2 → M ↦
          bitM V (t 1) = 1 ∧ mUnpair1 (t 1) = t 0) :=
        ((Delta0Function.bit hI0 (.const V) (.var 1)).eq (.const 1)).and
          ((Delta0Function.unpairLeft hI0 (.var 1)).eq (.var 0))
      exact hp.bounded_ex (.const W)
    have himex : ∃ B < W, ∃ w < W, bitM V w = 1 ∧ mUnpair1 w = B := by
      obtain ⟨w, hw, hVw⟩ := hex
      exact ⟨mUnpair1 w, lt_of_le_of_lt (mUnpair1_le hI0 w) hw, w, hw, hVw, rfl⟩
    obtain ⟨B, _hB, hBm, hmax⟩ := him.exists_greatest hI0 W himex
    obtain ⟨w, hw, hVw, hwB⟩ := hBm
    refine ⟨B, ?_, Or.inr ⟨w, hw, (hVs w hw).mp hVw, hwB⟩⟩
    intro z hz htab
    exact hmax _ (lt_of_le_of_lt (mUnpair1_le hI0 z) hz)
      ⟨z, hz, (hVs z hz).mpr htab, rfl⟩
  · have hnone : ∀ w < W, ¬ TableWitness ρ (negative.{u} ρ hρ) v s w :=
      fun w hw ht ↦ hex ⟨w, hw, (hVs w hw).mpr ht⟩
    exact ⟨0, fun w hw ht ↦ (hnone w hw ht).elim, Or.inl ⟨rfl, hnone⟩⟩

end ComparisonPresentation

namespace PartitionSystem

theorem comparisonPresentation_cutoff (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (W : M) :
    ∃ B : M, ∀ x < P.size, ∀ y < P.size,
      (P.comparisonPresentation A hA).UnresolvedEq W x y ↔ P.Cutoff B x y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let C := P.comparisonPresentation A hA
  obtain ⟨B, hmax, hcase⟩ := ComparisonPresentation.exists_max_cutoff hI
    P.system.formula P.system.isPi P.system.values P.size W
  have hresolved {x y : M} (hx : x < P.size) (hy : y < P.size) (hne : x ≠ y) :
      C.Resolved W x y ↔ ¬ P.Cutoff B x y := by
    have hxy : min x y < max x y := min_lt_max.mpr hne
    have hy' : max x y < P.size := max_lt hx hy
    have hsort : P.Cutoff B (min x y) (max x y) ↔ P.Cutoff B x y := by
      rcases le_total x y with h | h
      · simp only [min_eq_left h, max_eq_right h]
      · simp only [min_eq_right h, max_eq_left h]
        exact ⟨fun h ↦ P.cutoff_symm B h, fun h ↦ P.cutoff_symm B h⟩
    constructor
    · rintro ⟨i, _hi, w, hw, hmat⟩
      have hr := (ComparisonPresentation.formula_iff P.system.formula P.system.isPi M hI
        P.system.values P.size (min x y) (max x y) i w).mp hmat
      have hs := (ComparisonPresentation.rel_sound hI P.system.formula P.system.isPi
        P.system.values hr).2
      intro hcut
      exact hs (P.cutoff_mono (hmax w hw hr.1) (hsort.mpr hcut))
    · intro hsep
      obtain ⟨i, hi, _huniq⟩ := P.rawColor_total_unique hI hT hxy hy'
      rcases hcase with ⟨rfl, _hnone⟩ | ⟨w, hw, ht, hwB⟩
      · exact (hsep (Or.inr (by rintro ⟨z, hz, _⟩; exact not_lt_of_ge zero_le hz))).elim
      · refine ⟨i, hi.1, w, hw, ?_⟩
        apply (ComparisonPresentation.formula_iff P.system.formula P.system.isPi M hI
          P.system.values P.size (min x y) (max x y) i w).mpr
        refine ⟨ht, (ht.isPairWitnessTable hI0
          (ComparisonPresentation.negative_iff P.system.formula P.system.isPi M hI0
            P.system.values)).color_iff _ _ _ |>.mpr ?_⟩
        exact ⟨hi.2, fun h ↦ hsep (hsort.mp (hwB ▸ h))⟩
  refine ⟨B, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst y
    exact ⟨fun _ ↦ P.cutoff_refl B x, fun _ ↦ Or.inl rfl⟩
  · change (x = y ∨ ¬ C.Resolved W x y) ↔ P.Cutoff B x y
    simp only [hxy, false_or, hresolved hx hy hxy, not_not]

theorem comparisonPresentation_unresolvedWidth (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    {m : M} (hwidth : P.WidthAtMost m) (W : M) :
    (P.comparisonPresentation A hA).UnresolvedWidth W m := by
  obtain ⟨B, hB⟩ := P.comparisonPresentation_cutoff hI hT A hA W
  obtain ⟨R, hR, hRc⟩ := hwidth B
  refine ⟨fun x hx _ ↦ (hB x hx x hx).mpr (P.cutoff_refl B x), ?_, ?_, R, hR.1, hRc, ?_⟩
  · intro x hx y hy _ _ hxy
    exact (hB y hy x hx).mpr (P.cutoff_symm B ((hB x hx y hy).mp hxy))
  · intro x hx y hy z hz _ _ _ hxy hyz
    exact (hB x hx z hz).mpr (P.cutoff_trans B hx hy hz
      ((hB x hx y hy).mp hxy) ((hB y hy z hz).mp hyz))
  · intro x hx
    rw [hR.2 x hx]
    change (∀ y < x, ¬ P.Cutoff B y x) ↔ bitM A x = 1 ∧
      ∀ y < x, bitM A y = 1 → ¬ (P.comparisonPresentation A hA).UnresolvedEq W y x
    constructor
    · intro h
      exact ⟨hfull x hx, fun y hy _ hu ↦ h y hy ((hB y (lt_trans hy hx) x hx).mp hu)⟩
    · rintro ⟨_, h⟩ y hy hc
      exact h y hy (hfull y (lt_trans hy hx)) ((hB y (lt_trans hy hx) x hx).mpr hc)

end PartitionSystem

end Pigeonhole_Principle
