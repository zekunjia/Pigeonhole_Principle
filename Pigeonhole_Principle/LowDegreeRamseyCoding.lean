module

public import Pigeonhole_Principle.StarBlockSchemes
public import Pigeonhole_Principle.GraphSystems
public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace LowDegreeRamsey

variable {n : ℕ} {M : Type*} [ExpArith M]

omit [ExpArith M] in
private theorem append_four {p : ℕ} (v : Fin p → M) (a b c d : M) :
    Fin.append v ![a, b, c, d] = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d := by
  have ht : ![a, b, c, d] = Fin.snoc ![a, b, c] d := by ext i; fin_cases i <;> rfl
  rw [ht, Fin.append_snoc, append_three]

theorem exists_color_witness_code (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) (B i : M) :
    ∃ C < exp2 (pairIndexBound P.bound),
      ∀ x < P.bound, ∀ y < P.bound,
        bitM C (mPair x y) = 1 ↔ ∃ z < B, P.Witness x y i z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hraw := PiDefinable.of_formula_params (p := P.parameters) (q := 4)
    P.formula P.isPi P.values
  have hW : PiDefinable n (fun w : Fin 2 → M ↦
      P.Witness (mUnpair1 (w 0)) (mUnpair2 (w 0)) i (w 1)) := by
    have hp := hraw.comp
      ![(fun w : Fin 2 → M ↦ min (mUnpair1 (w 0)) (mUnpair2 (w 0))),
        (fun w ↦ max (mUnpair1 (w 0)) (mUnpair2 (w 0))),
        (fun _ ↦ i), (fun w ↦ w 1)]
      (by
        intro j
        fin_cases j
        · exact (Delta0Function.unpairLeft hI0 (.var 0)).min
            (Delta0Function.unpairRight hI0 (.var 0))
        · exact (Delta0Function.unpairLeft hI0 (.var 0)).max
            (Delta0Function.unpairRight hI0 (.var 0))
        · exact .const i
        · exact .var 1)
    exact hp.congr (fun w ↦ by
      have hvec : (fun j ↦
          ![(fun w : Fin 2 → M ↦ min (mUnpair1 (w 0)) (mUnpair2 (w 0))),
            (fun w ↦ max (mUnpair1 (w 0)) (mUnpair2 (w 0))),
            (fun _ ↦ i), (fun w ↦ w 1)] j w) =
          ![min (mUnpair1 (w 0)) (mUnpair2 (w 0)),
            max (mUnpair1 (w 0)) (mUnpair2 (w 0)), i, w 1] := by
        ext j
        fin_cases j <;> rfl
      rw [hvec, append_four]
      rfl)
  have hBelow : PiDefinable n (fun w : Fin 1 → M ↦
      ∃ z < B, P.Witness (mUnpair1 (w 0)) (mUnpair2 (w 0)) i z) :=
    (hW.bounded_ex hI (.const B)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨C, hC, hbits⟩ := hBelow.exists_bitmask hI (pairIndexBound P.bound)
  refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
  simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
    hbits (mPair x y) (mPair_lt_pairIndexBound hI0 hx.le hy.le)

structure ResolutionCodes (P : PresentedColoring n M) (B : M) where
  zeroMask : M
  oneMask : M
  zero_lt : zeroMask < exp2 (pairIndexBound P.bound)
  one_lt : oneMask < exp2 (pairIndexBound P.bound)
  zero_iff : ∀ x < P.bound, ∀ y < P.bound,
    bitM zeroMask (mPair x y) = 1 ↔ ∃ z < B, P.Witness x y 0 z
  one_iff : ∀ x < P.bound, ∀ y < P.bound,
    bitM oneMask (mPair x y) = 1 ↔ ∃ z < B, P.Witness x y 1 z

theorem exists_resolutionCodes (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) (B : M) : Nonempty (ResolutionCodes P B) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_color_witness_code P hI B 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_color_witness_code P hI B 1
  exact ⟨⟨C₀, C₁, hC₀, hC₁, h₀, h₁⟩⟩

namespace ResolutionCodes

variable {P : PresentedColoring n M} {B : M}

noncomputable def color (C : ResolutionCodes P B) (O x y : M) : M := by
  classical
  exact if bitM C.zeroMask (mPair x y) = 1 then 0
    else if bitM C.oneMask (mPair x y) = 1 then 1
    else if bitM O (mPair x y) = 1 then 2 else 3

theorem color_delta0 (C : ResolutionCodes P B) (hI0 : ModelsISigma 0 M ∅) (O : M) :
    Delta0Function (fun v : Fin 2 → M ↦ C.color O (v 0) (v 1)) := by
  classical
  exact Delta0Function.ite
    ((Delta0Function.bit hI0 (.const C.zeroMask)
      (.pair hI0 (.var 0) (.var 1))).eq (.const 1)) (.const 0)
    (Delta0Function.ite
      ((Delta0Function.bit hI0 (.const C.oneMask)
        (.pair hI0 (.var 0) (.var 1))).eq (.const 1)) (.const 1)
      (Delta0Function.ite
        ((Delta0Function.bit hI0 (.const O)
          (.pair hI0 (.var 0) (.var 1))).eq (.const 1)) (.const 2) (.const 3)))

theorem color_cases (C : ResolutionCodes P B) (O x y : M) :
    C.color O x y = 0 ∨ C.color O x y = 1 ∨ C.color O x y = 2 ∨ C.color O x y = 3 := by
  classical
  unfold color
  split_ifs <;> tauto

theorem color_lt_four (C : ResolutionCodes P B) (O x y : M) : C.color O x y < 4 := by
  rcases C.color_cases O x y with h | h | h | h <;> rw [h]
  all_goals norm_num

theorem unresolved_of_missing (C : ResolutionCodes P B) {x y : M}
    (hx : x < P.bound) (hy : y < P.bound)
    (h₀ : bitM C.zeroMask (mPair x y) ≠ 1)
    (h₁ : bitM C.oneMask (mPair x y) ≠ 1) : P.Unresolved B x y := by
  rintro ⟨i, hi, z, hz, hW⟩
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl
  · exact h₀ ((C.zero_iff x hx y hy).mpr ⟨z, hz, hW⟩)
  · exact h₁ ((C.one_iff x hx y hy).mpr ⟨z, hz, hW⟩)

theorem color_zero_rel (C : ResolutionCodes P B) (O : M) {x y : M}
    (hx : x < P.bound) (hy : y < P.bound) (hxy : x < y)
    (h : C.color O x y = 0) : P.Rel x y 0 := by
  classical
  unfold color at h
  split_ifs at h with h₀ h₁ hO
  · obtain ⟨z, _hz, hW⟩ := (C.zero_iff x hx y hy).mp h₀
    exact ⟨z, by simpa only [PresentedColoring.Witness, min_eq_left hxy.le,
      max_eq_right hxy.le] using hW⟩
  all_goals norm_num at h

theorem color_one_rel (C : ResolutionCodes P B) (O : M) {x y : M}
    (hx : x < P.bound) (hy : y < P.bound) (hxy : x < y)
    (h : C.color O x y = 1) : P.Rel x y 1 := by
  classical
  unfold color at h
  split_ifs at h with h₀ h₁ hO
  · norm_num at h
  · obtain ⟨z, _hz, hW⟩ := (C.one_iff x hx y hy).mp h₁
    exact ⟨z, by simpa only [PresentedColoring.Witness, min_eq_left hxy.le,
      max_eq_right hxy.le] using hW⟩
  all_goals norm_num at h

theorem color_two_outgoing (C : ResolutionCodes P B) {R O x y : M}
    (hx : x < P.bound) (hy : y < P.bound) (hRx : bitM R x = 1)
    (hRy : bitM R y = 1) (hxy : x < y) (h : C.color O x y = 2) :
    OutEdge P.bound R O x y ∧ P.Unresolved B x y := by
  classical
  unfold color at h
  split_ifs at h with h₀ h₁ hO
  · norm_num at h
  · norm_num at h
  · exact ⟨⟨hx, hy, hRx, hRy, ne_of_lt hxy, hO⟩,
      C.unresolved_of_missing hx hy h₀ h₁⟩
  · norm_num at h

theorem color_three_outgoing (C : ResolutionCodes P B) {R O x y : M}
    (hOrient : IsOrientation P.bound R O)
    (hx : x < P.bound) (hy : y < P.bound) (hRx : bitM R x = 1)
    (hRy : bitM R y = 1) (hxy : x < y) (h : C.color O x y = 3) :
    OutEdge P.bound R O y x ∧ P.Unresolved B y x := by
  classical
  unfold color at h
  split_ifs at h with h₀ h₁ hO
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · have hback : bitM O (mPair y x) = 1 := by
      by_contra hback
      exact hO ((hOrient.2 x hx y hy hRx hRy (ne_of_lt hxy)).mpr hback)
    refine ⟨⟨hy, hx, hRy, hRx, ne_of_gt hxy, hback⟩, ?_⟩
    have hu := C.unresolved_of_missing hx hy h₀ h₁
    simpa only [PresentedColoring.Unresolved, PresentedColoring.Resolved,
      PresentedColoring.Witness, min_comm y x, max_comm y x] using hu

end ResolutionCodes

end LowDegreeRamsey

end Pigeonhole_Principle
