module

public import Pigeonhole_Principle.PackedParameterFamilies
public import Pigeonhole_Principle.StarBlockSchemes

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

def PackedColorWitness (ρ : FOFormula (p + 4)) (q x y i z : M) : Prop :=
  FOHolds ρ (Fin.append (packedParameters q) ![min x y, max x y, i, z])

theorem pi_packedColorWitness (hI0 : ModelsISigma 0 M ∅)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    PiDefinable n (fun w : Fin 5 → M ↦
      PackedColorWitness ρ (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  let fs : Fin (p + 4) → (Fin 5 → M) → M := Fin.append
    (fun j w ↦ packedParameters (w 0) j)
    ![(fun w ↦ min (w 1) (w 2)), (fun w ↦ max (w 1) (w 2)),
      (fun w ↦ w 3), (fun w ↦ w 4)]
  have hfs : ∀ j, Delta0Function (fs j) := by
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [fs, Fin.append_left] using
        Delta0Function.packedParameter hI0 (Delta0Function.var (0 : Fin 5)) i
    · fin_cases i
      · simpa [fs] using
          ((Delta0Function.var (1 : Fin 5)).min (.var 2) :
            Delta0Function (fun w : Fin 5 → M ↦ min (w 1) (w 2)))
      · simpa [fs] using
          ((Delta0Function.var (1 : Fin 5)).max (.var 2) :
            Delta0Function (fun w : Fin 5 → M ↦ max (w 1) (w 2)))
      · simpa [fs] using (Delta0Function.var (3 : Fin 5) :
          Delta0Function (fun w : Fin 5 → M ↦ w 3))
      · simpa [fs] using (Delta0Function.var (4 : Fin 5) :
          Delta0Function (fun w : Fin 5 → M ↦ w 4))
  refine ((PiDefinable.of_formula ρ hρ).comp fs hfs).congr fun w ↦ ?_
  unfold PackedColorWitness
  have he : (fun i ↦ fs i w) =
      Fin.append (packedParameters (w 0)) ![min (w 1) (w 2), max (w 1) (w 2), w 3, w 4] := by
    ext j
    exact Fin.addCases (fun i ↦ by simp [fs]) (fun i ↦ by fin_cases i <;> simp [fs]) j
  rw [he]

def PackedStarWitness (ρ : FOFormula (p + 4)) (q y z : M) : Prop :=
  mUnpair1 z < 2 ∧ PackedColorWitness ρ (mUnpair1 q) (mUnpair2 q) y
    (mUnpair1 z) (mUnpair2 z)

theorem pi_packedStarWitness (hI0 : ModelsISigma 0 M ∅)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    PiDefinable n (fun w : Fin 3 → M ↦ PackedStarWitness ρ (w 0) (w 1) (w 2)) := by
  have hr := (pi_packedColorWitness hI0 ρ hρ).comp
    ![(fun w : Fin 3 → M ↦ mUnpair1 (w 0)), (fun w ↦ mUnpair2 (w 0)),
      (fun w ↦ w 1), (fun w ↦ mUnpair1 (w 2)), (fun w ↦ mUnpair2 (w 2))]
    (by
      intro i
      fin_cases i
      · exact .unpairLeft hI0 (.var 0)
      · exact .unpairRight hI0 (.var 0)
      · exact .var 1
      · exact .unpairLeft hI0 (.var 2)
      · exact .unpairRight hI0 (.var 2))
  have hg : Delta0Definable (fun w : Fin 3 → M ↦ mUnpair1 (w 2) < 2) :=
    (Delta0Function.unpairLeft hI0 (.var 2)).lt (.const 2)
  exact (hr.and_delta0 hg).congr (fun _ ↦ and_comm)

theorem packedStarWitness_iff (hI0 : ModelsISigma 0 M ∅)
    (P : PresentedColoring n M) (q : M) (hq : packedParameters q = P.values)
    (x y z : M) :
    PackedStarWitness P.formula (mPair q x) y z ↔
      mUnpair1 z < 2 ∧ P.Witness x y (mUnpair1 z) (mUnpair2 z) := by
  simp only [PackedStarWitness, PackedColorWitness, mUnpair1_mPair hI0,
    mUnpair2_mPair hI0, hq, append_four, PresentedColoring.Witness]

namespace PresentedColoring

theorem pi_witness (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅) :
    PiDefinable n (fun w : Fin 4 → M ↦ P.Witness (w 0) (w 1) (w 2) (w 3)) := by
  obtain ⟨q, hq⟩ := exists_packedParameters hI0 P.values
  have h := (pi_packedColorWitness hI0 P.formula P.isPi).comp
    ![(fun _ : Fin 4 → M ↦ q), (fun w ↦ w 0), (fun w ↦ w 1),
      (fun w ↦ w 2), (fun w ↦ w 3)]
    (by
      intro i
      fin_cases i
      · exact .const q
      · exact .var 0
      · exact .var 1
      · exact .var 2
      · exact .var 3)
  exact h.congr (fun w ↦ by
    change PackedColorWitness P.formula q (w 0) (w 1) (w 2) (w 3) ↔ _
    simp only [PackedColorWitness, hq, append_four, Witness])

theorem witness_symm (P : PresentedColoring n M) (x y i z : M) :
    P.Witness x y i z ↔ P.Witness y x i z := by
  simp only [Witness, min_comm x y, max_comm x y]

theorem witness_iff_rel (P : PresentedColoring n M) (x y i : M) :
    (∃ z, P.Witness x y i z) ↔ P.Rel (min x y) (max x y) i := Iff.rfl

theorem Presents.exists_witness {P : PresentedColoring n M} (hP : P.Presents)
    {x y : M} (hx : x < P.bound) (hy : y < P.bound)
    (hAx : bitM P.code x = 1) (hAy : bitM P.code y = 1) (hne : x ≠ y) :
    ∃ i < 2, ∃ z, P.Witness x y i z := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨i, ⟨hi, z, hz⟩, _⟩ := hP x hx y hy hxy hAx hAy
    exact ⟨i, hi, z, by simpa only [Witness, min_eq_left hxy.le, max_eq_right hxy.le] using hz⟩
  · obtain ⟨i, ⟨hi, z, hz⟩, _⟩ := hP y hy x hx hyx hAy hAx
    exact ⟨i, hi, z, by simpa only [Witness, min_eq_right hyx.le, max_eq_left hyx.le] using hz⟩

end PresentedColoring

end Pigeonhole_Principle
