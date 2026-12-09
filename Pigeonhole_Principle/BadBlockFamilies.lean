module

public import Pigeonhole_Principle.UniformColorFamilies
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

theorem delta0_outEdge (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun w : Fin 5 → M ↦ OutEdge (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  have hx := (Delta0Function.var (3 : Fin 5) (M := M)).lt (.var 0)
  have hy := (Delta0Function.var (4 : Fin 5) (M := M)).lt (.var 0)
  have hRx := (Delta0Function.bit hI0 (.var (1 : Fin 5)) (.var 3)).eq (.const 1)
  have hRy := (Delta0Function.bit hI0 (.var (1 : Fin 5)) (.var 4)).eq (.const 1)
  have hn := ((Delta0Function.var (3 : Fin 5) (M := M)).eq (.var 4)).not
  have ho := (Delta0Function.bit hI0 (.var (2 : Fin 5))
    (.pair hI0 (.var 3) (.var 4))).eq (.const 1)
  exact hx.and (hy.and (hRx.and (hRy.and (hn.and ho))))

def PackedResolved (ρ : FOFormula (p + 4)) (q B x y : M) : Prop :=
  ∃ i < 2, ∃ z < B, PackedColorWitness ρ q x y i z

theorem pi_packedResolved (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    PiDefinable n (fun w : Fin 4 → M ↦ PackedResolved ρ (w 0) (w 1) (w 2) (w 3)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hbody : PiDefinable n (fun w : Fin 6 → M ↦
      PackedColorWitness ρ (w 0) (w 2) (w 3) (w 4) (w 5)) :=
    ((pi_packedColorWitness hI0 ρ hρ).reindex ![0, 2, 3, 4, 5]).congr (fun _ ↦ Iff.rfl)
  exact ((hbody.bounded_ex hI (.var 1)).bounded_ex hI (.const 2)).congr
    (fun _ ↦ Iff.rfl)

def PackedHasUnresolvedNeighbours (ρ : FOFormula (p + 4)) (q s R O B x t : M) : Prop :=
  ∃ Y < exp2 s, cardMask s Y = t ∧
    ∀ y < s, bitM Y y = 1 → OutEdge s R O x y ∧ ¬ PackedResolved ρ q B x y

theorem sigma_packedHasUnresolvedNeighbours (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    SigmaDefinable n (fun w : Fin 7 → M ↦
      PackedHasUnresolvedNeighbours ρ (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hu : SigmaDefinable n (fun w : Fin 9 → M ↦
      ¬ PackedResolved ρ (w 0) (w 4) (w 5) (w 8)) :=
    (((pi_packedResolved hI ρ hρ).reindex ![0, 4, 5, 8]).not).congr (fun _ ↦ Iff.rfl)
  have he : Delta0Definable (fun w : Fin 9 → M ↦ OutEdge (w 1) (w 2) (w 3) (w 5) (w 8)) :=
    ((delta0_outEdge hI0).reindex ![1, 2, 3, 5, 8]).congr (fun _ ↦ Iff.rfl)
  have hy : Delta0Definable (fun w : Fin 9 → M ↦ bitM (w 7) (w 8) = 1) :=
    (Delta0Function.bit hI0 (.var 7) (.var 8)).eq (.const 1)
  have hrow : SigmaDefinable n (fun w : Fin 8 → M ↦
      ∀ y < w 1, bitM (w 7) y = 1 →
        OutEdge (w 1) (w 2) (w 3) (w 5) y ∧ ¬ PackedResolved ρ (w 0) (w 4) (w 5) y) :=
    ((((hu.and_delta0 he).congr (fun _ ↦ and_comm)).guard_delta0 hy).bounded_all hI
      (.var 1)).congr (fun _ ↦ Iff.rfl)
  have hc : Delta0Definable (fun w : Fin 8 → M ↦ cardMask (w 1) (w 7) = w 6) :=
    (Delta0Function.card hI0 (.var 1) (.var 7)).eq (.var 6)
  exact (((hrow.and_delta0 hc).congr (fun _ ↦ and_comm)).bounded_ex
    ((TermDefinable.var 1).exp2)).congr (fun _ ↦ Iff.rfl)

def BadBlockWitness (ρ : FOFormula (p + 4)) (q j B : M) : Prop :=
  let d : Fin 6 → M := packedParameters q
  ∃ x < d 1, bitM (seqAt (d 1) (d 5) j) x = 1 ∧
    ¬ PackedHasUnresolvedNeighbours ρ (d 0) (d 1) (d 2) (d 3) B x (d 4)

theorem pi_badBlockWitness (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    PiDefinable n (fun w : Fin 3 → M ↦ BadBlockWitness ρ (w 0) (w 1) (w 2)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hl : PiDefinable n (fun w : Fin 9 → M ↦
      ¬ PackedHasUnresolvedNeighbours ρ (w 0) (w 1) (w 2) (w 3) (w 7) (w 8) (w 4)) :=
    (((sigma_packedHasUnresolvedNeighbours hI ρ hρ).reindex ![0, 1, 2, 3, 7, 8, 4]).not).congr
      (fun _ ↦ Iff.rfl)
  have hb : Delta0Definable (fun w : Fin 9 → M ↦ bitM (seqAt (w 1) (w 5) (w 6)) (w 8) = 1) :=
    (Delta0Function.bit hI0 (.seqEntry hI0 (.var 1) (.var 5) (.var 6)) (.var 8)).eq (.const 1)
  have he : PiDefinable n (fun w : Fin 8 → M ↦
      ∃ x < w 1, bitM (seqAt (w 1) (w 5) (w 6)) x = 1 ∧
        ¬ PackedHasUnresolvedNeighbours ρ (w 0) (w 1) (w 2) (w 3) (w 7) x (w 4)) :=
    (((hl.and_delta0 hb).congr (fun _ ↦ and_comm)).bounded_ex hI (.var 1)).congr
      (fun _ ↦ Iff.rfl)
  let fs : Fin 8 → (Fin 3 → M) → M := Fin.append
    (fun i : Fin 6 ↦ fun w : Fin 3 → M ↦ packedParameters (w 0) i)
    ![(fun w ↦ w 1), (fun w ↦ w 2)]
  have hfs : ∀ i, Delta0Function (fs i) := by
    intro i
    refine Fin.addCases (motive := fun i : Fin 8 ↦ Delta0Function (fs i))
      (fun j : Fin 6 ↦ ?_) (fun j : Fin 2 ↦ ?_) i
    · simpa only [fs, Fin.append_left] using
        Delta0Function.packedParameter hI0 (Delta0Function.var (0 : Fin 3)) j
    · fin_cases j
      · change Delta0Function (fun w : Fin 3 → M ↦ w 1)
        exact .var 1
      · change Delta0Function (fun w : Fin 3 → M ↦ w 2)
        exact .var 2
  exact (he.comp fs hfs).congr (fun _ ↦ Iff.rfl)

theorem packedHasUnresolvedNeighbours_iff (P : PresentedColoring n M)
    (q : M) (hq : packedParameters q = P.values) (R O B x t : M) :
    PackedHasUnresolvedNeighbours P.formula q P.bound R O B x t ↔
      P.HasUnresolvedNeighbours R O B x t := by
  simp only [PackedHasUnresolvedNeighbours, PresentedColoring.HasUnresolvedNeighbours,
    PackedResolved, PresentedColoring.Unresolved, PresentedColoring.Resolved,
    PackedColorWitness, hq, append_four, PresentedColoring.Witness]

theorem badBlockWitness_iff (P : PresentedColoring n M) (q q' R O t X : M)
    (hq : packedParameters q = P.values)
    (hq' : packedParameters q' = ![q, P.bound, R, O, t, X]) (j B : M) :
    BadBlockWitness P.formula q' j B ↔
      ∃ x < P.bound, bitM (seqAt P.bound X j) x = 1 ∧
        ¬ P.HasUnresolvedNeighbours R O B x t := by
  simp only [BadBlockWitness, hq']
  change (∃ x < P.bound, bitM (seqAt P.bound X j) x = 1 ∧
    ¬ PackedHasUnresolvedNeighbours P.formula q P.bound R O B x t) ↔ _
  simp only [packedHasUnresolvedNeighbours_iff P q hq]

end Pigeonhole_Principle
