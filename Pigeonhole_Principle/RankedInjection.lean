module

public import Pigeonhole_Principle.WitnessRankDefinability
public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem witnessRank_lt_of_stage_bound {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A h : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    (hStages : ∀ W : M, ∃ D : M,
      (∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R x z) ∧
        cardMask B D ≤ h)
    {x : M} (hx : x < B) (hAx : bitM A x = 1) :
    witnessRank hI hR B A hTotal x < h := by
  obtain ⟨D, hD, hcard⟩ := hStages (witnessKey hI hR x + 1)
  exact add_one_le_iff.mp
    (le_trans (witnessRank_add_one_le_stage hI hR hTotal hx hAx hD) hcard)

theorem stage_bound_pos_of_nonempty {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A h : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    (hStages : ∀ W : M, ∃ D : M,
      (∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R x z) ∧
        cardMask B D ≤ h)
    (hpos : 0 < cardMask B A) : 0 < h := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨x, hx, hAx, _hmin⟩ := exists_least_bit hI0 B A hpos
  exact lt_of_le_of_lt zero_le (witnessRank_lt_of_stage_bound hI hR hTotal hStages hx hAx)

theorem exists_ranked_formulaInjection {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A a h : M) (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    (ha : a ≤ cardMask B A)
    (hStages : ∀ W : M, ∃ D : M,
      (∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R x z) ∧
        cardMask B D ≤ h) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v a h := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B A a ha
  let f : M → M := fun x ↦ witnessRank hI hR B A hTotal (seqAt B e x)
  have hfBound : ∀ x < a, f x < h := by
    intro x hx
    exact witnessRank_lt_of_stage_bound hI hR hTotal hStages
      (hentry x hx).1 (hentry x hx).2.1
  have hfInj : Set.InjOn f {x : M | x < a} := by
    intro x hx y hy hxy
    have heq : seqAt B e x = seqAt B e y := witnessRank_injective hI hR hTotal
      ⟨(hentry x hx).1, (hentry x hx).2.1⟩
      ⟨(hentry y hy).1, (hentry y hy).2.1⟩ hxy
    rcases lt_trichotomy x y with hlt | heqxy | hgt
    · exact ((ne_of_lt (hinc x y hlt hy)) heq).elim
    · exact heqxy
    · exact ((ne_of_lt (hinc y x hgt hx)) heq.symm).elim
  let P : (Fin 2 → M) → Prop := fun w ↦
    w 0 < a ∧ WitnessRankRelation R B A (seqAt B e (w 0)) (w 1)
  have hP : SigmaDefinable (n + 1) P := by
    have hRank : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
        WitnessRankRelation R B A (seqAt B e (w 0)) (w 1)) :=
      (sigma_witnessRankRelation hI hR B A).comp
        ![(fun w : Fin 2 → M ↦ seqAt B e (w 0)), (fun w ↦ w 1)]
        (by
          intro j
          fin_cases j
          · exact Delta0Function.seqEntry hI0 (.const B) (.const e) (.var 0)
          · exact .var 1)
    exact (hRank.and_delta0 ((Delta0Function.var 0).lt (.const a))).congr
      (fun _ ↦ and_comm)
  have hPiff (x y : M) (hx : x < a) : P ![x, y] ↔ y = f x := by
    change (x < a ∧ WitnessRankRelation R B A (seqAt B e x) y) ↔ _
    rw [witnessRankRelation_iff hI hR hTotal]
    exact ⟨fun H ↦ H.2.2.2,
      fun hy ↦ ⟨hx, (hentry x hx).1, (hentry x hx).2.1, hy⟩⟩
  obtain ⟨p, v, θ, hθ, hθiff⟩ := hP
  have hev (x y : M) :
      FOHolds θ (Fin.snoc (Fin.snoc v x) y) ↔ P ![x, y] := by
    simpa only [append_two] using hθiff ![x, y]
  refine ⟨p, θ, hθ, v, ?_, ?_⟩
  · intro x hx
    exact ⟨f x, hfBound x hx, (hev x (f x)).mpr ((hPiff x (f x) hx).mpr rfl)⟩
  · intro x hx x' hx' y _hy y' _hy' hxy hx'y'
    have heq := (hPiff x y hx).mp ((hev x y).mp hxy)
    have heq' := (hPiff x' y' hx').mp ((hev x' y').mp hx'y')
    constructor
    · intro hxx'
      exact heq.trans ((congrArg f hxx').trans heq'.symm)
    · intro hyy'
      exact hfInj hx hx' (heq.symm.trans (hyy'.trans heq'))

end Pigeonhole_Principle
