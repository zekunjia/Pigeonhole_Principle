module

public import Pigeonhole_Principle.ParameterizedWitnessRanks
public import Pigeonhole_Principle.GeneralizedPigeonhole
public import Pigeonhole_Principle.WitnessStages
public import Pigeonhole_Principle.PHPDefinitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem ModelsGPHP.exists_positive_bound (hG : ModelsGPHP n M)
    {p : ℕ} (θ : FOFormula (p + 2)) (hθ : θ.IsSigma n) (c : M) :
    ∃ d : M, 0 < d ∧ ∀ v : Fin p → M, ¬ FormulaInjection θ v d c := by
  obtain ⟨d, hd⟩ := hG θ hθ c
  exact ⟨d + 1, lt_of_le_of_lt zero_le (ExpArith.lt_add_one d),
    fun v h ↦ hd v (h.restrict (ExpArith.lt_add_one d).le)⟩

theorem sigma_parameterizedEnumeratedRank (hI : ModelsFirstOrderISigma n M)
    {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) :
    SigmaDefinable (n + 1) (fun w : Fin 6 → M ↦
      WitnessRankRelation (R (w 0)) (w 1) (w 2)
        (seqAt (w 1) (w 3) (w 4)) (w 5)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ((sigma_parameterizedWitnessRankRelation hI hR).comp
    ![(fun w : Fin 6 → M ↦ w 0), (fun w ↦ w 1), (fun w ↦ w 2),
      (fun w ↦ seqAt (w 1) (w 3) (w 4)), (fun w ↦ w 5)]
    (by
      intro i
      fin_cases i
      · exact .var 0
      · exact .var 1
      · exact .var 2
      · exact Delta0Function.seqEntry hI0 (.var 1) (.var 3) (.var 4)
      · exact .var 5)).congr (fun _ ↦ Iff.rfl)

theorem uniform_large_stage_of_gphp (hI : ModelsFirstOrderISigma n M)
    (hG : ModelsGPHP (n + 1) M) {R : M → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 3 → M ↦ R (w 0) (w 1) (w 2))) (h : M) :
    ∃ d : M, 0 < d ∧ ∀ q B A : M, A < exp2 B → d ≤ cardMask B A →
      (∀ x < B, bitM A x = 1 → ∃ z, R q x z) →
      ∃ W D : M, D < exp2 B ∧
        (∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R q x z) ∧
        h < cardMask B D := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨p, v, θ, hθ, hθiff⟩ := sigma_parameterizedEnumeratedRank hI hR
  obtain ⟨d, hd, hno⟩ := hG.exists_positive_bound (p := p + 4) θ hθ h
  refine ⟨d, hd, fun q B A hA hcard htotal ↦ ?_⟩
  have hRq := hR.specialize_family q
  obtain ⟨S, hB, hcode, hrel⟩ := WitnessSystem.exists_of_pi hRq B A hA
  have hstage (W : M) : ∃ D : M, D < exp2 B ∧
      ∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R q x z := by
    obtain ⟨D, hD⟩ := S.stage_exists hI W
    refine ⟨D, ?_, fun x hx ↦ ?_⟩
    · simpa only [hB] using hD.1
    · have H := hD.2 x (hB.symm ▸ hx)
      simpa only [hcode, hrel] using H
  by_contra hnot
  have hstages : ∀ W : M, ∃ D : M,
      (∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R q x z) ∧
        cardMask B D ≤ h := by
    intro W
    obtain ⟨D, hD, hbits⟩ := hstage W
    exact ⟨D, hbits, le_of_not_gt (fun H ↦ hnot ⟨W, D, hD, hbits, H⟩)⟩
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B A d hcard
  let f : M → M := fun x ↦ witnessRank hI hRq B A htotal (seqAt B e x)
  have hfbound : ∀ x < d, f x < h := by
    intro x hx
    exact witnessRank_lt_of_stage_bound hI hRq htotal hstages
      (hentry x hx).1 (hentry x hx).2.1
  have hfinj : Set.InjOn f {x : M | x < d} := by
    intro x hx y hy hxy
    have heq : seqAt B e x = seqAt B e y := witnessRank_injective hI hRq htotal
      ⟨(hentry x hx).1, (hentry x hx).2.1⟩
      ⟨(hentry y hy).1, (hentry y hy).2.1⟩ hxy
    rcases lt_trichotomy x y with hlt | heqxy | hgt
    · exact ((ne_of_lt (hinc x y hlt hy)) heq).elim
    · exact heqxy
    · exact ((ne_of_lt (hinc y x hgt hx)) heq.symm).elim
  let v' : Fin (p + 4) → M := Fin.append v ![q, B, A, e]
  have hev (x y : M) :
      FOHolds θ (Fin.snoc (Fin.snoc v' x) y) ↔
        WitnessRankRelation (R q) B A (seqAt B e x) y := by
    have henv : Fin.append v ![q, B, A, e, x, y] = Fin.snoc (Fin.snoc v' x) y := by
      dsimp only [v']
      rw [← Fin.append_snoc, ← Fin.append_snoc]
      congr 1
      ext i
      fin_cases i <;> simp
    simpa [henv] using
      hθiff ![q, B, A, e, x, y]
  have hiff (x y : M) (hx : x < d) :
      FOHolds θ (Fin.snoc (Fin.snoc v' x) y) ↔ y = f x := by
    rw [hev, witnessRankRelation_iff hI hRq htotal]
    exact ⟨fun H ↦ H.2.2, fun H ↦
      ⟨(hentry x hx).1, (hentry x hx).2.1, H⟩⟩
  apply hno v'
  constructor
  · intro x hx
    exact ⟨f x, hfbound x hx, (hiff x (f x) hx).mpr rfl⟩
  · intro x hx x' hx' y _hy y' _hy' hxy hx'y'
    have heq := (hiff x y hx).mp hxy
    have heq' := (hiff x' y' hx').mp hx'y'
    constructor
    · intro hxx'
      exact heq.trans ((congrArg f hxx').trans heq'.symm)
    · intro hyy'
      exact hfinj hx hx' (heq.symm.trans (hyy'.trans heq'))

end Pigeonhole_Principle
