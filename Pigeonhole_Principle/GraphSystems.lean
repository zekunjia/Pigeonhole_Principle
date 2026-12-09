module

public import Pigeonhole_Principle.GraphSystemStage

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

omit [ExpArith M] in
theorem append_three {p : ℕ} (v : Fin p → M) (x y z : M) :
    Fin.append v ![x, y, z] = Fin.snoc (Fin.snoc (Fin.snoc v x) y) z := by
  have ht : ![x, y, z] = Fin.snoc ![x, y] z := by
    ext i
    fin_cases i <;> rfl
  rw [ht, Fin.append_snoc, append_two]

theorem exists_graphSystem_of_formulaInjection {n p : ℕ}
    (hI0 : ModelsISigma 0 M ∅) (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (a b : M) (hinj : FormulaInjection θ v a b) :
    ∃ S : WitnessSystem n M,
      S.bound = a ∧ cardMask S.bound S.code = a ∧ S.Total ∧
      (∀ x, S.Mem x → ∀ z, S.Rel x z → mUnpair1 z < b) ∧
      (∀ x, S.Mem x → ∀ x', S.Mem x' → ∀ z z',
        S.Rel x z → S.Rel x' z' → mUnpair1 z = mUnpair1 z' → x = x') := by
  obtain ⟨η, hη, hηiff⟩ := exists_single_ex_of_sigma_succ hI0 hθ
  let R : M → M → Prop := fun x z ↦
    mUnpair1 z < b ∧
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) (mUnpair2 z))
  have hηPi : PiDefinable n (fun w : Fin 3 → M ↦
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    refine (PiDefinable.of_formula_params (p := p) (q := 3) η hη v).congr fun w ↦ ?_
    have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw, append_three]
    rfl
  have hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)) := by
    have hcomp := hηPi.comp
      ![fun w : Fin 2 → M ↦ w 0, fun w ↦ mUnpair1 (w 1), fun w ↦ mUnpair2 (w 1)]
      (by intro i; fin_cases i
          · exact Delta0Function.var 0
          · exact Delta0Function.unpairLeft hI0 (.var 1)
          · exact Delta0Function.unpairRight hI0 (.var 1))
    exact (hcomp.and_delta0 ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.const b))).congr
      (fun _ ↦ and_comm)
  obtain ⟨A, hA, hcard, hfull⟩ := exists_full_mask hI0 a
  obtain ⟨S, hSB, hSA, hSR⟩ := WitnessSystem.exists_of_pi hR a A hA
  have hSX (x : M) (hx : S.Mem x) : x < a := hSB ▸ hx.1
  have hSgraph (x z : M) (hxz : S.Rel x z) :
      mUnpair1 z < b ∧ FOHolds θ (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) := by
    obtain ⟨hz, hηz⟩ := (hSR x z).mp hxz
    exact ⟨hz, (hηiff (Fin.snoc (Fin.snoc v x) (mUnpair1 z))
      (emptySetAssignment M)).mpr ⟨mUnpair2 z, hηz⟩⟩
  refine ⟨S, hSB, ?_, ?_, ?_, ?_⟩
  · rw [hSB, hSA]
    exact hcard
  · intro x hx
    obtain ⟨y, hy, hθxy⟩ := hinj.1 x (hSX x hx)
    obtain ⟨w, hw⟩ := (hηiff (Fin.snoc (Fin.snoc v x) y) (emptySetAssignment M)).mp hθxy
    refine ⟨mPair y w, (hSR x _).mpr ?_⟩
    simpa only [R, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hy hw
  · intro x _hx z hz
    exact (hSgraph x z hz).1
  · intro x hx x' hx' z z' hz hz' heq
    have hg := hSgraph x z hz
    have hg' := hSgraph x' z' hz'
    exact (hinj.2 x (hSX x hx) x' (hSX x' hx') (mUnpair1 z) hg.1
      (mUnpair1 z') hg'.1 hg.2 hg'.2).mpr heq

end Pigeonhole_Principle
