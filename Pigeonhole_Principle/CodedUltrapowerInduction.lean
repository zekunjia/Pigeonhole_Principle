module

public import Pigeonhole_Principle.CodedUltrapowerBoundedLos

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace ArithDefinable

theorem exists_rectangle_truth {polarity : Bool} {n : ℕ} {P : (Fin 2 → M) → Prop}
    (hP : ArithDefinable polarity n P) (hI : ModelsFirstOrderISigma n M)
    (a B : M) :
    ∃ Q : (Fin 2 → M) → Prop, Delta0Definable Q ∧
      ∀ i < a, ∀ y < B, Q ![i, y] ↔ P ![i, y] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let W := a + B + 1
  have haW : a ≤ W := le_trans le_self_add (ExpArith.lt_add_one (a + B)).le
  have hBW : B ≤ W := le_trans le_add_self (ExpArith.lt_add_one (a + B)).le
  have hdecode : ArithDefinable polarity n (fun w : Fin 1 → M ↦
      P (tupleDecode W (w 0))) :=
    hP.comp (fun j : Fin 2 ↦ fun w : Fin 1 → M ↦ tupleDecode W (w 0) j)
      (fun j ↦ Delta0Function.tupleDecode hI0 (.const W) (.var 0) j)
  obtain ⟨A, _, hA⟩ := hdecode.exists_bitmask hI (exp2 (W * (2 : M)))
  refine ⟨(fun w ↦ bitM A (tupleCode W w) = 1),
    (Delta0Function.bit hI0 (.const A)
      (termDefinable_tupleCode W 2).delta0Function).eq (.const 1), ?_⟩
  intro i hi y hy
  have hv : ∀ j : Fin 2, ![i, y] j < exp2 W := by
    intro j
    fin_cases j
    · exact lt_trans (lt_of_lt_of_le hi haW) (lt_exp2 W)
    · exact lt_trans (lt_of_lt_of_le hy hBW) (lt_exp2 W)
  have he := hA (tupleCode W ![i, y]) (tupleCode_lt hI0 W ![i, y] hv)
  simpa only [Matrix.cons_val_zero, tupleDecode_tupleCode hI0 W ![i, y] hv] using he

end ArithDefinable

namespace Delta0Definable

theorem exists_step_failure_below {P : (Fin 1 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅)
    (h0 : P ![0]) {x : M} (hx : ¬ P ![x]) :
    ∃ y < x, P ![y] ∧ ¬ P ![y + 1] := by
  obtain ⟨z, hz, hmin⟩ := hP.not.exists_least hI0 ⟨x, hx⟩
  have hzx : z ≤ x := by
    by_contra h
    exact hmin x (not_le.mp h) hx
  have hz0 : 0 < z := by
    by_contra h
    have he : z = 0 := le_antisymm (not_lt.mp h) zero_le
    exact hz (he ▸ h0)
  have h1z : 1 ≤ z := by simpa using ExpArith.add_one_le_iff.mpr hz0
  let y := subM z 1
  have hyz : y + 1 = z := subM_add_cancel h1z
  have hylt : y < z := hyz ▸ ExpArith.lt_add_one y
  exact ⟨y, lt_of_lt_of_le hylt hzx, not_not.mp (hmin y hylt), hyz.symm ▸ hz⟩

end Delta0Definable

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a}) (hI0 : ModelsISigma 0 M ∅)

theorem modelsFirstOrderISigma_of_los {n : ℕ} (hM : ModelsFirstOrderISigma n M)
    (hlos : ∀ {m : ℕ} {φ : FOFormula m}, φ.IsSigma n → HasLos a U hI0 φ) :
    ModelsFirstOrderISigma n (Carrier a U hI0) := by
  intro m φ hφ v h0 hstep x
  classical
  choose f hf hfv using fun j ↦ exists_definable_representative a U hI0 (v j)
  have hv : (fun j ↦ ofDefinable a U hI0 (hf j)) = v := funext hfv
  subst v
  obtain ⟨g, hg, rfl⟩ := exists_definable_representative a U hI0 x
  by_contra hnot
  have hi : HasLos a U hI0 φ := hlos hφ
  have he0 : ∀ᶠ i in (U : Filter {i : M // i < a}),
      FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) 0) :=
    (hasLos_snoc a U hI0 hi f hf (.const 0)).mp h0
  have hen : ∀ᶠ i in (U : Filter {i : M // i < a}),
      ¬ FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) (g ![i.1])) :=
    (Ultrafilter.eventually_not (f := U)).mpr
      (fun he ↦ hnot ((hasLos_snoc a U hI0 hi f hf hg).mpr he))
  obtain ⟨K, d, _, hd⟩ := hg.exists_interval_code hI0 a
  have hgb (i : M) (hi : i < a) : g ![i] < exp2 K := by
    rw [← hd i hi]
    exact seqAt_lt hI0 K d i
  let fs : Fin (m + 1) → (Fin 2 → M) → M :=
    Fin.snoc (fun j w ↦ f j ![w 0]) (fun w ↦ w 1)
  have hfs : ∀ j, Delta0Function (fs j) :=
    Delta0Function.snocFamily (fun j ↦ (hf j).onVar 0) (.var 1)
  have hp : SigmaDefinable n (fun w : Fin 2 → M ↦
      FOHolds φ (Fin.snoc (fun j ↦ f j ![w 0]) (w 1))) := by
    refine ((SigmaDefinable.of_formula φ hφ).comp fs hfs).congr fun w ↦ ?_
    have he : (fun j ↦ fs j w) = Fin.snoc (fun j ↦ f j ![w 0]) (w 1) := by
      ext j
      cases j using Fin.lastCases <;> simp [fs]
    rw [he]
  obtain ⟨Q, hQ, hQiff⟩ := hp.exists_rectangle_truth hM a (exp2 K + 1)
  have hQnext : Delta0Definable (fun w : Fin 2 → M ↦ Q ![w 0, w 1 + 1]) :=
    (hQ.comp ![(fun w ↦ w 0), (fun w ↦ w 1 + 1)]
      (by intro j; fin_cases j; exact .var 0; exact (Delta0Function.var 1).add (.const 1))).congr
        (fun w ↦ by
          apply iff_of_eq
          congr 1
          ext j
          fin_cases j <;> rfl)
  obtain ⟨c, _, hc⟩ := (hQ.and hQnext.not).exists_partial_bounded_witnesses hI0 a K
  let r : (Fin 1 → M) → M := fun w ↦ seqAt K c (w 0)
  have hr : Delta0Function r := Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
  have hers : ∀ᶠ i in (U : Filter {i : M // i < a}),
      FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) (r ![i.1])) ∧
        ¬ FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) (r ![i.1] + 1)) := by
    refine (he0.and hen).mono fun i ⟨hi0, hin⟩ ↦ ?_
    have hQrow : Delta0Definable (fun w : Fin 1 → M ↦ Q ![i.1, w 0]) :=
      (hQ.comp ![(fun _ ↦ i.1), (fun w ↦ w 0)]
        (by intro j; fin_cases j; exact .const i.1; exact .var 0)).congr (fun w ↦ by
          apply iff_of_eq
          congr 1
          ext j
          fin_cases j <;> rfl)
    have hb0 : (0 : M) < exp2 K + 1 := lt_of_lt_of_le (exp2_pos K) le_self_add
    have hbG : g ![i.1] < exp2 K + 1 := lt_trans (hgb i.1 i.2) (ExpArith.lt_add_one _)
    obtain ⟨y, hy, hQy, hQys⟩ := hQrow.exists_step_failure_below hI0
      ((hQiff i.1 i.2 0 hb0).mpr hi0)
      (fun h ↦ hin ((hQiff i.1 i.2 (g ![i.1]) hbG).mp h))
    have hs := hc i.1 i.2 ⟨y, lt_trans hy (hgb i.1 i.2), hQy, hQys⟩
    have hbr : r ![i.1] < exp2 K := seqAt_lt hI0 K c i.1
    have hbrs : r ![i.1] + 1 < exp2 K + 1 := add_lt_add_of_lt_of_le hbr le_rfl
    exact ⟨(hQiff i.1 i.2 _ (lt_trans hbr (ExpArith.lt_add_one _))).mp hs.1,
      fun h ↦ hs.2 ((hQiff i.1 i.2 _ hbrs).mpr h)⟩
  have hpR := (hasLos_snoc a U hI0 hi f hf hr).mpr (hers.mono fun _ h ↦ h.1)
  have hpS := hstep (ofDefinable a U hI0 hr) hpR
  have headd : ofDefinable a U hI0 (hr.add (.const 1)) =
      ofDefinable a U hI0 hr + 1 := rfl
  rw [← headd] at hpS
  have heS := (hasLos_snoc a U hI0 hi f hf (hr.add (.const 1))).mp hpS
  obtain ⟨i, hiY, hiN⟩ := (heS.and (hers.mono fun _ h ↦ h.2)).exists
  exact hiN hiY

theorem modelsISigma_zero : ModelsISigma 0 (Carrier a U hI0) ∅ :=
  (modelsFirstOrderISigma_iff 0 _).mp
    (modelsFirstOrderISigma_of_los a U hI0
      ((modelsFirstOrderISigma_iff 0 M).mpr hI0)
      (fun hφ ↦ hasLos_delta0 a U hI0 hφ))

end CodedUltrapower

end Pigeonhole_Principle
