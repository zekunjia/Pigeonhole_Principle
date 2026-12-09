module

public import Pigeonhole_Principle.OracleCounterBoundedScan
public import Pigeonhole_Principle.OracleCounterComparisonRoutines

@[expose] public section

set_option maxHeartbeats 2000000

namespace Pigeonhole_Principle.OracleCounter

open ExpArith
open OracleProgram (truthValue)

universe u

def fiveRegisters {r : ℕ} (b : ℕ) (h : b + 5 ≤ r) : Fin 5 ↪ Fin r where
  toFun := fun i ↦ ⟨b + i.val, by omega⟩
  inj' := by intro i j hij; apply Fin.ext; have hh := congrArg Fin.val hij; dsimp at hh; omega

@[simp] theorem fiveRegisters_val {r : ℕ} (b : ℕ) (h : b + 5 ≤ r) (i : Fin 5) :
    (fiveRegisters b h i).val = b + i.val := rfl

theorem below_ne_fiveRegisters {r : ℕ} (b : ℕ) (h : b + 5 ≤ r)
    (i : Fin r) (hi : i.val < b) (j : Fin 5) : i ≠ fiveRegisters b h j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [fiveRegisters_val] at hv
  omega

namespace Routine

def HasFormulaRoutine {m k : ℕ} (φ : L2Formula m k) : Prop :=
  ∃ (s : ℕ) (hs : 0 < s),
    ∀ (r b : ℕ) (hr : b + s ≤ r) (V : Fin m → Fin r),
      (∀ i, (V i).val < b) → ∃ R : Routine r,
        ∀ {M : Type u} [ExpArith M] (Z : Set M), ModelsOracleISigma 1 M Z →
          ∀ v : Fin r → M, ComputesAt Z R ⟨b, by omega⟩ v
            (truthValue (φ.Holds (fun i ↦ v (V i)) (fun _ ↦ Z)))

private theorem has_comparisonRoutine {m k : ℕ} (equality : Bool) (s t : L2Term m) :
    HasFormulaRoutine.{u} (if equality then (.eq s t : L2Formula m k) else .le s t) := by
  obtain ⟨n₁, hn₁, h₁⟩ := exists_termRoutine.{u} s
  obtain ⟨n₂, hn₂, h₂⟩ := exists_termRoutine.{u} t
  refine ⟨n₁ + n₂ + 7, by omega, ?_⟩
  intro r b hr V hV
  let a := fiveRegisters b (show b + 5 ≤ r by omega)
  obtain ⟨A, hA⟩ := h₁ r (b + 1) (by omega) V (fun i ↦ by have := hV i; omega)
  obtain ⟨B, hB⟩ := h₂ r (b + 2) (by omega) V (fun i ↦ by have := hV i; omega)
  let C := if equality then Routine.equal a else Routine.lessEqual a
  refine ⟨A.seq (B.seq C), ?_⟩
  intro M _ Z hI v
  obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
  obtain ⟨v₂, hB', hvalB, hframeB⟩ := hB Z hI v₁
  change PreservesBelow (b + 1) v v₁ at hframeA
  change PreservesBelow (b + 2) v₁ v₂ at hframeB
  have henv := hframeA.assignment V (fun i ↦ by have := hV i; omega)
  rw [henv] at hvalB
  have hleft : v₂ (a 1) = s.eval (fun i ↦ v (V i)) :=
    (hframeB (a 1) (by simp [a])).trans hvalA
  have hcompare : ∃ w : Fin r → M,
      Runs Z C v₂ w ∧
        w (a 0) = truthValue (if equality then v₂ (a 1) = v₂ (a 2) else v₂ (a 1) ≤ v₂ (a 2)) ∧
          ∀ i, i ≠ a 0 → i ≠ a 3 → i ≠ a 4 → w i = v₂ i := by
    cases equality
    · obtain ⟨w, hw, hv, _, _, hf⟩ := Runs.lessEqual hI a v₂
      exact ⟨w, hw, hv, hf⟩
    · obtain ⟨w, hw, hv, _, _, hf⟩ := Runs.equal hI a v₂
      exact ⟨w, hw, hv, hf⟩
  obtain ⟨w, hC, hval, hframe⟩ := hcompare
  refine ⟨w, hA'.seq hI (hB'.seq hI hC), ?_, ?_⟩
  · change w (a 0) = _
    rw [hval, hleft]
    change truthValue (if equality then s.eval (fun i ↦ v (V i)) = v₂ ⟨b + 2, by omega⟩
      else s.eval (fun i ↦ v (V i)) ≤ v₂ ⟨b + 2, by omega⟩) = _
    rw [hvalB]
    cases equality <;> rfl
  · change PreservesBelow b v w
    apply ((hframeA.mono (by omega)).trans (hframeB.mono (by omega))).trans
    intro i hi
    exact hframe i (below_ne_fiveRegisters b _ i hi 0)
      (below_ne_fiveRegisters b _ i hi 3) (below_ne_fiveRegisters b _ i hi 4)

private theorem has_boundedRoutine {m k : ℕ} (universal : Bool) (t : L2Term m)
    (ψ : L2Formula (m + 1) k) (hψ : ψ.IsSigma0) (hBody : HasFormulaRoutine.{u} ψ) :
    HasFormulaRoutine.{u} (if universal then ψ.bdAllLe t else ψ.bdExLe t) := by
  obtain ⟨n₁, hn₁, h₁⟩ := exists_termRoutine.{u} t
  obtain ⟨n₂, hn₂, h₂⟩ := hBody
  refine ⟨n₁ + n₂ + 7, by omega, ?_⟩
  intro r b hr V hV
  let a := fourRegisters b (show b + 4 ≤ r by omega)
  have ha0 : a 0 = (⟨b, by omega⟩ : Fin r) := by apply Fin.ext; simp [a]
  have ha3 : a 3 = (⟨b + 3, by omega⟩ : Fin r) := by apply Fin.ext; simp [a]
  let V' : Fin (m + 1) → Fin r := Fin.snoc V (a 2)
  have hV' : ∀ i, (V' i).val < b + 3 := by
    intro i
    cases i using Fin.lastCases with
    | last => simp [V', a]
    | cast i => simpa only [V', Fin.snoc_castSucc] using (show (V i).val < b + 3 by have := hV i; omega)
  obtain ⟨A, hA⟩ := h₁ r b (by omega) V hV
  obtain ⟨B, hB⟩ := h₂ r (b + 3) (by omega) V' hV'
  refine ⟨A.seq ((inc (a 0)).seq (Routine.boundedScan universal a B)), ?_⟩
  intro M _ Z hI v
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let env : Fin m → M := fun i ↦ v (V i)
  let P : M → Prop := fun x ↦ ψ.Holds (Fin.snoc env x) (fun _ ↦ Z)
  have hP : OracleDelta0Definable Z (fun w : Fin 1 → M ↦ P (w 0)) := by
    have h := OracleArithDefinable.of_formula_params (Z := Z) (polarity := true) (n := 0) (q := 1)
      (ψ.mapParams (fun _ ↦ (0 : Fin 1))) (hψ.mapParams _) env
    refine h.congr fun w ↦ ?_
    rw [OracleHolds, L2Formula.holds_mapParams]
    have henv : Fin.append env w = Fin.snoc env (w 0) := Fin.append_right_eq_snoc env w
    rw [henv]
    rfl
  obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
  change PreservesBelow b v v₁ at hframeA
  let v₂ := Function.update v₁ (a 0) (v₁ (a 0) + 1)
  have hframe₂ : PreservesBelow b v v₂ := hframeA.trans
    (PreservesBelow.update b v₁ (a 0) _ (by simp [a]))
  have hbound : v₂ (a 0) = t.eval env + 1 := by
    change Function.update v₁ (a 0) (v₁ (a 0) + 1) (a 0) = _
    rw [Function.update_self, ha0, hvalA]
  have hcheck : ∀ w : Fin r → M, PreservesBelow b v₂ w →
      ComputesAt Z B (a 3) w (truthValue (P (w (a 2)))) := by
    intro w hw
    have h := hB Z hI w
    have he : (fun i ↦ w (V' i)) = Fin.snoc env (w (a 2)) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [V']
      | cast i =>
        simp only [V', Fin.snoc_castSucc]
        exact (hframe₂.trans hw) (V i) (hV i)
    rw [ha3]
    simpa only [he, P] using h
  obtain ⟨w, hscan, hw, hframeScan⟩ := Runs.boundedScan hI universal b _ B P hP v₂ hcheck
  refine ⟨w, hA'.seq hI ((runs_inc hI0 Z (a 0) v₁).seq hI hscan), ?_,
    hframe₂.trans hframeScan⟩
  change w (a 0) = _
  rw [hw, hbound]
  apply congrArg (truthValue (M := M))
  apply propext
  cases universal <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    aggregate, L2Formula.holds_bdExLe, L2Formula.holds_bdAllLe, lt_add_one_iff, P, env]

theorem exists_formulaRoutine {m k : ℕ} (φ : L2Formula m k) (hφ : φ.IsSigma0) :
    HasFormulaRoutine.{u} φ := by
  induction hφ with
  | falsum =>
    refine ⟨1, by decide, ?_⟩
    intro r b hr V _hV
    let out : Fin r := ⟨b, by omega⟩
    refine ⟨clear out, ?_⟩
    intro M _ Z hI v
    refine ⟨Function.update v out 0, Runs.clear hI out v, ?_,
      PreservesBelow.update b v out 0 le_rfl⟩
    change Function.update v out 0 out = truthValue False
    simp [truthValue]
  | eq s t => exact has_comparisonRoutine true s t
  | le s t => exact has_comparisonRoutine false s t
  | mem j t =>
    obtain ⟨s, hs, ht⟩ := exists_termRoutine.{u} t
    refine ⟨s, hs, ?_⟩
    intro r b hr V hV
    let out : Fin r := ⟨b, by omega⟩
    obtain ⟨A, hA⟩ := ht r b hr V hV
    refine ⟨A.seq (oracleBit out), ?_⟩
    intro M _ Z hI v
    obtain ⟨w, hrun, hw, hframe⟩ := hA Z hI v
    refine ⟨Function.update w out (truthValue (w out ∈ Z)),
      hrun.seq hI (Runs.oracleBit hI out w), ?_,
      hframe.trans (PreservesBelow.update b w out _ le_rfl)⟩
    change Function.update w out (truthValue (w out ∈ Z)) out =
      truthValue (t.eval (fun i ↦ v (V i)) ∈ Z)
    rw [Function.update_self, hw]
  | imp _ _ ihφ ihψ =>
    obtain ⟨s, hs, hφ⟩ := ihφ
    obtain ⟨s', hs', hψ⟩ := ihψ
    refine ⟨s + s' + 3, by omega, ?_⟩
    intro r b hr V hV
    let out : Fin r := ⟨b, by omega⟩
    let out' : Fin r := ⟨b + 1, by omega⟩
    obtain ⟨A, hA⟩ := hφ r b (by omega) V hV
    obtain ⟨B, hB⟩ := hψ r (b + 1) (by omega) V (fun i ↦ by have := hV i; omega)
    refine ⟨A.seq (B.seq (impliesBit out out')), ?_⟩
    intro M _ Z hI v
    obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
    obtain ⟨v₂, hB', hvalB, hframeB⟩ := hB Z hI v₁
    change PreservesBelow b v v₁ at hframeA
    change PreservesBelow (b + 1) v₁ v₂ at hframeB
    rw [hframeA.assignment V hV] at hvalB
    have hleft := (hframeB out (by dsimp [out]; omega)).trans hvalA
    refine ⟨Function.update v₂ out (truthValue (v₂ out = 0 ∨ v₂ out' ≠ 0)),
      hA'.seq hI (hB'.seq hI (Runs.impliesBit hI out out' v₂)), ?_,
      (hframeA.trans (hframeB.mono (by omega))).trans
        (PreservesBelow.update b v₂ out _ le_rfl)⟩
    rw [Function.update_self, hleft, hvalB]
    apply congrArg (truthValue (M := M))
    apply propext
    simp only [Ne, OracleProgram.truthValue_eq_zero, not_not, L2Formula.holds_imp]
    tauto
  | @bdAllLe m k t ψ hψ ih => exact has_boundedRoutine true t ψ hψ ih
  | @bdExLe m k t ψ hψ ih => exact has_boundedRoutine false t ψ hψ ih

end Routine

end Pigeonhole_Principle.OracleCounter
