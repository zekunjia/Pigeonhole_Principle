module

public import Pigeonhole_Principle.OracleCounterPredicateCompiler
public import Pigeonhole_Principle.OracleCounterPredicateSearch

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

def sixRegisters {r : ℕ} (h : 6 ≤ r) : Fin 6 ↪ Fin r where
  toFun := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  inj' := by intro i j hij; apply Fin.ext; exact congrArg (fun k : Fin r ↦ k.val) hij

@[simp] theorem sixRegisters_val {r : ℕ} (h : 6 ≤ r) (i : Fin 6) :
    (sixRegisters h i).val = i.val := rfl

namespace Routine

noncomputable def pairedWitnessPredicate (P : UniformOraclePredicate.{u} 4) :
    UniformOraclePredicate.{u} 3 :=
  P.comp ![.var 0, .var 1, (UniformBoundedFunction.var 2).unpairLeft,
    (UniformBoundedFunction.var 2).unpairRight]

@[simp] theorem eval_pairedWitnessPredicate {M : Type u} [ExpArith M]
    (P : UniformOraclePredicate.{u} 4) (Z : Set M) (v : Fin 3 → M) :
    (pairedWitnessPredicate P).eval Z v ↔
      P.eval Z ![v 0, v 1, mUnpair1 (v 2), mUnpair2 (v 2)] := by
  simp only [pairedWitnessPredicate, UniformOraclePredicate.eval_comp]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> simp

noncomputable def firstCoordinatePredicate : UniformOraclePredicate.{u} 2 :=
  .arithmetic (.eq (.var 1) ((UniformBoundedFunction.var 0).unpairLeft))

@[simp] theorem eval_firstCoordinatePredicate {M : Type u} [ExpArith M]
    (Z : Set M) (v : Fin 2 → M) :
    firstCoordinatePredicate.eval Z v ↔ v 1 = mUnpair1 (v 0) := by
  simp [firstCoordinatePredicate]

@[reducible] def sigmaRoutine {r : ℕ} (a : Fin 6 ↪ Fin r) (B C : Routine r) : Routine r :=
  (search (a 2) (a 3) B).seq
    ((search (a 3) (a 4) C).seq (copy (a 3) (a 0) (a 5)))

def ComputesRegister {M : Type*} [ExpArith M] {r : ℕ}
    (Z : Set M) (R : Routine r) (out : Fin r) (v : Fin r → M) (y : M) : Prop :=
  ∃ w : Fin r → M, Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩ ∧ w out = y

section Correctness

variable {M : Type u} [ExpArith M] {Z : Set M} {r : ℕ}
  (hI : ModelsOracleISigma 1 M Z) (hr : 6 ≤ r)
  (P : UniformOraclePredicate.{u} 4) (B C : Routine r)

variable
  (hB : ∀ w : Fin r → M, ComputesAt Z B ((sixRegisters hr) 3) w
    (OracleProgram.truthValue ((pairedWitnessPredicate P).eval Z ![w ((sixRegisters hr) 1), w ((sixRegisters hr) 0), w ((sixRegisters hr) 2)])))
  (hC : ∀ w : Fin r → M, ComputesAt Z C ((sixRegisters hr) 4) w
    (OracleProgram.truthValue (w ((sixRegisters hr) 3) = mUnpair1 (w ((sixRegisters hr) 2)))))
  (v : Fin r → M) (hv : v ((sixRegisters hr) 2) = 0)

include hI hB hC hv

theorem sigmaRoutine_correct :
    (∀ w : Fin r → M, Reaches Z (sigmaRoutine (sixRegisters hr) B C).program
      ⟨(sigmaRoutine (sixRegisters hr) B C).entry, v⟩ ⟨0, w⟩ →
        ∃ t : M, P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), w ((sixRegisters hr) 0), t]) ∧
    ((∃ y t : M, P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), y, t]) →
      ∃ w : Fin r → M, Runs Z (sigmaRoutine (sixRegisters hr) B C) v w) ∧
    ((∀ y t : M, ¬ P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), y, t]) →
      ActivePrefixes Z (sigmaRoutine (sixRegisters hr) B C) v) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let A : M → Prop := fun z ↦ P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), mUnpair1 z, mUnpair2 z]
  have hAd : OracleDelta0Definable Z (fun w : Fin 1 → M ↦ A (w 0)) := by
    have h := ((pairedWitnessPredicate P).definable hI0 Z).comp
      ![fun _ : Fin 1 → M ↦ v ((sixRegisters hr) 1), fun _ ↦ v ((sixRegisters hr) 0), fun w ↦ w 0]
      (by intro i; fin_cases i; exact .const _; exact .const _; exact .var 0)
    exact h.congr (fun w ↦ by simp [A])
  have hcheck : ∀ w : Fin r → M, PreservesBelow ((sixRegisters hr) 2).val v w →
      ComputesAt Z B ((sixRegisters hr) 3) w (OracleProgram.truthValue (A (w ((sixRegisters hr) 2)))) := by
    intro w hw
    have h0 := hw ((sixRegisters hr) 0) (by simp)
    have h1 := hw ((sixRegisters hr) 1) (by simp)
    have heq : (pairedWitnessPredicate P).eval Z
        ![w ((sixRegisters hr) 1), w ((sixRegisters hr) 0), w ((sixRegisters hr) 2)] =
        A (w ((sixRegisters hr) 2)) := by
      apply propext
      rw [eval_pairedWitnessPredicate]
      change P.eval Z ![w ((sixRegisters hr) 1), w ((sixRegisters hr) 0),
        mUnpair1 (w ((sixRegisters hr) 2)), mUnpair2 (w ((sixRegisters hr) 2))] ↔ _
      rw [h0, h1]
    simpa only [heq] using hB w
  have hfinish (hex : ∃ j, A j) :
      ∃ w : Fin r → M, Runs Z (sigmaRoutine (sixRegisters hr) B C) v w ∧
        ∃ t : M, P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), w ((sixRegisters hr) 0), t] := by
    obtain ⟨z, w₁, hz, _, h₁, hcand, hflag, _⟩ :=
      search_complete hI ((sixRegisters hr) 2) ((sixRegisters hr) 3) (by simp) B v hv hAd hcheck hex
    have hEd : OracleDelta0Definable Z (fun w : Fin 1 → M ↦ w 0 = mUnpair1 z) :=
      .of_delta0 ((Delta0Function.var 0).eq (.const (mUnpair1 z)))
    have hcheck₂ : ∀ w : Fin r → M, PreservesBelow ((sixRegisters hr) 3).val w₁ w →
        ComputesAt Z C ((sixRegisters hr) 4) w (OracleProgram.truthValue (w ((sixRegisters hr) 3) = mUnpair1 z)) := by
      intro w hw
      have h2 : w ((sixRegisters hr) 2) = z := (hw ((sixRegisters hr) 2) (by simp)).trans hcand
      simpa only [h2] using hC w
    obtain ⟨y, w₂, hy, _, h₂, hyreg, _, _⟩ :=
      search_complete hI ((sixRegisters hr) 3) ((sixRegisters hr) 4) (by simp) C w₁ hflag
        (A := fun y ↦ y = mUnpair1 z) hEd hcheck₂ ⟨mUnpair1 z, rfl⟩
    have hcopy := Runs.copy hI ((sixRegisters hr) 3) ((sixRegisters hr) 0) ((sixRegisters hr) 5)
      ((sixRegisters hr).injective.ne (by decide)) ((sixRegisters hr).injective.ne (by decide))
      ((sixRegisters hr).injective.ne (by decide)) w₂
    let w := Function.update (Function.update w₂ ((sixRegisters hr) 0) (w₂ ((sixRegisters hr) 3))) ((sixRegisters hr) 5) 0
    refine ⟨w, h₁.seq hI (h₂.seq hI hcopy), mUnpair2 z, ?_⟩
    have hout : w ((sixRegisters hr) 0) = mUnpair1 z := by
      have h05 : (sixRegisters hr) 0 ≠ (sixRegisters hr) 5 := (sixRegisters hr).injective.ne (by decide)
      simpa only [w, Function.update_of_ne h05,
        Function.update_self, hyreg] using hy
    simpa only [hout] using hz
  have hdiv (hnone : ∀ j, ¬ A j) : ActivePrefixes Z (sigmaRoutine (sixRegisters hr) B C) v := by
    have h := search_activePrefixes_of_none hI ((sixRegisters hr) 2) ((sixRegisters hr) 3) (by simp) B v hv hcheck hnone
    exact h.seq_left hI ((search ((sixRegisters hr) 3) ((sixRegisters hr) 4) C).seq (copy ((sixRegisters hr) 3) ((sixRegisters hr) 0) ((sixRegisters hr) 5)))
  have hex_of_matrix (hex : ∃ y t : M, P.eval Z ![v ((sixRegisters hr) 1), v ((sixRegisters hr) 0), y, t]) : ∃ j, A j := by
    obtain ⟨y, t, ht⟩ := hex
    refine ⟨mPair y t, ?_⟩
    simpa only [A, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ht
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hex : ∃ j, A j := by
      by_contra hn
      exact (hdiv (not_exists.mp hn)).not_halts hI0 w hw
    obtain ⟨w', hw', ht⟩ := hfinish hex
    have heq := hw.halted_unique hI0 hw'.reaches rfl rfl
    have hregs : w = w' := congrArg Configuration.registers heq
    simpa only [hregs] using ht
  · intro hex
    obtain ⟨w, hw, _⟩ := hfinish (hex_of_matrix hex)
    exact ⟨w, hw⟩
  · intro hnone
    exact hdiv (fun z ↦ hnone (mUnpair1 z) (mUnpair2 z))

end Correctness

theorem exists_sigma_choiceRoutine (P : UniformOraclePredicate.{u} 4) :
    ∃ (r : ℕ) (hr : 6 ≤ r) (R : Routine r),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (v : Fin r → M), v (sixRegisters hr 2) = 0 →
        (∀ w : Fin r → M, Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩ →
          ∃ t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0),
            w (sixRegisters hr 0), t]) ∧
        ((∃ y t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t]) →
          ∃ w : Fin r → M, Runs Z R v w) ∧
        ((∀ y t : M, ¬ P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t]) →
          ActivePrefixes Z R v) := by
  obtain ⟨s, hs, hB⟩ := exists_predicateRoutine (pairedWitnessPredicate P)
  obtain ⟨t, ht, hC⟩ := exists_predicateRoutine firstCoordinatePredicate.{u}
  let r := s + t + 6
  have hr : 6 ≤ r := by omega
  let a := sixRegisters hr
  obtain ⟨B, hB⟩ := hB r 3 (by omega) ![a 1, a 0, a 2]
    (by intro i; fin_cases i <;> simp [a])
  obtain ⟨C, hC⟩ := hC r 4 (by omega) ![a 2, a 3]
    (by intro i; fin_cases i <;> simp [a])
  refine ⟨r, hr, sigmaRoutine a B C, ?_⟩
  intro M _ Z hI v hv
  apply sigmaRoutine_correct hI hr P B C ?_ ?_ v hv
  · intro w
    have hV : (fun i : Fin 3 ↦ w (![a 1, a 0, a 2] i)) =
        ![w (a 1), w (a 0), w (a 2)] := by
      funext i
      fin_cases i <;> rfl
    have h := hB Z hI w
    rw [hV] at h
    change ComputesAt Z B (a 3) w _ at h
    exact h
  · intro w
    have h := hC Z hI w
    simp only [eval_firstCoordinatePredicate] at h
    change ComputesAt Z C (a 4) w (OracleProgram.truthValue (w (a 3) = mUnpair1 (w (a 2)))) at h
    exact h

theorem exists_sigma_graphRoutine (P : UniformOraclePredicate.{u} 4) :
    ∃ (r : ℕ) (hr : 6 ≤ r) (R : Routine r),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (v : Fin r → M), v (sixRegisters hr 2) = 0 →
        (∀ y y' t t' : M,
          P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t] →
          P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y', t'] → y = y') →
        ∀ y : M, ComputesRegister Z R (sixRegisters hr 0) v y ↔
          ∃ t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t] := by
  obtain ⟨r, hr, R, hR⟩ := exists_sigma_choiceRoutine P
  refine ⟨r, hr, R, ?_⟩
  intro M _ Z hI v hv hfun y
  obtain ⟨hsound, hcomplete, _⟩ := hR Z hI v hv
  constructor
  · rintro ⟨w, hw, hout⟩
    simpa only [hout] using hsound w hw
  · rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := hcomplete ⟨y, t, ht⟩
    obtain ⟨t', ht'⟩ := hsound w hw.reaches
    exact ⟨w, hw.reaches, hfun _ _ _ _ ht' ht⟩

theorem exists_sigma_choiceRoutine_succ (P : UniformOraclePredicate.{u} 4) :
    ∃ (r : ℕ) (hr : 6 ≤ r + 1) (R : Routine (r + 1)),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (v : Fin (r + 1) → M), v (sixRegisters hr 2) = 0 →
        (∀ w : Fin (r + 1) → M, Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩ →
          ∃ t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0),
            w (sixRegisters hr 0), t]) ∧
        ((∃ y t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t]) →
          ∃ w : Fin (r + 1) → M, Runs Z R v w) ∧
        ((∀ y t : M, ¬ P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t]) →
          ActivePrefixes Z R v) := by
  obtain ⟨r, hr, R, hR⟩ := exists_sigma_choiceRoutine P
  cases r with
  | zero => omega
  | succ r => exact ⟨r, hr, R, hR⟩

theorem exists_sigma_graphRoutine_succ (P : UniformOraclePredicate.{u} 4) :
    ∃ (r : ℕ) (hr : 6 ≤ r + 1) (R : Routine (r + 1)),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (v : Fin (r + 1) → M), v (sixRegisters hr 2) = 0 →
        (∀ y y' t t' : M,
          P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t] →
          P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y', t'] → y = y') →
        ∀ y : M, ComputesRegister Z R (sixRegisters hr 0) v y ↔
          ∃ t : M, P.eval Z ![v (sixRegisters hr 1), v (sixRegisters hr 0), y, t] := by
  obtain ⟨r, hr, R, hR⟩ := exists_sigma_graphRoutine P
  cases r with
  | zero => omega
  | succ r => exact ⟨r, hr, R, hR⟩

end Routine

end Pigeonhole_Principle.OracleCounter
