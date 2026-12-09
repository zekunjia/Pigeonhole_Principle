module

public import Pigeonhole_Principle.OracleCounterBooleanRoutines
public import Pigeonhole_Principle.OracleCounterTermCompiler

@[expose] public section

set_option maxHeartbeats 1500000

namespace Pigeonhole_Principle.OracleCounter

open ExpArith
open OracleProgram (truthValue)

variable {M : Type*} [ExpArith M]

def aggregate (universal : Bool) (P : M → Prop) (N : M) : Prop :=
  match universal with
  | true => ∀ x < N, P x
  | false => ∃ x < N, P x

def combine (universal : Bool) (P Q : Prop) : Prop :=
  match universal with | true => P ∧ Q | false => P ∨ Q

def initialFlagValue (universal : Bool) : M := match universal with | true => 1 | false => 0

theorem aggregate_successor (universal : Bool) (P : M → Prop) (j : M) :
    aggregate universal P (j + 1) ↔ combine universal (aggregate universal P j) (P j) := by
  cases universal
  · exact exists_lt_successor j
  · exact forall_lt_successor j

theorem aggregate_zero (universal : Bool) (P : M → Prop) :
    truthValue (aggregate universal P 0) = initialFlagValue (M := M) universal := by
  cases universal
  · exact (OracleProgram.truthValue_eq_zero _).mpr not_exists_lt_zero
  · exact (OracleProgram.truthValue_eq_one _).mpr forall_lt_zero

theorem aggregate_definable {Z : Set M} (universal : Bool) {P : M → Prop}
    (hP : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ P (v 0))) :
    OracleDelta0Definable Z (fun v : Fin 1 → M ↦ aggregate universal P (v 0)) := by
  have hb := hP.reindex (fun _ : Fin 1 ↦ (1 : Fin 2))
  cases universal
  · exact (hb.bounded_ex (TermDefinable.var 0)).congr (fun _ ↦ Iff.rfl)
  · exact (hb.bounded_all (TermDefinable.var 0)).congr (fun _ ↦ Iff.rfl)

variable {r n : ℕ}

def scanInvariant (universal : Bool) (P : M → Prop) (N : M) (b : ℕ)
    (a : Fin 4 ↪ Fin r) (q : Fin (n + 1)) (v : Fin r → M) (w : Fin 2 → M) : Prop :=
  w 1 = encode (⟨q, registers (w 1)⟩ : Configuration r n M) ∧
    subM N (w 0) = registers (w 1) (a 0) ∧
    truthValue (aggregate universal P (w 0)) = registers (w 1) (a 1) ∧
    w 0 = registers (w 1) (a 2) ∧ PreservesBelow b v (registers (w 1))

theorem scanInvariant_definable {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    (universal : Bool) {P : M → Prop}
    (hP : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ P (v 0)))
    (N : M) (b : ℕ) (a : Fin 4 ↪ Fin r) (q : Fin (n + 1)) (v : Fin r → M) :
    OracleDelta0Definable Z (scanInvariant universal P N b a q v) := by
  have hreg (i : Fin r) : Delta0Function (fun w : Fin 2 → M ↦ registers (w 1) i) := by
    have h := ((Syntax.registers (r := r) (UniformBoundedFunction.var (1 : Fin 2))) i).delta0 hI0
    exact h.congr (fun _ ↦ by simp)
  have hcfg : Delta0Function (fun w : Fin 2 → M ↦
      encode (⟨q, registers (w 1)⟩ : Configuration r n M)) := by
    have h := (Syntax.configuration q (Syntax.registers (r := r) (UniformBoundedFunction.var (1 : Fin 2)))).delta0 hI0
    exact h.congr (fun _ ↦ by simp)
  have hsub : Delta0Function (fun w : Fin 2 → M ↦ subM N (w 0)) :=
    ((UniformBoundedFunction.subM (.var 0) (.var 1)).delta0 hI0).comp
      ![fun _ : Fin 2 → M ↦ N, fun w ↦ w 0]
      (by intro i; fin_cases i
          · exact .const N
          · exact .var 0)
  have hflag : OracleDelta0Definable Z (fun w : Fin 2 → M ↦
      truthValue (aggregate universal P (w 0)) = registers (w 1) (a 1)) := by
    have h := (aggregate_definable universal hP).truthValue_graph.comp
      ![fun w : Fin 2 → M ↦ w 0, fun w ↦ registers (w 1) (a 1)]
      (by intro i; fin_cases i
          · exact .var 0
          · exact hreg (a 1))
    exact h.congr (fun _ ↦ Iff.rfl)
  have hframe : OracleDelta0Definable Z (fun w : Fin 2 → M ↦
      PreservesBelow b v (registers (w 1))) := by
    apply OracleDelta0Definable.fin_all
    intro i
    by_cases hi : i.val < b
    · exact (OracleDelta0Definable.of_delta0 ((hreg i).eq (.const (v i)))).congr
        (fun _ ↦ by simp [hi])
    · exact OracleDelta0Definable.truth.congr (fun _ ↦ by simp [hi])
  exact (OracleDelta0Definable.of_delta0 ((Delta0Function.var 1).eq hcfg)).and
    ((OracleDelta0Definable.of_delta0 (hsub.eq (hreg (a 0)))).and
      (hflag.and ((OracleDelta0Definable.of_delta0 ((Delta0Function.var 0).eq (hreg (a 2)))).and hframe)))

namespace Routine

@[reducible] def initializeFlag (universal : Bool) (i : Fin r) : Routine r :=
  match universal with | true => setOne i | false => clear i

@[reducible] def accumulateFlag (universal : Bool) (flag result : Fin r) : Routine r :=
  match universal with | true => andFlag flag result | false => orFlag flag result

@[reducible] def scanBody (universal : Bool) (a : Fin 4 ↪ Fin r) (B : Routine r) : Routine r :=
  B.seq ((accumulateFlag universal (a 1) (a 3)).seq (inc (a 2)))

@[reducible] def boundedScan (universal : Bool) (a : Fin 4 ↪ Fin r) (B : Routine r) : Routine r :=
  ((initializeFlag universal (a 1)).seq
    ((clear (a 2)).seq («while» (a 0) (scanBody universal a B)))).seq (move (a 1) (a 0))

variable {Z : Set M}

theorem Runs.initializeFlag (hI : ModelsOracleISigma 1 M Z) (universal : Bool)
    (i : Fin r) (v : Fin r → M) :
    Runs Z (initializeFlag universal i) v (Function.update v i (initialFlagValue universal)) := by
  cases universal
  · exact Runs.clear hI i v
  · exact Runs.setOne hI i v

theorem Runs.accumulateFlag (hI : ModelsOracleISigma 1 M Z) (universal : Bool)
    (flag result : Fin r) (v : Fin r → M) (P Q : Prop)
    (hP : v flag = truthValue P) (hQ : v result = truthValue Q) :
    Runs Z (accumulateFlag universal flag result) v
      (Function.update v flag (truthValue (combine universal P Q))) := by
  cases universal
  · exact Runs.orFlag hI flag result v P Q hP hQ
  · exact Runs.andFlag hI flag result v P Q hP hQ

theorem Runs.boundedScan (hI : ModelsOracleISigma 1 M Z) (universal : Bool)
    (b : ℕ) (hb : b + 4 ≤ r) (B : Routine r) (P : M → Prop)
    (hP : OracleDelta0Definable Z (fun w : Fin 1 → M ↦ P (w 0)))
    (v : Fin r → M)
    (hB : ∀ w : Fin r → M, PreservesBelow b v w →
      ComputesAt Z B (fourRegisters b hb 3) w (truthValue (P (w (fourRegisters b hb 2))))) :
    ComputesAt Z (boundedScan universal (fourRegisters b hb) B)
      (fourRegisters b hb 0) v (truthValue (aggregate universal P (v (fourRegisters b hb 0)))) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let a := fourRegisters b hb
  let N := v (a 0)
  let body := Routine.scanBody universal a B
  let v₁ := Function.update v (a 1) (initialFlagValue universal)
  let v₂ := Function.update v₁ (a 2) 0
  let q : Fin (1 + body.size + 1) := 1
  let I := scanInvariant universal P N b a q v
  have hId : OracleDelta0Definable Z I := scanInvariant_definable hI0 universal hP N b a q v
  have hIE (j : M) (w : Fin r → M) :
      I ![j, encode (⟨1, w⟩ : Configuration r (1 + body.size) M)] ↔
        subM N j = w (a 0) ∧ truthValue (aggregate universal P j) = w (a 1) ∧
          j = w (a 2) ∧ PreservesBelow b v w := by
    simp only [I, scanInvariant, Matrix.cons_val_zero, Matrix.cons_val_one,
      registers_encode hI0, q, true_and]
  have hstart : I ![0, encode (⟨1, v₂⟩ : Configuration r (1 + body.size) M)] := by
    apply (hIE 0 v₂).mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [v₂, v₁, N, subM_zero, a.injective.eq_iff]
    · simp [v₂, v₁, aggregate_zero, a.injective.eq_iff]
    · simp [v₂]
    · exact (PreservesBelow.update b v (a 1) _ (by simp [a])).trans
        (PreservesBelow.update b _ (a 2) _ (by simp [a]))
  have hshape : ∀ j ≤ N, ∀ c, I ![j, c] →
      ∃ w : Fin r → M, c = encode (⟨1, w⟩ : Configuration r (1 + body.size) M) ∧
        w (a 0) = subM N j := by
    intro j _ c hc
    exact ⟨registers c, hc.1, hc.2.1.symm⟩
  have hbody : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨1, w⟩ : Configuration r (1 + body.size) M)] →
      ∃ w' : Fin r → M,
        Runs Z body (Function.update w (a 0) (subM (w (a 0)) 1)) w' ∧
        I ![j + 1, encode (⟨1, w'⟩ : Configuration r (1 + body.size) M)] := by
    intro j hj w hw
    obtain ⟨hc, hf, hi, hframe⟩ := (hIE j w).mp hw
    let u := Function.update w (a 0) (subM (w (a 0)) 1)
    have hframeu : PreservesBelow b v u := hframe.trans
      (PreservesBelow.update b w (a 0) _ (by simp [a]))
    obtain ⟨w₁, hrun, hresult, hframe₁⟩ := hB u hframeu
    change PreservesBelow (b + 3) u w₁ at hframe₁
    have hindex : u (a 2) = j := by
      simp only [u, Function.update_of_ne (a.injective.ne (by decide : (2 : Fin 4) ≠ 0))]
      exact hi.symm
    rw [hindex] at hresult
    have hflag : w₁ (a 1) = truthValue (aggregate universal P j) := by
      rw [hframe₁ (a 1) (by simp [a])]
      simp only [u, Function.update_of_ne (a.injective.ne (by decide : (1 : Fin 4) ≠ 0))]
      exact hf.symm
    let w₂ := Function.update w₁ (a 1)
      (truthValue (combine universal (aggregate universal P j) (P j)))
    let w₃ := Function.update w₂ (a 2) (w₂ (a 2) + 1)
    have hacc := Runs.accumulateFlag hI universal (a 1) (a 3) w₁
      (aggregate universal P j) (P j) hflag hresult
    have hinc := runs_inc hI0 Z (a 2) w₂
    refine ⟨w₃, hrun.seq hI (hacc.seq hI hinc), (hIE (j + 1) w₃).mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : subM (subM N j) 1 = subM N (j + 1) := by
        rw [← subM_add_one_add_one hj, add_subM_cancel_right]
      have hc' := hframe₁ (a 0) (by simp [a])
      simp only [u, Function.update_self, ← hc, hsub] at hc'
      simpa [w₃, w₂, a.injective.eq_iff] using hc'.symm
    · rw [propext (aggregate_successor universal P j)]
      simp [w₃, w₂, a.injective.eq_iff]
    · have hi' := hframe₁ (a 2) (by simp [a])
      rw [hindex] at hi'
      simp [w₃, w₂, a.injective.eq_iff, hi']
    · exact ((hframeu.trans (hframe₁.mono (by omega))).trans
        (PreservesBelow.update b w₁ (a 1) _ (by simp [a]))).trans
          (PreservesBelow.update b w₂ (a 2) _ (by simp [a]))
  obtain ⟨w, hloop, hw0, hwI⟩ := runs_while_invariant hI (a 0) body hId N v₂ hstart hshape hbody
  obtain ⟨_hc, hflag, _hindex, hframe⟩ := (hIE N w).mp hwI
  have hprep := (Runs.initializeFlag hI universal (a 1) v).seq hI ((Runs.clear hI (a 2) v₁).seq hI hloop)
  let w' := Function.update (Function.update w (a 1) 0) (a 0) (w (a 0) + w (a 1))
  have hmove := Runs.move hI (a 1) (a 0) (a.injective.ne (by decide)) w
  refine ⟨w', hprep.seq hI hmove, ?_, ?_⟩
  · change Function.update (Function.update w (a 1) 0) (a 0) (w (a 0) + w (a 1)) (a 0) = _
    rw [Function.update_self, hw0, zero_add, ← hflag]
  · exact (hframe.trans (PreservesBelow.update b w (a 1) 0 (by simp [a]))).trans
      (PreservesBelow.update b _ (a 0) _ (by simp [a]))

end Routine

end Pigeonhole_Principle.OracleCounter
