module

public import Pigeonhole_Principle.UniformBoundedRecursion
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

noncomputable def powerWidthFunction : UniformBoundedFunction.{u} 2 :=
  .mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))

theorem powerWidthFunction_eval {M : Type u} [ExpArith M] (v : Fin 2 → M) :
    powerWidthFunction.{u}.eval v = (v 0 + 1) * (v 1 + 1) := by
  simp only [powerWidthFunction, UniformBoundedFunction.eval_mul,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, Nat.cast_one]

noncomputable def powerStepFunction : UniformBoundedFunction.{u} 4 :=
  let v := UniformBoundedFunction.mul (.var 0) (.var 3)
  let cap := UniformBoundedFunction.exp2
    (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
  .ite (UniformBoundedPredicate.lt v cap) v (.const 0)

theorem exists_powerTraceFunction :
    ∃ T : UniformBoundedFunction.{u} 2,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (b n : M),
        BoundedFunctionTrace powerStepFunction ![b, n] ((b + 1) * (n + 1)) 1 n
          (T.eval ![b, n]) := by
  classical
  obtain ⟨T, hT⟩ := UniformBoundedFunction.exists_boundedRecursion powerStepFunction
    powerWidthFunction (.const 1) (.var 1) (by
      intro M _ _hI0 v
      simp only [UniformBoundedFunction.eval_const, Nat.cast_one, powerWidthFunction_eval]
      have hp : 0 < (v 0 + 1) * (v 1 + 1) :=
        mul_pos (lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
          (lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
      simpa only [exp2_zero] using exp2_strictMono hp) (by
      intro M _ _hI0 v i _hi s _hs
      simp only [powerStepFunction, UniformBoundedFunction.eval_ite,
        UniformBoundedPredicate.eval_lt, UniformBoundedFunction.eval_mul,
        UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_exp2,
        UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const,
        Nat.cast_one, Nat.cast_zero, powerWidthFunction_eval]
      change (if v 0 * s < exp2 ((v 0 + 1) * (v 1 + 1)) then v 0 * s else 0) <
        exp2 ((v 0 + 1) * (v 1 + 1))
      split_ifs with h
      · exact h
      · exact exp2_pos _)
  refine ⟨T, ?_⟩
  intro M _ hI0 b n
  simpa only [powerWidthFunction_eval, UniformBoundedFunction.eval_const,
    UniformBoundedFunction.eval_var, Nat.cast_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hT hI0 ![b, n]

noncomputable def powerTraceFunction : UniformBoundedFunction.{u} 2 :=
  exists_powerTraceFunction.choose

theorem powerTraceFunction_spec {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (b n : M) :
    BoundedFunctionTrace powerStepFunction ![b, n] ((b + 1) * (n + 1)) 1 n
      (powerTraceFunction.{u}.eval ![b, n]) :=
  exists_powerTraceFunction.choose_spec hI0 b n

variable {M : Type u} [ExpArith M]

theorem powerStep_no_clip (b n i s : M) (hi : i < n) (hs : s ≤ exp2 (b * i)) :
    powerStepFunction.{u}.eval ![b, n, i, s] = b * s ∧
      b * s ≤ exp2 (b * (i + 1)) := by
  classical
  have hp : b * s ≤ exp2 (b * (i + 1)) := by
    calc
      b * s ≤ exp2 b * exp2 (b * i) :=
        mul_le_mul (lt_exp2 b).le hs zero_le zero_le
      _ = exp2 (b + b * i) := (exp2_add b (b * i)).symm
      _ = exp2 (b * (i + 1)) := by congr 1; ring
  have hcap : b * s < exp2 ((b + 1) * (n + 1)) := by
    apply lt_of_le_of_lt hp
    apply exp2_strictMono
    calc
      b * (i + 1) ≤ b * (n + 1) := mul_le_mul_of_nonneg_left (add_le_add hi.le le_rfl) zero_le
      _ < (b + 1) * (n + 1) :=
        mul_lt_mul_of_pos_right (ExpArith.lt_add_one b)
          (lt_of_le_of_lt zero_le (ExpArith.lt_add_one n))
  refine ⟨?_, hp⟩
  simp only [powerStepFunction, UniformBoundedFunction.eval_ite,
    UniformBoundedPredicate.eval_lt, UniformBoundedFunction.eval_mul,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
    Nat.cast_one, Nat.cast_zero]
  exact ite_eq_left hcap

def PowerTrace (b n K c : M) : Prop :=
  c < exp2 (K * (n + 1)) ∧ seqAt K c 0 = 1 ∧
    ∀ i < n, seqAt K c (i + 1) = b * seqAt K c i

theorem powerTraceFunction_isPowerTrace (hI0 : ModelsISigma 0 M ∅) (b n : M) :
    PowerTrace b n ((b + 1) * (n + 1)) (powerTraceFunction.{u}.eval ![b, n]) ∧
      ∀ i ≤ n, seqAt ((b + 1) * (n + 1))
        (powerTraceFunction.{u}.eval ![b, n]) i ≤ exp2 (b * i) := by
  let K := (b + 1) * (n + 1)
  let c := powerTraceFunction.{u}.eval ![b, n]
  have ht := powerTraceFunction_spec hI0 b n
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ n → seqAt K c (v 0) ≤ exp2 (b * v 0)) :=
    ((Delta0Function.var 0).le (.const n)).imp
      ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).le
        (((Delta0Function.const b).mul (.var 0)).exp2))
  have hbound : ∀ i ≤ n, seqAt K c i ≤ exp2 (b * i) := by
    apply hp.induction hI0
    · intro _
      change seqAt K c 0 ≤ exp2 (b * 0)
      simpa only [mul_zero, exp2_zero] using ht.2.1.le
    · intro i ih hin
      have hi := add_one_le_iff.mp hin
      have hs := powerStep_no_clip b n i (seqAt K c i) hi (ih hi.le)
      have henv : Fin.snoc (Fin.snoc ![b, n] i) (seqAt K c i) =
          ![b, n, i, seqAt K c i] := by ext j; fin_cases j <;> rfl
      change seqAt K c (i + 1) ≤ exp2 (b * (i + 1))
      rw [ht.2.2 i hi, henv, hs.1]
      exact hs.2
  refine ⟨⟨ht.1, ht.2.1, ?_⟩, hbound⟩
  intro i hi
  have he : Fin.snoc (Fin.snoc ![b, n] i) (seqAt K c i) =
      ![b, n, i, seqAt K c i] := by ext j; fin_cases j <;> rfl
  rw [ht.2.2 i hi, he]
  exact (powerStep_no_clip b n i _ hi (hbound i hi.le)).1

theorem PowerTrace.unique_prefix (hI0 : ModelsISigma 0 M ∅)
    {b n n' K K' c c' : M} (hc : PowerTrace b n K c) (hc' : PowerTrace b n' K' c') :
    ∀ i ≤ n, i ≤ n' → seqAt K c i = seqAt K' c' i := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ n → v 0 ≤ n' → seqAt K c (v 0) = seqAt K' c' (v 0)) :=
    ((Delta0Function.var 0).le (.const n)).imp
      (((Delta0Function.var 0).le (.const n')).imp
        ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).eq
          (.seq hI0 (.const K') (.const c') (.var 0))))
  apply hp.induction hI0
  · exact fun _ _ ↦ hc.2.1.trans hc'.2.1.symm
  · intro i ih hi hi'
    have hin := add_one_le_iff.mp hi
    have hin' := add_one_le_iff.mp hi'
    change i ≤ n → i ≤ n' → seqAt K c i = seqAt K' c' i at ih
    change seqAt K c (i + 1) = seqAt K' c' (i + 1)
    rw [hc.2.2 i hin, hc'.2.2 i hin', ih hin.le hin'.le]

noncomputable def powerFunction : UniformBoundedFunction.{u} 2 :=
  .seq powerWidthFunction powerTraceFunction (.var 1)

noncomputable def powerM (b n : M) : M := powerFunction.{u}.eval ![b, n]

theorem powerM_eq (b n : M) : powerM b n =
    seqAt ((b + 1) * (n + 1)) (powerTraceFunction.{u}.eval ![b, n]) n := by
  simp only [powerM, powerFunction, UniformBoundedFunction.eval_seq,
    powerWidthFunction_eval, UniformBoundedFunction.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem powerM_zero (hI0 : ModelsISigma 0 M ∅) (b : M) : powerM b 0 = 1 := by
  rw [powerM_eq]
  exact (powerTraceFunction_isPowerTrace hI0 b 0).1.2.1

theorem powerM_succ (hI0 : ModelsISigma 0 M ∅) (b n : M) :
    powerM b (n + 1) = b * powerM b n := by
  have hlong := (powerTraceFunction_isPowerTrace hI0 b (n + 1)).1
  have hshort := (powerTraceFunction_isPowerTrace hI0 b n).1
  rw [powerM_eq, powerM_eq]
  rw [hlong.2.2 n (ExpArith.lt_add_one n),
    hlong.unique_prefix hI0 hshort n (ExpArith.lt_add_one n).le le_rfl]

theorem powerM_le_exp2 (hI0 : ModelsISigma 0 M ∅) (b n : M) :
    powerM b n ≤ exp2 (b * n) := by
  rw [powerM_eq]
  exact (powerTraceFunction_isPowerTrace hI0 b n).2 n le_rfl

theorem powerM_delta0 (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ powerM (v 0) (v 1)) := by
  apply (powerFunction.{u}.delta0 hI0).congr
  intro v
  have he : ![v 0, v 1] = v := by ext j; fin_cases j <;> rfl
  exact (congrArg powerFunction.eval he).symm

theorem Delta0Function.powerM {r : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {f g : (Fin r → M) → M} (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.powerM (f v) (g v)) :=
  (powerM_delta0 hI0).comp ![f, g] (by intro j; fin_cases j <;> assumption)

end Pigeonhole_Principle
