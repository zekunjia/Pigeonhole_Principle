module

public import Pigeonhole_Principle.OracleCounterRoutines

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r n m : ℕ}

def Command.mapControls (f : Fin (n + 1) → Fin (m + 1)) : Command r n → Command r m
  | .inc i q => .inc i (f q)
  | .dec i q q0 => .dec i (f q) (f q0)
  | .query i q q0 => .query i (f q) (f q0)

def Configuration.relocate {M : Type*} (f : Fin (n + 1) → Fin (m + 1))
    (c : Configuration r n M) : Configuration r m M := ⟨f c.pc, c.registers⟩

theorem execute_mapControls {M : Type*} [ExpArith M] (Z : Set M)
    (f : Fin (n + 1) → Fin (m + 1)) (cmd : Command r n) (c : Configuration r n M) :
    execute Z (cmd.mapControls f) (c.relocate f) = (execute Z cmd c).relocate f := by
  classical
  cases cmd <;> simp only [Command.mapControls, execute, Configuration.relocate]
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

def Fits (P : Program r n) (Q : Program r m) (f : Fin (n + 1) → Fin (m + 1)) : Prop :=
  ∀ q : Fin n, ∃ j : Fin m, f q.succ = j.succ ∧ Q j = (P q).mapControls f

theorem Fits.nonzero {P : Program r n} {Q : Program r m}
    {f : Fin (n + 1) → Fin (m + 1)} (h : Fits P Q f) {q : Fin (n + 1)} (hq : q ≠ 0) :
    f q ≠ 0 := by
  cases q using Fin.cases with
  | zero => exact (hq rfl).elim
  | succ q => obtain ⟨j, hj, _⟩ := h q; rw [hj]; exact Fin.succ_ne_zero j

theorem Fits.next {M : Type*} [ExpArith M] {P : Program r n} {Q : Program r m}
    {f : Fin (n + 1) → Fin (m + 1)} (h : Fits P Q f) (Z : Set M)
    (c : Configuration r n M) (hc : c.pc ≠ 0) :
    next Z Q (c.relocate f) = (next Z P c).relocate f := by
  rcases c with ⟨q, v⟩
  cases q using Fin.cases with
  | zero => exact (hc rfl).elim
  | succ q =>
      obtain ⟨j, hj, hrow⟩ := h q
      simp only [Configuration.relocate, hj, next_succ, hrow]
      exact execute_mapControls Z f (P q) ⟨q.succ, v⟩

namespace RelocationSyntax

noncomputable def select {p : ℕ} : {k : ℕ} →
    (Fin k → UniformBoundedFunction.{u} p) → UniformBoundedFunction.{u} p →
      UniformBoundedFunction.{u} p
  | 0, _, _ => .const 0
  | k + 1, F, X => .ite (.eq X (.const 0)) (F 0)
      (select (fun i : Fin k ↦ F i.succ) (X.subM (.const 1)))

theorem eval_select {M : Type u} [ExpArith M] {p k : ℕ}
    (F : Fin k → UniformBoundedFunction.{u} p) (X : UniformBoundedFunction.{u} p)
    (v : Fin p → M) (i : Fin k) (hX : X.eval v = (i.val : M)) :
    (select F X).eval v = (F i).eval v := by
  classical
  induction k generalizing X with
  | zero => exact i.elim0
  | succ k ih =>
      cases i using Fin.cases with
      | zero => simp [select, hX]
      | succ i =>
          have hn : ((i.succ.val : ℕ) : M) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          simp only [select, UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_eq,
            UniformBoundedFunction.eval_const, Nat.cast_zero, hX, hn, ite_false]
          apply ih
          simp [hX, Nat.cast_add, Nat.cast_one]

noncomputable def code (f : Fin (n + 1) → Fin (m + 1)) : UniformBoundedFunction.{u} 1 :=
  .pair (select (fun i ↦ .const (f i).val) (UniformBoundedFunction.var 0).unpairLeft)
    (UniformBoundedFunction.var 0).unpairRight

theorem eval_code {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (f : Fin (n + 1) → Fin (m + 1)) (c : Configuration r n M) :
    (code f).eval ![encode c] = encode (c.relocate f) := by
  simp only [code, UniformBoundedFunction.eval_pair, UniformBoundedFunction.eval_unpairRight,
    UniformBoundedFunction.eval_var, Matrix.cons_val_zero, encode, mUnpair2_mPair hI0]
  rw [eval_select _ _ _ c.pc (by
    simp only [UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_var,
      Matrix.cons_val_zero, mUnpair1_mPair hI0])]
  simp [Configuration.relocate]

end RelocationSyntax

theorem ActiveReaches.relocate {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) {P : Program r n} {Q : Program r m}
    (f : Fin (n + 1) → Fin (m + 1)) (hfit : Fits P Q f)
    {a b : Configuration r n M} (h : ActiveReaches Z P a b) :
    ActiveReaches Z Q (a.relocate f) (b.relocate f) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → M := fun x ↦ (RelocationSyntax.code f).eval ![x]
  have hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1) := by
    have hf := (RelocationSyntax.code f).delta0 hI0
    refine .of_delta0 (hf.1.congr (fun v ↦ ?_))
    have hv : (fun i : Fin 1 ↦ v i.castSucc) = ![v 0] := by
      funext i
      fin_cases i
      rfl
    change (RelocationSyntax.code f).eval (fun i : Fin 1 ↦ v i.castSucc) = v 1 ↔ _
    rw [hv]
  have hval (c : Configuration r n M) : F (encode c) = encode (c.relocate f) :=
    RelocationSyntax.eval_code hI0 f c
  obtain ⟨K, C, N, hp⟩ := h.path
  obtain ⟨L, D, hpath⟩ := hp.map hI hF (S := ActiveStep Z Q) (by
    intro x y hstep
    obtain ⟨⟨c, hc, hd⟩, hnonzero⟩ := hstep
    subst x
    subst y
    have hc0 : c.pc ≠ 0 := by
      intro hz
      apply hnonzero
      simp [encode, mUnpair1_mPair hI0, hz]
    rw [hval, hval]
    refine ⟨⟨c.relocate f, rfl, congrArg encode (hfit.next Z c hc0)⟩, ?_⟩
    simp only [encode, Configuration.relocate, mUnpair1_mPair hI0]
    intro hz
    exact hfit.nonzero hc0 (Fin.ext (Nat.cast_eq_zero.mp hz)))
  apply ActiveReaches.of_path hI0
  simpa only [hval] using hpath

theorem ActiveSegment.relocate {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) {P : Program r n} {Q : Program r m}
    (f : Fin (n + 1) → Fin (m + 1)) (hfit : Fits P Q f)
    {a b : Configuration r n M} {t : M} (h : ActiveSegment Z P a b t) :
    ∃ u : M, traceLength u = traceLength t ∧
      ActiveSegment Z Q (a.relocate f) (b.relocate f) u := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → M := fun x ↦ (RelocationSyntax.code f).eval ![x]
  have hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1) := by
    have hf := (RelocationSyntax.code f).delta0 hI0
    refine .of_delta0 (hf.1.congr (fun v ↦ ?_))
    have hv : (fun i : Fin 1 ↦ v i.castSucc) = ![v 0] := by
      funext i
      fin_cases i
      rfl
    change (RelocationSyntax.code f).eval (fun i : Fin 1 ↦ v i.castSucc) = v 1 ↔ _
    rw [hv]
  have hval (c : Configuration r n M) : F (encode c) = encode (c.relocate f) :=
    RelocationSyntax.eval_code hI0 f c
  obtain ⟨L, D, hpath⟩ := h.path.map hI hF (S := ActiveStep Z Q) (by
    intro x y hstep
    obtain ⟨⟨c, hc, hd⟩, hnonzero⟩ := hstep
    subst x
    subst y
    have hc0 : c.pc ≠ 0 := by
      intro hz
      apply hnonzero
      simp [encode, mUnpair1_mPair hI0, hz]
    rw [hval, hval]
    refine ⟨⟨c.relocate f, rfl, congrArg encode (hfit.next Z c hc0)⟩, ?_⟩
    simp only [encode, Configuration.relocate, mUnpair1_mPair hI0]
    intro hz
    exact hfit.nonzero hc0 (Fin.ext (Nat.cast_eq_zero.mp hz)))
  apply exists_activeSegment_of_path hI0
  simpa only [hval] using hpath

end Pigeonhole_Principle.OracleCounter
