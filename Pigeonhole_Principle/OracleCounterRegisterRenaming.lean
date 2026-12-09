module

public import Pigeonhole_Principle.OracleCounterRelocation
public import Pigeonhole_Principle.OracleCounterIteration

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r s n : ℕ}

def Command.renameRegisters (f : Fin r → Fin s) : Command r n → Command s n
  | .inc i q => .inc (f i) q
  | .dec i q q0 => .dec (f i) q q0
  | .query i q q0 => .query (f i) q q0

noncomputable def Configuration.liftRegisters {M : Type*}
    (f : Fin r ↪ Fin s) (base : Fin s → M) (c : Configuration r n M) : Configuration s n M :=
  ⟨c.pc, Function.extend f c.registers base⟩

theorem execute_renameRegisters {M : Type*} [ExpArith M] (Z : Set M)
    (f : Fin r ↪ Fin s) (base : Fin s → M) (cmd : Command r n) (c : Configuration r n M) :
    execute Z (cmd.renameRegisters f) (c.liftRegisters f base) =
      (execute Z cmd c).liftRegisters f base := by
  classical
  cases cmd with
  | inc i q =>
      simp only [Command.renameRegisters, execute_inc, Configuration.liftRegisters,
        f.injective.extend_apply, f.injective.extend_update]
  | dec i q q0 =>
      simp only [Command.renameRegisters, execute_dec, Configuration.liftRegisters,
        f.injective.extend_apply]
      split_ifs <;> simp [f.injective.extend_update]
  | query i yes no =>
      simp only [Command.renameRegisters, execute_query, Configuration.liftRegisters,
        f.injective.extend_apply]

theorem next_renameRegisters {M : Type*} [ExpArith M] (Z : Set M)
    (P : Program r n) (f : Fin r ↪ Fin s) (base : Fin s → M) (c : Configuration r n M) :
    next Z (fun q ↦ (P q).renameRegisters f) (c.liftRegisters f base) =
      (next Z P c).liftRegisters f base := by
  rcases c with ⟨q, v⟩
  cases q using Fin.cases with
  | zero => rfl
  | succ q => exact execute_renameRegisters Z f base (P q) ⟨q.succ, v⟩

variable {M : Type u} [ExpArith M]

noncomputable def liftRegistersCode (f : Fin r ↪ Fin s) (base : Fin s → M) (x : M) : M :=
  mPair (mUnpair1 x) (encodeRegisters (Function.extend f (registers (r := r) x) base))

theorem liftRegistersCode_encode (hI0 : ModelsISigma 0 M ∅)
    (f : Fin r ↪ Fin s) (base : Fin s → M) (c : Configuration r n M) :
    liftRegistersCode f base (encode c) = encode (c.liftRegisters f base) := by
  simp only [liftRegistersCode, registers_encode hI0]
  simp only [encode, mUnpair1_mPair hI0, Configuration.liftRegisters]

theorem liftRegistersCode_definable (hI0 : ModelsISigma 0 M ∅)
    (f : Fin r ↪ Fin s) (base : Fin s → M) :
    Delta0Function (fun v : Fin 1 → M ↦ liftRegistersCode f base (v 0)) := by
  have hpc : Delta0Function (fun v : Fin 1 → M ↦ mUnpair1 (v 0)) :=
    ((UniformBoundedFunction.var 0).unpairLeft).delta0 hI0
  refine Delta0Function.pair hI0 hpc (encodeRegisters_delta0 hI0
    (fun j v ↦ Function.extend f (registers (r := r) (v 0)) base j) ?_)
  intro j
  by_cases hj : ∃ i : Fin r, f i = j
  · obtain ⟨i, rfl⟩ := hj
    have hs : Delta0Function (fun v : Fin 1 → M ↦ registers (r := r) (v 0) i) :=
      (((Syntax.registers (r := r) (UniformBoundedFunction.var 0)) i).delta0 hI0).congr
        (fun v ↦ by simp)
    simpa only [f.injective.extend_apply] using hs
  · simpa only [Function.extend_apply' _ _ _ hj] using
      (Delta0Function.const (base j) : Delta0Function (fun _ : Fin 1 → M ↦ base j))

theorem ActiveReaches.renameRegisters {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {P : Program r n} (f : Fin r ↪ Fin s) (base : Fin s → M)
    {a b : Configuration r n M} (h : ActiveReaches Z P a b) :
    ActiveReaches Z (fun q ↦ (P q).renameRegisters f)
      (a.liftRegisters f base) (b.liftRegisters f base) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hF : OracleDelta0Definable Z
      (fun v : Fin 2 → M ↦ liftRegistersCode f base (v 0) = v 1) := by
    have hf := liftRegistersCode_definable hI0 f base
    exact .of_delta0 (hf.1.congr (fun _ ↦ Iff.rfl))
  obtain ⟨K, C, N, hp⟩ := h.path
  obtain ⟨L, D, hp'⟩ := hp.map hI hF
    (S := ActiveStep Z (fun q ↦ (P q).renameRegisters f)) (by
      intro x y hs
      obtain ⟨⟨c, hc, hd⟩, hn⟩ := hs
      subst x
      subst y
      rw [liftRegistersCode_encode hI0, liftRegistersCode_encode hI0]
      refine ⟨⟨c.liftRegisters f base, rfl,
        congrArg encode (next_renameRegisters Z P f base c)⟩, ?_⟩
      simpa only [encode, Configuration.liftRegisters, mUnpair1_mPair hI0] using hn)
  apply ActiveReaches.of_path hI0
  simpa only [liftRegistersCode_encode hI0] using hp'

namespace Routine

@[reducible] def renameRegisters (R : Routine r) (f : Fin r ↪ Fin s) : Routine s where
  size := R.size
  program := fun q ↦ (R.program q).renameRegisters f
  entry := R.entry

theorem Runs.renameRegisters {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (f : Fin r ↪ Fin s) (base : Fin s → M) {R : Routine r} {v w : Fin r → M}
    (h : Runs Z R v w) :
    Runs Z (R.renameRegisters f) (Function.extend f v base) (Function.extend f w base) :=
  ActiveReaches.renameRegisters hI f base h

omit [ExpArith M] in
theorem extend_restriction (f : Fin r ↪ Fin s) (base : Fin s → M) :
    Function.extend f (base ∘ f) base = base := by
  funext j
  by_cases hj : ∃ i : Fin r, f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [f.injective.extend_apply, Function.comp_apply]
  · exact Function.extend_apply' _ _ _ hj

theorem Runs.renameRegisters_from {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (f : Fin r ↪ Fin s) (base : Fin s → M) {R : Routine r} {w : Fin r → M}
    (h : Runs Z R (base ∘ f) w) :
    Runs Z (R.renameRegisters f) base (Function.extend f w base) := by
  simpa only [extend_restriction] using Runs.renameRegisters hI f base h

omit [ExpArith M] in
theorem renamed_frame (f : Fin r ↪ Fin s) (base : Fin s → M) (w : Fin r → M)
    (j : Fin s) (hj : ¬ ∃ i, f i = j) : Function.extend f w base j = base j :=
  Function.extend_apply' _ _ _ hj

end Routine

end Pigeonhole_Principle.OracleCounter
