module

public import Pigeonhole_Principle.OracleMultitapeMachine
public import Pigeonhole_Principle.OracleCounterNumeric

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

inductive CounterState (Q : Type*) where
  | main (pc : Q)
  | finish (pc : Q)
  | decrement (pc : Q)
  deriving DecidableEq

variable {r : ℕ} {M : Type*} [ExpArith M]

noncomputable def compile (P : OracleCounter.CodedProgram r M) :
    Program (CounterState M) r := by
  classical
  intro state symbols
  exact match state with
  | .main pc => if pc = 0 then .halt else
      match P.lookup pc with
      | .halt => .go (.finish 0)
      | .inc i q => .write i 3 .right (.finish q)
      | .dec i _ _ => .write i 0 .left (.decrement pc)
      | .query i yes no => .query i (.finish yes) (.finish no)
  | .finish pc => .go (.main pc)
  | .decrement pc =>
      match P.lookup pc with
      | .dec i nonzero zero =>
          if symbols i = 1 then .write i 1 .right (.main zero)
          else .write i 0 .stay (.main nonzero)
      | _ => .go (.main 0)

noncomputable def represent (c : OracleCounter.NumericConfiguration r M) :
    Configuration (CounterState M) r M := ⟨.main c.pc, registerTapes c.registers⟩

@[simp] theorem next_finish (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (q : M) (tapes : Fin r → Tape M) :
    next Z (compile P) ⟨.finish q, tapes⟩ = ⟨.main q, tapes⟩ := rfl

@[simp] theorem next_main_zero (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (tapes : Fin r → Tape M) :
    next Z (compile P) ⟨.main 0, tapes⟩ = ⟨.main 0, tapes⟩ := by
  simp [next, compile]

theorem next_main_inc (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (hpc : pc ≠ 0) (i : Fin r) (q : M)
    (hcmd : P.lookup pc = .inc i q) :
    next Z (compile P) ⟨.main pc, registerTapes v⟩ =
      ⟨.finish q, registerTapes (Function.update v i (v i + 1))⟩ := by
  simp only [next, compile, hpc, ite_false, hcmd, execute_write,
    registerTapes_update]
  simp only [registerTapes, act_increment]

theorem next_main_dec_zero (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (hpc : pc ≠ 0) (i : Fin r) (qnz qz : M)
    (hcmd : P.lookup pc = .dec i qnz qz) (hx : v i = 0) :
    next Z (compile P) ⟨.main pc, registerTapes v⟩ =
      ⟨.decrement pc, Function.update (registerTapes v) i (⟨0, 1⟩ : Tape M)⟩ := by
  simp only [next, compile, hpc, ite_false, hcmd, execute_write]
  congr 2
  simp only [registerTapes, hx, act_peek_zero]

theorem next_main_dec_nonzero (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (hpc : pc ≠ 0) (i : Fin r) (qnz qz : M)
    (hcmd : P.lookup pc = .dec i qnz qz) (hx : v i ≠ 0) :
    next Z (compile P) ⟨.main pc, registerTapes v⟩ =
      ⟨.decrement pc, Function.update (registerTapes v) i
        (⟨marked (subM (v i) 1), 3⟩ : Tape M)⟩ := by
  simp only [next, compile, hpc, ite_false, hcmd, execute_write]
  congr 2
  exact act_peek_nonzero hx

theorem next_decrement_zero (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (i : Fin r) (qnz qz : M)
    (hcmd : P.lookup pc = .dec i qnz qz) (hx : v i = 0) :
    next Z (compile P) ⟨.decrement pc,
      Function.update (registerTapes v) i (⟨0, 1⟩ : Tape M)⟩ =
      ⟨.main qz, registerTapes v⟩ := by
  classical
  simp only [next, compile, hcmd, Function.update_self, readSymbol_origin,
    ite_true, execute_write, act_restore_zero, Function.update_idem]
  have ht : unary (0 : M) = registerTapes v i := by simp [registerTapes, hx]
  rw [ht, Function.update_eq_self]

theorem next_decrement_nonzero (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (i : Fin r) (qnz qz : M)
    (hcmd : P.lookup pc = .dec i qnz qz) :
    next Z (compile P) ⟨.decrement pc,
      Function.update (registerTapes v) i (⟨marked (subM (v i) 1), 3⟩ : Tape M)⟩ =
      ⟨.main qnz, registerTapes (Function.update v i (subM (v i) 1))⟩ := by
  classical
  simp only [next, compile, hcmd, Function.update_self, readSymbol_tally]
  rw [ite_eq_right (by decide : (3 : Symbol) ≠ 1)]
  simp only [execute_write, Function.update_self, act_remove_tally,
    Function.update_idem, registerTapes_update]

open Classical in
theorem next_main_query (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (pc : M) (v : Fin r → M) (hpc : pc ≠ 0) (i : Fin r) (yes no : M)
    (hcmd : P.lookup pc = .query i yes no) :
    next Z (compile P) ⟨.main pc, registerTapes v⟩ =
      ⟨.finish (if v i ∈ Z then yes else no), registerTapes v⟩ := by
  simp only [next, compile, hpc, ite_false, hcmd, execute_query, registerTapes,
    query_unary_iff]
  split_ifs <;> rfl

theorem next_next_represent (Z : Set M) (P : OracleCounter.CodedProgram r M)
    (c : OracleCounter.NumericConfiguration r M) :
    next Z (compile P) (next Z (compile P) (represent c)) =
      represent (OracleCounter.nextNumeric Z P c) := by
  classical
  rcases c with ⟨pc, v⟩
  by_cases hpc : pc = 0
  · subst pc
    simp [represent]
  · rw [OracleCounter.nextNumeric_of_ne_zero Z P _ hpc]
    generalize hcmd : P.lookup pc = cmd
    cases cmd with
    | halt =>
        simp [represent, next, compile, hpc, hcmd, OracleCounter.executeNumeric]
    | inc i q =>
        change next Z (compile P) (next Z (compile P) ⟨.main pc, registerTapes v⟩) = _
        rw [next_main_inc Z P pc v hpc i q hcmd, next_finish]
        rfl
    | dec i qnz qz =>
        change next Z (compile P) (next Z (compile P) ⟨.main pc, registerTapes v⟩) = _
        by_cases hx : v i = 0
        · rw [next_main_dec_zero Z P pc v hpc i qnz qz hcmd hx,
            next_decrement_zero Z P pc v i qnz qz hcmd hx]
          simp [OracleCounter.executeNumeric, hx, represent]
        · rw [next_main_dec_nonzero Z P pc v hpc i qnz qz hcmd hx,
            next_decrement_nonzero Z P pc v i qnz qz hcmd]
          simp [OracleCounter.executeNumeric, hx, represent]
    | query i yes no =>
        change next Z (compile P) (next Z (compile P) ⟨.main pc, registerTapes v⟩) = _
        rw [next_main_query Z P pc v hpc i yes no hcmd, next_finish]
        rfl

theorem represent_injective : Function.Injective
    (represent : OracleCounter.NumericConfiguration r M → Configuration (CounterState M) r M) := by
  intro c d h
  apply OracleCounter.NumericConfiguration.ext
  · exact CounterState.main.inj (congrArg Configuration.state h)
  · funext i
    exact marked_injective (congrArg (fun z ↦ (z.tapes i).left) h)

theorem represent_halted (c : OracleCounter.NumericConfiguration r M) :
    (represent c).state = .main 0 ↔ c.pc = 0 := by simp [represent]

theorem represent_output (c : OracleCounter.NumericConfiguration r M) (i : Fin r) :
    (represent c).tapes i = unary (c.registers i) := rfl

end Pigeonhole_Principle.OracleMultitape
