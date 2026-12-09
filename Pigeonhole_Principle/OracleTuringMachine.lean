module

public import Pigeonhole_Principle.UniformOraclePredicates
public import Pigeonhole_Principle.UniformBoundedDivision
public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

universe u

variable {M : Type*} [ExpArith M]

noncomputable def configuration (q l r : M) : M := mPair q (mPair l r)
noncomputable def state (c : M) : M := mUnpair1 c
noncomputable def leftTape (c : M) : M := mUnpair1 (mUnpair2 c)
noncomputable def rightTape (c : M) : M := mUnpair2 (mUnpair2 c)
noncomputable def inputTape (x : M) : M := subM (exp2 x) 1
noncomputable def initial (x : M) : M := configuration 1 0 (inputTape x)

noncomputable def instruction (e c : M) : M :=
  seqAt (mUnpair1 e) (mUnpair2 e) (2 * state c + bitM (rightTape c) 0)

noncomputable def operation (e c : M) : M := mUnpair1 (instruction e c)
noncomputable def payload (e c : M) : M := mUnpair2 (instruction e c)

noncomputable def moveRight (q l r b : M) : M := configuration q (2 * l + b) (divM r 2)
noncomputable def moveLeft (q l r b : M) : M :=
  configuration q (divM l 2) (2 * (2 * divM r 2 + b) + bitM l 0)
noncomputable def writeStay (q l r b : M) : M := configuration q l (2 * divM r 2 + b)

noncomputable def ordinaryNext (e c : M) : M := by
  classical
  let q := payload e c
  let l := leftTape c
  let r := rightTape c
  let op := operation e c
  exact if op = 0 then moveRight q l r 0 else
    if op = 1 then moveRight q l r 1 else
    if op = 2 then moveLeft q l r 0 else
    if op = 3 then moveLeft q l r 1 else
    if op = 4 then writeStay q l r 0 else
    if op = 5 then writeStay q l r 1 else configuration 0 l r

noncomputable def next (Z : Set M) (e c : M) : M := by
  classical
  exact if state c = 0 then c else
    if operation e c = 6 then
      configuration (if rightTape c ∈ Z then mUnpair1 (payload e c) else mUnpair2 (payload e c))
        (leftTape c) (rightTape c)
    else ordinaryNext e c

def Step (Z : Set M) (e c d : M) : Prop := d = next Z e c

theorem next_halted {Z : Set M} {e c : M} (hc : state c = 0) : next Z e c = c := by
  simp [next, hc]

theorem Step.deterministic {Z : Set M} {e c d d' : M}
    (h : Step Z e c d) (h' : Step Z e c d') : d = d' := h.trans h'.symm

theorem state_configuration (hI0 : ModelsISigma 0 M ∅) (q l r : M) :
    state (configuration q l r) = q := by simp only [state, configuration, mUnpair1_mPair hI0]

theorem leftTape_configuration (hI0 : ModelsISigma 0 M ∅) (q l r : M) :
    leftTape (configuration q l r) = l := by
  simp only [leftTape, configuration, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

theorem rightTape_configuration (hI0 : ModelsISigma 0 M ∅) (q l r : M) :
    rightTape (configuration q l r) = r := by
  simp only [rightTape, configuration, mUnpair2_mPair hI0]

namespace Syntax

noncomputable def config {r : ℕ} (Q L R : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := Q.pair (L.pair R)

noncomputable def state {r : ℕ} (C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := C.unpairLeft

noncomputable def leftTape {r : ℕ} (C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := C.unpairRight.unpairLeft

noncomputable def rightTape {r : ℕ} (C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := C.unpairRight.unpairRight

noncomputable def inputTape {r : ℕ} (X : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := X.exp2.subM (.const 1)

noncomputable def initial {r : ℕ} (X : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := config (.const 1) (.const 0) (inputTape X)

noncomputable def instruction {r : ℕ} (E C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  .seq E.unpairLeft E.unpairRight (((UniformBoundedFunction.const 2).mul (state C)).add (.bit (rightTape C) (.const 0)))

noncomputable def operation {r : ℕ} (E C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := (instruction E C).unpairLeft

noncomputable def payload {r : ℕ} (E C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := (instruction E C).unpairRight

noncomputable def moveRight {r : ℕ} (Q L R B : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := config Q (((UniformBoundedFunction.const 2).mul L).add B) (R.divM (.const 2))

noncomputable def moveLeft {r : ℕ} (Q L R B : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := config Q (L.divM (.const 2))
      (((UniformBoundedFunction.const 2).mul (((UniformBoundedFunction.const 2).mul (R.divM (.const 2))).add B)).add (.bit L (.const 0)))

noncomputable def writeStay {r : ℕ} (Q L R B : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := config Q L (((UniformBoundedFunction.const 2).mul (R.divM (.const 2))).add B)

noncomputable def ordinaryNext {r : ℕ} (E C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  let Q := payload E C
  let L := leftTape C
  let R := rightTape C
  let Op := operation E C
  .ite (.eq Op (.const 0)) (moveRight Q L R (.const 0))
    (.ite (.eq Op (.const 1)) (moveRight Q L R (.const 1))
      (.ite (.eq Op (.const 2)) (moveLeft Q L R (.const 0))
        (.ite (.eq Op (.const 3)) (moveLeft Q L R (.const 1))
          (.ite (.eq Op (.const 4)) (writeStay Q L R (.const 0))
            (.ite (.eq Op (.const 5)) (writeStay Q L R (.const 1)) (config (.const 0) L R))))))

variable {N : Type u} [ExpArith N] {r : ℕ}

@[simp] theorem eval_config (Q L R : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (config Q L R).eval v = configuration (Q.eval v) (L.eval v) (R.eval v) := rfl
@[simp] theorem eval_state (C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (state C).eval v = OracleTuring.state (C.eval v) := rfl
@[simp] theorem eval_leftTape (C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (leftTape C).eval v = OracleTuring.leftTape (C.eval v) := rfl
@[simp] theorem eval_rightTape (C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (rightTape C).eval v = OracleTuring.rightTape (C.eval v) := rfl
@[simp] theorem eval_inputTape (X : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (inputTape X).eval v = OracleTuring.inputTape (X.eval v) := by
  simp [inputTape, OracleTuring.inputTape]
@[simp] theorem eval_initial (X : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (initial X).eval v = OracleTuring.initial (X.eval v) := by simp [initial, OracleTuring.initial]
@[simp] theorem eval_instruction (E C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (instruction E C).eval v = OracleTuring.instruction (E.eval v) (C.eval v) := by
  simp [instruction, OracleTuring.instruction]
@[simp] theorem eval_operation (E C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (operation E C).eval v = OracleTuring.operation (E.eval v) (C.eval v) := by
  simp [operation, OracleTuring.operation]
@[simp] theorem eval_payload (E C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (payload E C).eval v = OracleTuring.payload (E.eval v) (C.eval v) := by
  simp [payload, OracleTuring.payload]
@[simp] theorem eval_moveRight (Q L R B : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (moveRight Q L R B).eval v = OracleTuring.moveRight (Q.eval v) (L.eval v) (R.eval v) (B.eval v) := by
  simp [moveRight, OracleTuring.moveRight]
@[simp] theorem eval_moveLeft (Q L R B : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (moveLeft Q L R B).eval v = OracleTuring.moveLeft (Q.eval v) (L.eval v) (R.eval v) (B.eval v) := by
  simp [moveLeft, OracleTuring.moveLeft]
@[simp] theorem eval_writeStay (Q L R B : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (writeStay Q L R B).eval v = OracleTuring.writeStay (Q.eval v) (L.eval v) (R.eval v) (B.eval v) := by
  simp [writeStay, OracleTuring.writeStay]
@[simp] theorem eval_ordinaryNext (E C : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (ordinaryNext E C).eval v = OracleTuring.ordinaryNext (E.eval v) (C.eval v) := by
  classical
  simp [ordinaryNext, OracleTuring.ordinaryNext]

end Syntax

noncomputable def stepPredicate : UniformOraclePredicate.{u} 3 :=
  let E : UniformBoundedFunction.{u} 3 := .var 0
  let C : UniformBoundedFunction.{u} 3 := .var 1
  let D : UniformBoundedFunction.{u} 3 := .var 2
  let eq := fun F G ↦ UniformOraclePredicate.arithmetic (UniformBoundedPredicate.eq F G)
  let H := eq (Syntax.state C) (.const 0)
  let Q := eq (Syntax.operation E C) (.const 6)
  let O := UniformOraclePredicate.oracleMem (Syntax.rightTape C)
  let Y := Syntax.config (Syntax.payload E C).unpairLeft (Syntax.leftTape C) (Syntax.rightTape C)
  let N := Syntax.config (Syntax.payload E C).unpairRight (Syntax.leftTape C) (Syntax.rightTape C)
  (H.and (eq D C)).or (H.not.and
    ((Q.and ((O.and (eq D Y)).or (O.not.and (eq D N)))).or
      (Q.not.and (eq D (Syntax.ordinaryNext E C)))))

theorem eval_stepPredicate {N : Type u} [ExpArith N] (Z : Set N) (v : Fin 3 → N) :
    stepPredicate.eval Z v ↔ Step Z (v 0) (v 1) (v 2) := by
  classical
  simp only [stepPredicate, UniformOraclePredicate.eval_or, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_not, UniformOraclePredicate.eval_arithmetic,
    UniformBoundedPredicate.eval_eq, UniformOraclePredicate.eval_oracleMem,
    Syntax.eval_state, Syntax.eval_operation, Syntax.eval_rightTape, Syntax.eval_config,
    Syntax.eval_payload, Syntax.eval_leftTape, Syntax.eval_ordinaryNext,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight,
    Nat.cast_zero, Nat.cast_ofNat]
  by_cases hH : state (v 1) = 0 <;> by_cases hQ : operation (v 0) (v 1) = 6 <;>
    by_cases hO : rightTape (v 1) ∈ Z <;> simp [Step, next, hH, hQ, hO]

theorem step_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ Step Z (v 0) (v 1) (v 2)) :=
  (stepPredicate.definable hI0 Z).congr (eval_stepPredicate Z)

end Pigeonhole_Principle.OracleTuring
