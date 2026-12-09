module

public import Pigeonhole_Principle.ArithmeticTheorySyntax

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

structure RawArithmetic (M : Type u) where
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  exp2 : M → M
  le : M → M → Prop

namespace RawArithmetic

variable {M : Type u} (A : RawArithmetic M)

def evalTerm (A : RawArithmetic M) {m : ℕ} (v : Fin m → M) : L2Term m → M
  | .var i => v i
  | .zero => A.zero
  | .one => A.one
  | .add t s => A.add (A.evalTerm v t) (A.evalTerm v s)
  | .mul t s => A.mul (A.evalTerm v t) (A.evalTerm v s)
  | .exp2 t => A.exp2 (A.evalTerm v t)

def HoldsWith (A : RawArithmetic M) {m k : ℕ} (φ : L2Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) : Prop :=
  match φ with
  | .falsum => False
  | .eq t s => A.evalTerm v t = A.evalTerm v s
  | .le t s => A.le (A.evalTerm v t) (A.evalTerm v s)
  | .mem i t => A.evalTerm v t ∈ S i
  | .imp φ ψ => A.HoldsWith φ v S → A.HoldsWith ψ v S
  | .all φ => ∀ x : M, A.HoldsWith φ (Fin.snoc v x) S

abbrev Holds {m : ℕ} (φ : FOFormula m) (v : Fin m → M) : Prop :=
  A.HoldsWith φ v Fin.elim0

def Models (T : Theory) : Prop := ∀ φ ∈ T, A.Holds φ Fin.elim0

@[simp] theorem holds_not {m : ℕ} (φ : FOFormula m) (v : Fin m → M) :
    A.Holds φ.not v ↔ ¬A.Holds φ v := Iff.rfl

@[simp] theorem holds_or {m : ℕ} (φ ψ : FOFormula m) (v : Fin m → M) :
    A.Holds (φ.or ψ) v ↔ A.Holds φ v ∨ A.Holds ψ v := by
  classical
  simp [L2Formula.or, L2Formula.not, Holds, HoldsWith, imp_iff_not_or]

@[simp] theorem holds_and {m : ℕ} (φ ψ : FOFormula m) (v : Fin m → M) :
    A.Holds (φ.and ψ) v ↔ A.Holds φ v ∧ A.Holds ψ v := by
  simp [L2Formula.and, L2Formula.not, Holds, HoldsWith]

@[simp] theorem holds_iff {m : ℕ} (φ ψ : FOFormula m) (v : Fin m → M) :
    A.Holds (φ.iff ψ) v ↔ (A.Holds φ v ↔ A.Holds ψ v) := by
  simp [L2Formula.iff, iff_iff_implies_and_implies, Holds, HoldsWith]

@[simp] theorem holds_ex {m : ℕ} (φ : FOFormula (m + 1)) (v : Fin m → M) :
    A.Holds (L2Formula.ex φ) v ↔ ∃ x : M, A.Holds φ (Fin.snoc v x) := by
  simp [L2Formula.ex, L2Formula.not, Holds, HoldsWith]

theorem holds_allVariables {m : ℕ} (φ : FOFormula m) :
    A.Holds (allVariables φ) Fin.elim0 ↔ ∀ v : Fin m → M, A.Holds φ v := by
  induction m with
  | zero =>
      change A.Holds φ Fin.elim0 ↔ _
      constructor
      · intro h v
        have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        simpa only [hv] using h
      · intro h
        exact h Fin.elim0
  | succ m ih =>
      rw [allVariables, ih]
      constructor
      · intro h v
        simpa only [Fin.snoc_init_self] using h (Fin.init v) (v (Fin.last m))
      · intro h v x
        exact h (Fin.snoc v x)

structure Laws : Prop where
  zero_ne_one : A.zero ≠ A.one
  add_zero : ∀ x, A.add x A.zero = x
  add_comm : ∀ x y, A.add x y = A.add y x
  add_assoc : ∀ x y z, A.add (A.add x y) z = A.add x (A.add y z)
  mul_zero : ∀ x, A.mul x A.zero = A.zero
  mul_one : ∀ x, A.mul x A.one = x
  mul_comm : ∀ x y, A.mul x y = A.mul y x
  mul_assoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z)
  distrib : ∀ x y z, A.mul x (A.add y z) = A.add (A.mul x y) (A.mul x z)
  le_refl : ∀ x, A.le x x
  le_trans : ∀ x y z, A.le x y → A.le y z → A.le x z
  le_antisymm : ∀ x y, A.le x y → A.le y x → x = y
  le_total : ∀ x y, A.le x y ∨ A.le y x
  zero_le : ∀ x, A.le A.zero x
  add_le : ∀ x y z, A.le x y → A.le (A.add x z) (A.add y z)
  add_lt : ∀ x y z, ¬A.le y x → ¬A.le (A.add y z) (A.add x z)
  mul_lt : ∀ x y z, ¬A.le z A.zero → ¬A.le y x → ¬A.le (A.mul z y) (A.mul z x)
  add_witness : ∀ x y, A.le x y ↔ ∃ z, A.add x z = y
  successor : ∀ x y, A.le (A.add x A.one) y ↔ ¬A.le y x
  exp_zero : A.exp2 A.zero = A.one
  exp_succ : ∀ x, A.exp2 (A.add x A.one) = A.add (A.exp2 x) (A.exp2 x)
  exp_add : ∀ x y, A.exp2 (A.add x y) = A.mul (A.exp2 x) (A.exp2 y)
  exp_mono : ∀ x y, A.le x y → A.le (A.exp2 x) (A.exp2 y)
  exp_growth : ∀ x, ¬A.le (A.exp2 x) x

theorem laws_of_models (h : A.Models ExpArithmeticTheory) : A.Laws := by
  have ha (a : ArithmeticAxiom) : A.Holds (arithmeticAxiomSentence a) Fin.elim0 :=
    h _ ⟨a, rfl⟩
  constructor
  · exact ha .zeroNeOne
  · intro x; exact (A.holds_allVariables _).mp (ha .addZero) ![x]
  · intro x y; exact (A.holds_allVariables _).mp (ha .addComm) ![x, y]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .addAssoc) ![x, y, z]
  · intro x; exact (A.holds_allVariables _).mp (ha .mulZero) ![x]
  · intro x; exact (A.holds_allVariables _).mp (ha .mulOne) ![x]
  · intro x y; exact (A.holds_allVariables _).mp (ha .mulComm) ![x, y]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .mulAssoc) ![x, y, z]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .distrib) ![x, y, z]
  · intro x; exact (A.holds_allVariables _).mp (ha .leRefl) ![x]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .leTrans) ![x, y, z]
  · intro x y; exact (A.holds_allVariables _).mp (ha .leAntisymm) ![x, y]
  · intro x y
    exact (A.holds_or _ _ _).mp ((A.holds_allVariables _).mp (ha .leTotal) ![x, y])
  · intro x; exact (A.holds_allVariables _).mp (ha .zeroLe) ![x]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .addLe) ![x, y, z]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .addLt) ![x, y, z]
  · intro x y z; exact (A.holds_allVariables _).mp (ha .mulLt) ![x, y, z]
  · intro x y
    have hw := (A.holds_allVariables _).mp (ha .addWitness) ![x, y]
    simpa [arithmeticAxiomSentence, Holds, HoldsWith, evalTerm] using hw
  · intro x y
    have hs := (A.holds_allVariables _).mp (ha .successor) ![x, y]
    simpa [arithmeticAxiomSentence, L2Formula.lt, Holds, HoldsWith, evalTerm] using hs
  · exact ha .expZero
  · intro x; exact (A.holds_allVariables _).mp (ha .expSucc) ![x]
  · intro x y; exact (A.holds_allVariables _).mp (ha .expAdd) ![x, y]
  · intro x y; exact (A.holds_allVariables _).mp (ha .expMono) ![x, y]
  · intro x; exact (A.holds_allVariables _).mp (ha .expGrowth) ![x]

@[instance_reducible] def Laws.commSemiring (h : A.Laws) : CommSemiring M where
  zero := A.zero
  one := A.one
  add := A.add
  mul := A.mul
  add_assoc := h.add_assoc
  add_comm := h.add_comm
  add_zero := h.add_zero
  zero_add x := (h.add_comm _ _).trans (h.add_zero x)
  mul_assoc := h.mul_assoc
  mul_comm := h.mul_comm
  mul_one := h.mul_one
  one_mul x := (h.mul_comm _ _).trans (h.mul_one x)
  mul_zero := h.mul_zero
  zero_mul x := (h.mul_comm _ _).trans (h.mul_zero x)
  left_distrib := h.distrib
  right_distrib x y z := by
    change A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z)
    rw [h.mul_comm, h.distrib, h.mul_comm z x, h.mul_comm z y]
  nsmul := @nsmulRec M ⟨A.zero⟩ ⟨A.add⟩
  npow := @npowRec M ⟨A.one⟩ ⟨A.mul⟩

@[instance_reducible] noncomputable def Laws.linearOrder (h : A.Laws) : LinearOrder M where
  le := A.le
  le_refl := h.le_refl
  le_trans := h.le_trans
  le_antisymm := h.le_antisymm
  le_total := h.le_total
  toDecidableLE := Classical.decRel _

@[instance_reducible] noncomputable def Laws.expArith (h : A.Laws) : ExpArith M := by
  letI := h.commSemiring
  letI := h.linearOrder
  letI : IsStrictOrderedRing M :=
    { add_le_add_left := by
        intro x y hxy z
        exact h.add_le x y z hxy
      le_of_add_le_add_left := by
        intro x y z hle
        by_contra hn
        have hh := h.add_lt z y x hn
        apply hh
        change A.le (A.add x y) (A.add x z) at hle
        simpa only [h.add_comm] using hle
      zero_le_one := h.zero_le A.one
      exists_pair_ne := ⟨A.zero, A.one, h.zero_ne_one⟩
      mul_lt_mul_of_pos_left := by
        intro z hz x y hxy
        exact lt_of_not_ge (h.mul_lt x y z (not_le_of_gt hz) (not_le_of_gt hxy))
      mul_lt_mul_of_pos_right := by
        intro z hz x y hxy
        apply lt_of_not_ge
        change ¬A.le (A.mul y z) (A.mul x z)
        rw [h.mul_comm y z, h.mul_comm x z]
        exact h.mul_lt x y z (not_le_of_gt hz) (not_le_of_gt hxy) }
  letI : CanonicallyOrderedAdd M :=
    { exists_add_of_le := by
        intro x y hxy
        obtain ⟨z, hz⟩ := (h.add_witness x y).mp hxy
        exact ⟨z, hz.symm⟩
      le_add_self := by
        intro x y
        apply (h.add_witness _ _).mpr
        exact ⟨y, h.add_comm _ _⟩
      le_self_add := by
        intro x y
        exact (h.add_witness _ _).mpr ⟨y, rfl⟩ }
  letI : SuccAddOrder M :=
    { SuccOrder.ofSuccLeIff (fun x : M ↦ x + 1) (by
        intro x y
        exact (h.successor x y).trans (not_le (a := y) (b := x))) with
      succ_eq_add_one := fun _ ↦ rfl }
  exact
    { toCommSemiring := inferInstance
      toLinearOrder := inferInstance
      toIsStrictOrderedRing := inferInstance
      toCanonicallyOrderedAdd := inferInstance
      toSuccAddOrder := inferInstance
      exp2 := A.exp2
      exp2_zero := h.exp_zero
      exp2_succ := h.exp_succ
      exp2_add := h.exp_add
      exp2_mono := fun _ _ hxy ↦ h.exp_mono _ _ hxy
      lt_exp2 := fun x ↦ lt_of_not_ge (h.exp_growth x) }

theorem evalTerm_expArith (h : A.Laws) {m : ℕ} (t : L2Term m) (v : Fin m → M) :
    letI := h.expArith
    t.eval v = A.evalTerm v t := by
  let := h.expArith
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => exact congrArg₂ A.add iht ihs
  | mul t s iht ihs => exact congrArg₂ A.mul iht ihs
  | exp2 t iht => exact congrArg A.exp2 iht

theorem holdsWith_expArith (h : A.Laws) {m k : ℕ} (φ : L2Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) :
    letI := h.expArith
    φ.Holds v S ↔ A.HoldsWith φ v S := by
  let := h.expArith
  induction φ with
  | falsum => rfl
  | eq t s => simp only [L2Formula.holds_eq, HoldsWith, A.evalTerm_expArith h]
  | le t s => simp only [L2Formula.holds_le, HoldsWith, A.evalTerm_expArith h]; rfl
  | mem i t => simp only [L2Formula.holds_mem, HoldsWith, A.evalTerm_expArith h]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S

theorem holds_expArith (h : A.Laws) {m : ℕ} (φ : FOFormula m) (v : Fin m → M) :
    letI := h.expArith
    FOHolds φ v ↔ A.Holds φ v :=
  A.holdsWith_expArith h φ v Fin.elim0

end RawArithmetic
end Pigeonhole_Principle.FirstOrderProof
