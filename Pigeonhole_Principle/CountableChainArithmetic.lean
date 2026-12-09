module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section

namespace Pigeonhole_Principle

universe u

structure ArithmeticChain (k : ℕ) where
  Model : ℕ → Type u
  arith : ∀ i, ExpArith (Model i)
  transition : ∀ i j, i ≤ j → Model i → Model j
  self : ∀ i x, transition i i le_rfl x = x
  comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) x,
    transition j l hjl (transition i j hij x) = transition i l (hij.trans hjl) x
  elementary : ∀ i j h,
    @IsSigmaElementary (Model i) (Model j) (arith i) (arith j) k (transition i j h)

attribute [instance] ArithmeticChain.arith

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)

def hom (i j : ℕ) (h : i ≤ j) : C.Model i →+* C.Model j where
  toFun := C.transition i j h
  map_one' := IsSigmaElementary.map_one (C.elementary i j h)
  map_mul' := IsSigmaElementary.map_mul (C.elementary i j h)
  map_zero' := IsSigmaElementary.map_zero (C.elementary i j h)
  map_add' := IsSigmaElementary.map_add (C.elementary i j h)

instance : DirectedSystem C.Model (C.hom · · ·) where
  map_self {i} x := C.self i x
  map_map {l j i} hij hjl x := C.comp i j l hij hjl x

abbrev Limit := DirectLimit C.Model C.hom

abbrev of (i : ℕ) (x : C.Model i) : C.Limit := ⟦⟨i, x⟩⟧

theorem of_transition (i j : ℕ) (h : i ≤ j) (x : C.Model i) :
    C.of j (C.transition i j h x) = C.of i x :=
  DirectLimit.mk_apply i j x h

theorem of_injective (i : ℕ) : Function.Injective (C.of i) :=
  DirectLimit.mk_injective C.hom (fun i j h ↦ IsSigmaElementary.injective (C.elementary i j h)) i

theorem exists_of (x : C.Limit) : ∃ i a, C.of i a = x := by
  obtain ⟨i, a, h⟩ := DirectLimit.exists_eq_mk C.hom x
  exact ⟨i, a, h.symm⟩

theorem of_zero (i : ℕ) : C.of i 0 = 0 := (DirectLimit.zero_def i).symm
theorem of_one (i : ℕ) : C.of i 1 = 1 := (DirectLimit.one_def i).symm
theorem of_add (i : ℕ) (x y : C.Model i) : C.of i (x + y) = C.of i x + C.of i y :=
  (DirectLimit.add_def i x y).symm
theorem of_mul (i : ℕ) (x y : C.Model i) : C.of i (x * y) = C.of i x * C.of i y :=
  (DirectLimit.mul_def i x y).symm

noncomputable instance : LE C.Limit where
  le := DirectLimit.lift₂ C.hom C.hom (fun _ x y ↦ x ≤ y)
    (fun i j h x y ↦ propext (IsSigmaElementary.le_iff (C.elementary i j h) x y))

theorem of_le_of (i : ℕ) (x y : C.Model i) : C.of i x ≤ C.of i y ↔ x ≤ y := by
  change DirectLimit.lift₂ _ _ _ _ _ _ ↔ _
  rw [DirectLimit.lift₂_def]

noncomputable instance : PartialOrder C.Limit where
  le_refl := DirectLimit.induction C.hom (fun i x ↦ (C.of_le_of i x x).mpr le_rfl)
  le_trans := DirectLimit.induction₃ C.hom (fun i x y z hxy hyz ↦
    (C.of_le_of i x z).mpr ((C.of_le_of i x y).mp hxy |>.trans ((C.of_le_of i y z).mp hyz)))
  le_antisymm := DirectLimit.induction₂ C.hom (fun i x y hxy hyx ↦
    congrArg (C.of i) (le_antisymm ((C.of_le_of i x y).mp hxy) ((C.of_le_of i y x).mp hyx)))

noncomputable instance : LinearOrder C.Limit where
  le_total := DirectLimit.induction₂ C.hom (fun i x y ↦
    (le_total x y).imp ((C.of_le_of i x y).mpr) ((C.of_le_of i y x).mpr))
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

theorem of_lt_of (i : ℕ) (x y : C.Model i) : C.of i x < C.of i y ↔ x < y := by
  simp only [lt_iff_le_not_ge, C.of_le_of]

noncomputable instance : IsStrictOrderedRing C.Limit where
  add_le_add_left a b h c := by
    revert h
    exact DirectLimit.induction₃ C.hom (fun i a b c hab ↦ by
      rw [← C.of_add, ← C.of_add, C.of_le_of]
      exact add_le_add ((C.of_le_of i a b).mp hab) (le_refl c)) a b c
  le_of_add_le_add_left a b c h := by
    revert h
    exact DirectLimit.induction₃ C.hom (fun i a b c h ↦ by
      rw [← C.of_add, ← C.of_add, C.of_le_of] at h
      exact (C.of_le_of i b c).mpr (le_of_add_le_add_left h)) a b c
  zero_le_one := by rw [← C.of_zero 0, ← C.of_one 0, C.of_le_of]; exact zero_le_one
  exists_pair_ne := ⟨C.of 0 0, C.of 0 1, fun h ↦ zero_ne_one (C.of_injective 0 h)⟩
  mul_lt_mul_of_pos_left {a} ha {b c} hbc := by
    revert ha hbc
    exact DirectLimit.induction₃ C.hom (fun i a b c ha hbc ↦ by
      rw [← C.of_zero i, C.of_lt_of] at ha
      rw [← C.of_mul, ← C.of_mul, C.of_lt_of]
      exact mul_lt_mul_of_pos_left ((C.of_lt_of i b c).mp hbc) ha) a b c
  mul_lt_mul_of_pos_right {a} ha {b c} hbc := by
    revert ha hbc
    exact DirectLimit.induction₃ C.hom (fun i a b c ha hbc ↦ by
      rw [← C.of_zero i, C.of_lt_of] at ha
      rw [← C.of_mul, ← C.of_mul, C.of_lt_of]
      exact mul_lt_mul_of_pos_right ((C.of_lt_of i b c).mp hbc) ha) a b c

noncomputable instance : CanonicallyOrderedAdd C.Limit where
  exists_add_of_le {a b} h := by
    revert h
    exact DirectLimit.induction₂ C.hom (fun i x y h ↦ by
      obtain ⟨z, hz⟩ := exists_add_of_le ((C.of_le_of i x y).mp h)
      exact ⟨C.of i z, by rw [← C.of_add, hz]⟩) a b
  le_add_self := DirectLimit.induction₂ C.hom (fun i x y ↦ by
    rw [← C.of_add, C.of_le_of]
    exact le_add_self)
  le_self_add := DirectLimit.induction₂ C.hom (fun i x y ↦ by
    rw [← C.of_add, C.of_le_of]
    exact le_self_add)

noncomputable instance : SuccAddOrder C.Limit where
  succ x := x + 1
  le_succ := DirectLimit.induction C.hom (fun i x ↦ by
    rw [← C.of_one i, ← C.of_add, C.of_le_of]
    exact le_self_add)
  max_of_succ_le {x} h := by
    have hx : x < x + 1 := lt_add_of_pos_right x zero_lt_one
    exact (not_le_of_gt hx h).elim
  succ_le_of_lt {a b} h := by
    revert h
    exact DirectLimit.induction₂ C.hom (fun i x y h ↦ by
      rw [← C.of_one i, ← C.of_add, C.of_le_of]
      exact ExpArith.add_one_le_iff.mpr ((C.of_lt_of i x y).mp h)) a b
  succ_eq_add_one _ := rfl

def limitExp2 : C.Limit → C.Limit :=
  DirectLimit.map C.hom C.hom (fun _ ↦ ExpArith.exp2)
    (fun i j h x ↦ IsSigmaElementary.map_exp2 (C.elementary i j h) x)

theorem limitExp2_of (i : ℕ) (x : C.Model i) :
    C.limitExp2 (C.of i x) = C.of i (ExpArith.exp2 x) := rfl

noncomputable instance : ExpArith C.Limit where
  exp2 := C.limitExp2
  exp2_zero := by
    rw [← C.of_zero 0, C.limitExp2_of, ExpArith.exp2_zero, C.of_one]
  exp2_succ := DirectLimit.induction C.hom (fun i x ↦ by
    rw [← C.of_one i, ← C.of_add, C.limitExp2_of, C.limitExp2_of,
      ExpArith.exp2_succ, C.of_add])
  exp2_add := DirectLimit.induction₂ C.hom (fun i x y ↦ by
    rw [← C.of_add, C.limitExp2_of, C.limitExp2_of, C.limitExp2_of,
      ExpArith.exp2_add, C.of_mul])
  exp2_mono := DirectLimit.induction₂ C.hom (fun i x y h ↦ by
    rw [C.limitExp2_of, C.limitExp2_of, C.of_le_of]
    exact ExpArith.exp2_mono ((C.of_le_of i x y).mp h))
  lt_exp2 := DirectLimit.induction C.hom (fun i x ↦ by
    rw [C.limitExp2_of, C.of_lt_of]
    exact ExpArith.lt_exp2 x)

theorem of_exp2 (i : ℕ) (x : C.Model i) :
    C.of i (ExpArith.exp2 x) = ExpArith.exp2 (C.of i x) := rfl

theorem of_eval (i : ℕ) {m : ℕ} (t : L2Term m) (v : Fin m → C.Model i) :
    C.of i (t.eval v) = t.eval (C.of i ∘ v) := by
  induction t with
  | var _ => rfl
  | zero => exact C.of_zero i
  | one => exact C.of_one i
  | add s t ihs iht => simp only [L2Term.eval_add, C.of_add, ihs, iht]
  | mul s t ihs iht => simp only [L2Term.eval_mul, C.of_mul, ihs, iht]
  | exp2 t ih => simp only [L2Term.eval_exp2, C.of_exp2, ih]

instance [∀ i, Countable (C.Model i)] : Countable C.Limit := by
  change Countable (Quotient (DirectLimit.setoid C.hom))
  infer_instance

end ArithmeticChain

end Pigeonhole_Principle
