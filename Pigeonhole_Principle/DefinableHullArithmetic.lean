module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ElementaryCut.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: the `ElemCut` arithmetic structure and term-evaluation proof
are generalized to definable hulls with closure supplied by a Skolem presentation.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.DefinableHullDefinitions

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace SkolemPresentation

variable {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅) (a : M)

include hI0

theorem natCast_mem (k : ℕ) : S.Mem a (k : M) := by
  simpa only [L2Term.eval_natLit] using
    S.term_mem hI0 (a := a) (L2Term.natLit k : L2Term 0) Fin.elim0 (fun j ↦ Fin.elim0 j)

theorem add_mem {x y : M} (hx : S.Mem a x) (hy : S.Mem a y) : S.Mem a (x + y) := by
  apply S.term_mem hI0 (.add (.var 0) (.var 1)) ![x, y]
  intro j
  exact Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) j

theorem mul_mem {x y : M} (hx : S.Mem a x) (hy : S.Mem a y) : S.Mem a (x * y) := by
  apply S.term_mem hI0 (.mul (.var 0) (.var 1)) ![x, y]
  intro j
  exact Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) j

theorem exp2_mem {x : M} (hx : S.Mem a x) : S.Mem a (ExpArith.exp2 x) := by
  apply S.term_mem hI0 (.exp2 (.var 0)) ![x]
  exact fun j ↦ Fin.cases hx (fun k ↦ Fin.elim0 k) j

theorem exists_add_mem {x y : M} (hx : S.Mem a x) (hy : S.Mem a y) (hxy : x ≤ y) :
    ∃ d : M, S.Mem a d ∧ y = x + d := by
  let φ : FOFormula 3 := .eq (.var 0) (.add (.var 1) (.var 2))
  have hv : ∀ j : Fin 2, S.Mem a (![y, x] j) :=
    fun j ↦ Fin.cases hy (fun j ↦ Fin.cases hx (fun k ↦ Fin.elim0 k) j) j
  obtain ⟨d, hd⟩ := exists_add_of_le hxy
  obtain ⟨d', hd', hφ⟩ := S.witness hI0 ![y, x] hv φ (.of_isSigma0 (.eq _ _))
    ⟨d, by simpa [φ] using hd⟩
  exact ⟨d', hd', by simpa [φ] using hφ⟩

end SkolemPresentation

namespace DefinableHull

variable {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅) (a : M)

noncomputable instance : ExpArith (DefinableHull S hI0 a) :=
  let _ : Zero (DefinableHull S hI0 a) := ⟨⟨0, by simpa using S.natCast_mem hI0 a 0⟩⟩
  let _ : One (DefinableHull S hI0 a) := ⟨⟨1, by simpa using S.natCast_mem hI0 a 1⟩⟩
  let _ : Add (DefinableHull S hI0 a) :=
    ⟨fun x y ↦ ⟨x.1 + y.1, S.add_mem hI0 a x.2 y.2⟩⟩
  let _ : Mul (DefinableHull S hI0 a) :=
    ⟨fun x y ↦ ⟨x.1 * y.1, S.mul_mem hI0 a x.2 y.2⟩⟩
  let _ : NatCast (DefinableHull S hI0 a) := ⟨fun k ↦ ⟨(k : M), S.natCast_mem hI0 a k⟩⟩
  let _ : CommSemiring (DefinableHull S hI0 a) :=
    { add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
      zero_add x := Subtype.ext (zero_add x.1)
      add_zero x := Subtype.ext (add_zero x.1)
      nsmul := nsmulRec
      add_comm x y := Subtype.ext (add_comm x.1 y.1)
      left_distrib x y z := Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib x y z := Subtype.ext (right_distrib x.1 y.1 z.1)
      zero_mul x := Subtype.ext (zero_mul x.1)
      mul_zero x := Subtype.ext (mul_zero x.1)
      mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
      one_mul x := Subtype.ext (one_mul x.1)
      mul_one x := Subtype.ext (mul_one x.1)
      npow := npowRec
      mul_comm x y := Subtype.ext (mul_comm x.1 y.1)
      natCast_zero := Subtype.ext Nat.cast_zero
      natCast_succ k := Subtype.ext (Nat.cast_succ k) }
  let _ : LinearOrder (DefinableHull S hI0 a) :=
    { le x y := x.1 ≤ y.1
      lt x y := x.1 < y.1
      le_refl x := le_refl x.1
      le_trans _ _ _ := le_trans
      lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
      le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
      le_total x y := le_total x.1 y.1
      toDecidableLE := Classical.decRel _ }
  let _ : IsStrictOrderedRing (DefinableHull S hI0 a) :=
    { add_le_add_left _ _ h z := add_le_add_left (α := M) h z.1
      le_of_add_le_add_left _ _ _ h := le_of_add_le_add_left (α := M) h
      zero_le_one := (zero_le_one : (0 : M) ≤ 1)
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      mul_lt_mul_of_pos_left _ h _ _ hlt := mul_lt_mul_of_pos_left (α := M) hlt h
      mul_lt_mul_of_pos_right _ h _ _ hlt := mul_lt_mul_of_pos_right (α := M) hlt h }
  let _ : CanonicallyOrderedAdd (DefinableHull S hI0 a) :=
    { exists_add_of_le {x y} h := by
        obtain ⟨d, hd, heq⟩ := S.exists_add_mem hI0 a x.2 y.2 h
        exact ⟨⟨d, hd⟩, Subtype.ext heq⟩
      le_add_self x y := (le_add_self : x.1 ≤ y.1 + x.1)
      le_self_add x y := (le_self_add : x.1 ≤ x.1 + y.1) }
  let _ : SuccAddOrder (DefinableHull S hI0 a) :=
    { succ x := x + 1
      le_succ _ := le_self_add
      max_of_succ_le {x} h := absurd (h : x.1 + 1 ≤ x.1)
        (not_le_of_gt (ExpArith.lt_add_one x.1))
      succ_le_of_lt {x y} h := ExpArith.add_one_le_iff (M := M).mpr (h : x.1 < y.1)
      succ_eq_add_one _ := rfl }
  { toCommSemiring := inferInstance
    toLinearOrder := inferInstance
    toIsStrictOrderedRing := inferInstance
    toCanonicallyOrderedAdd := inferInstance
    toSuccAddOrder := inferInstance
    exp2 x := ⟨ExpArith.exp2 x.1, S.exp2_mem hI0 a x.2⟩
    exp2_zero := Subtype.ext ExpArith.exp2_zero
    exp2_succ x := Subtype.ext (ExpArith.exp2_succ x.1)
    exp2_add x y := Subtype.ext (ExpArith.exp2_add x.1 y.1)
    exp2_mono _ _ h := ExpArith.exp2_mono (M := M) h
    lt_exp2 x := ExpArith.lt_exp2 x.1 }

noncomputable instance : Inhabited (DefinableHull S hI0 a) := ⟨0⟩

abbrev val (x : DefinableHull S hI0 a) : M := x.1

def parameter : DefinableHull S hI0 a := ⟨a, S.parameter_mem hI0 a⟩

@[simp] theorem val_parameter : val S hI0 a (parameter S hI0 a) = a := rfl

theorem val_injective : Function.Injective (val S hI0 a) := Subtype.val_injective

@[simp] theorem val_zero : val S hI0 a 0 = 0 := rfl
@[simp] theorem val_one : val S hI0 a 1 = 1 := rfl
@[simp] theorem val_add (x y : DefinableHull S hI0 a) :
    val S hI0 a (x + y) = val S hI0 a x + val S hI0 a y := rfl
@[simp] theorem val_mul (x y : DefinableHull S hI0 a) :
    val S hI0 a (x * y) = val S hI0 a x * val S hI0 a y := rfl
@[simp] theorem val_exp2 (x : DefinableHull S hI0 a) :
    val S hI0 a (ExpArith.exp2 x) = ExpArith.exp2 (val S hI0 a x) := rfl
@[simp] theorem val_natCast (k : ℕ) : val S hI0 a (k : DefinableHull S hI0 a) = (k : M) := rfl
@[simp] theorem val_le_iff {x y : DefinableHull S hI0 a} :
    val S hI0 a x ≤ val S hI0 a y ↔ x ≤ y := Iff.rfl
@[simp] theorem val_lt_iff {x y : DefinableHull S hI0 a} :
    val S hI0 a x < val S hI0 a y ↔ x < y := Iff.rfl

theorem parameter_nonstandard (ha : ∀ k : ℕ, (k : M) < a) :
    ∀ k : ℕ, (k : DefinableHull S hI0 a) < parameter S hI0 a := ha

theorem eval_val {m : ℕ} (t : L2Term m) (v : Fin m → DefinableHull S hI0 a) :
    val S hI0 a (t.eval v) = t.eval (val S hI0 a ∘ v) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [L2Term.eval_add, val_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [L2Term.eval_mul, val_mul, ih₁, ih₂]
  | exp2 _ ih => simp only [L2Term.eval_exp2, val_exp2, ih]

end DefinableHull

end Pigeonhole_Principle
