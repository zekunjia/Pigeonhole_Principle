module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ElementaryCut.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptation: `ElemCut.eval_val` is generalized to the subtype inclusion
of a countable elementary hull in an arbitrary `ExpArith` model.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.ElementaryExtensionRepresentatives
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.Subsemiring.Basic

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.CountableElementaryHull

open ExpArith

universe u

variable {M : Type u} [ExpArith M] (a : M)

abbrev Tree := ElementaryExtension.Representative ℕ

def operation : (s : ElementaryExtension.Symbol ℕ) → (Fin s.arity → M) → M
  | .constant n, _ => n
  | .diagonal, _ => a
  | .add, f => f 0 + f 1
  | .mul, f => f 0 * f 1
  | .sub, f => subM (f 0) (f 1)
  | .exp2, f => exp2 (f 0)
  | .witness _ φ, f => ElementaryExtension.Representative.chooseWitness φ f

def eval (r : Tree) : M := WType.elim M (fun s ↦ operation a s.1 s.2) r

@[simp] theorem eval_constant (n : ℕ) :
    eval a (ElementaryExtension.Representative.constant n) = (n : M) := rfl

@[simp] theorem eval_diagonal :
    eval a (ElementaryExtension.Representative.diagonal : Tree) = a := rfl

@[simp] theorem eval_add (r s : Tree) :
    eval a (r.add s) = eval a r + eval a s := rfl

@[simp] theorem eval_mul (r s : Tree) :
    eval a (r.mul s) = eval a r * eval a s := rfl

@[simp] theorem eval_sub (r s : Tree) :
    eval a (r.sub s) = subM (eval a r) (eval a s) := rfl

@[simp] theorem eval_exp2 (r : Tree) :
    eval a r.exp2 = exp2 (eval a r) := rfl

@[simp] theorem eval_witness {m : ℕ} (φ : FOFormula (m + 1)) (f : Fin m → Tree) :
    eval a (ElementaryExtension.Representative.witness φ f) =
      ElementaryExtension.Representative.chooseWitness φ (eval a ∘ f) := rfl

def subsemiring : Subsemiring M where
  carrier := Set.range (eval a)
  zero_mem' := ⟨ElementaryExtension.Representative.constant 0, Nat.cast_zero⟩
  one_mem' := ⟨ElementaryExtension.Representative.constant 1, Nat.cast_one⟩
  add_mem' := by
    rintro x y ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r.add s, rfl⟩
  mul_mem' := by
    rintro x y ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r.mul s, rfl⟩

abbrev Carrier := subsemiring a

def ofTree (r : Tree) : Carrier a := ⟨eval a r, r, rfl⟩

theorem ofTree_surjective : Function.Surjective (ofTree a) := by
  rintro ⟨x, r, rfl⟩
  exact ⟨r, rfl⟩

instance : Countable (Carrier a) := (ofTree_surjective a).countable

def parameter : Carrier a := ofTree a ElementaryExtension.Representative.diagonal

instance : LinearOrder (Carrier a) :=
  inferInstanceAs (LinearOrder {x : M // x ∈ subsemiring a})

instance : IsStrictOrderedRing (Carrier a) :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) Iff.rfl Iff.rfl

instance : ExistsAddOfLE (Carrier a) where
  exists_add_of_le {x y} hxy := by
    obtain ⟨r, hr⟩ := x.2
    obtain ⟨s, hs⟩ := y.2
    refine ⟨ofTree a (s.sub r), Subtype.ext ?_⟩
    change y.val = x.val + subM (eval a s) (eval a r)
    rw [hr, hs]
    exact (add_subM_cancel (show x.val ≤ y.val from hxy)).symm

instance : CanonicallyOrderedAdd (Carrier a) where
  le_add_self _ _ := le_add_self (α := M)
  le_self_add _ _ := le_self_add (α := M)

instance : SuccAddOrder (Carrier a) where
  succ x := x + 1
  le_succ _ := le_self_add
  max_of_succ_le {x} h := absurd h (not_le_of_gt (lt_add_of_pos_right x zero_lt_one))
  succ_le_of_lt {x y} h := add_one_le_iff.mpr (show x.val < y.val from h)
  succ_eq_add_one _ := rfl

theorem exp2_mem (x : Carrier a) : exp2 x.val ∈ subsemiring a := by
  obtain ⟨r, hr⟩ := x.2
  exact ⟨r.exp2, congrArg exp2 hr⟩

instance : ExpArith (Carrier a) where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder := inferInstance
  exp2 x := ⟨exp2 x.val, exp2_mem a x⟩
  exp2_zero := Subtype.ext ExpArith.exp2_zero
  exp2_succ x := Subtype.ext (ExpArith.exp2_succ x.val)
  exp2_add x y := Subtype.ext (ExpArith.exp2_add x.val y.val)
  exp2_mono _ _ h := ExpArith.exp2_mono (M := M) h
  lt_exp2 x := ExpArith.lt_exp2 x.val

abbrev val (x : Carrier a) : M := x.val

@[simp] theorem val_parameter : val a (parameter a) = a := rfl
@[simp] theorem val_zero : val a 0 = 0 := rfl
@[simp] theorem val_one : val a 1 = 1 := rfl
@[simp] theorem val_add (x y : Carrier a) : val a (x + y) = val a x + val a y := rfl
@[simp] theorem val_mul (x y : Carrier a) : val a (x * y) = val a x * val a y := rfl
@[simp] theorem val_exp2 (x : Carrier a) : val a (exp2 x) = exp2 (val a x) := rfl
@[simp] theorem val_natCast (n : ℕ) : val a (n : Carrier a) = (n : M) := rfl

theorem val_injective : Function.Injective (val a) := Subtype.val_injective

theorem eval_val {m : ℕ} (t : L2Term m) (v : Fin m → Carrier a) :
    val a (t.eval v) = t.eval (val a ∘ v) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [L2Term.eval_add, val_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [L2Term.eval_mul, val_mul, ih₁, ih₂]
  | exp2 _ ih => simp only [L2Term.eval_exp2, val_exp2, ih]

theorem witness {m : ℕ} (φ : FOFormula (m + 1)) (v : Fin m → Carrier a)
    (hex : ∃ z : M, FOHolds φ (Fin.snoc (val a ∘ v) z)) :
    ∃ z : Carrier a, FOHolds φ (Fin.snoc (val a ∘ v) (val a z)) := by
  choose f hf using fun j ↦ ofTree_surjective a (v j)
  have hval : eval a ∘ f = val a ∘ v := by
    funext j
    exact congrArg (val a) (hf j)
  refine ⟨ofTree a (ElementaryExtension.Representative.witness φ f), ?_⟩
  change FOHolds φ (Fin.snoc (val a ∘ v)
    (ElementaryExtension.Representative.chooseWitness φ (eval a ∘ f)))
  rw [hval]
  exact ElementaryExtension.Representative.chooseWitness_spec φ _ hex

end Pigeonhole_Principle.CountableElementaryHull
