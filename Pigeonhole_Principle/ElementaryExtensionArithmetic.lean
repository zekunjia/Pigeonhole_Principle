module

public import Pigeonhole_Principle.ElementaryExtensionRepresentatives
public import Pigeonhole_Principle.CodedUltrapowerGerms
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.Subsemiring.Basic

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.ElementaryExtension

open ExpArith

universe u

variable {M : Type u} [ExpArith M] (U : Ultrafilter M)

def IsRepresented (x : ArithGerm (M := M) U) : Prop :=
  ∃ r : Representative M, ArithGerm.ofFunction U r.eval = x

theorem isRepresented_add {x y : ArithGerm (M := M) U}
    (hx : IsRepresented U x) (hy : IsRepresented U y) : IsRepresented U (x + y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r.add s, rfl⟩

theorem isRepresented_mul {x y : ArithGerm (M := M) U}
    (hx : IsRepresented U x) (hy : IsRepresented U y) : IsRepresented U (x * y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r.mul s, rfl⟩

theorem isRepresented_exp2 {x : ArithGerm (M := M) U}
    (hx : IsRepresented U x) : IsRepresented U (ExpArith.exp2 x) := by
  obtain ⟨r, rfl⟩ := hx
  exact ⟨r.exp2, rfl⟩

def subsemiring : Subsemiring (ArithGerm (M := M) U) where
  carrier := {x | IsRepresented U x}
  zero_mem' := ⟨Representative.constant 0, rfl⟩
  one_mem' := ⟨Representative.constant 1, rfl⟩
  add_mem' := isRepresented_add U
  mul_mem' := isRepresented_mul U

abbrev Carrier := subsemiring U

def ofRep (r : Representative M) : Carrier U :=
  ⟨ArithGerm.ofFunction U r.eval, r, rfl⟩

theorem ofRep_surjective : Function.Surjective (ofRep U) := by
  rintro ⟨x, r, rfl⟩
  exact ⟨r, rfl⟩

instance [Countable M] : Countable (Carrier U) := (ofRep_surjective U).countable

def embed (a : M) : Carrier U := ofRep U (Representative.constant a)
def diagonal : Carrier U := ofRep U Representative.diagonal

instance : LinearOrder (Carrier U) := inferInstanceAs
  (LinearOrder {x : ArithGerm (M := M) U // x ∈ subsemiring U})

instance : IsStrictOrderedRing (Carrier U) :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) Iff.rfl Iff.rfl

instance : ExistsAddOfLE (Carrier U) where
  exists_add_of_le {x y} hxy := by
    obtain ⟨r, hr⟩ := x.2
    obtain ⟨s, hs⟩ := y.2
    let z := ofRep U (s.sub r)
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change y.1 = x.1 + z.1
    rw [← hr, ← hs]
    apply (ArithGerm.ofFunction_eq_iff U).mpr
    have he : ∀ᶠ i in (U : Filter M), r.eval i ≤ s.eval i := by
      change x.1 ≤ y.1 at hxy
      rwa [← hr, ← hs, ArithGerm.ofFunction_le_iff] at hxy
    exact he.mono fun _ hi ↦ (add_subM_cancel hi).symm

instance : CanonicallyOrderedAdd (Carrier U) where
  le_add_self _ _ := le_add_self (α := ArithGerm (M := M) U)
  le_self_add _ _ := le_self_add (α := ArithGerm (M := M) U)

instance : SuccAddOrder (Carrier U) where
  succ x := x + 1
  le_succ _ := le_self_add
  max_of_succ_le {x} h := absurd h (not_le_of_gt (lt_add_of_pos_right x zero_lt_one))
  succ_le_of_lt {x y} h := ExpArith.add_one_le_iff.mpr (show x.1 < y.1 from h)
  succ_eq_add_one _ := rfl

instance : ExpArith (Carrier U) where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder := inferInstance
  exp2 x := ⟨exp2 x.1, isRepresented_exp2 U x.2⟩
  exp2_zero := Subtype.ext ExpArith.exp2_zero
  exp2_succ x := Subtype.ext (ExpArith.exp2_succ x.1)
  exp2_add x y := Subtype.ext (ExpArith.exp2_add x.1 y.1)
  exp2_mono x y h := show exp2 x.1 ≤ exp2 y.1 from ExpArith.exp2_mono h
  lt_exp2 x := ExpArith.lt_exp2 x.1

theorem ofRep_eq_iff (r s : Representative M) : ofRep U r = ofRep U s ↔
    ∀ᶠ i in (U : Filter M), r.eval i = s.eval i := by
  rw [Subtype.ext_iff]
  exact ArithGerm.ofFunction_eq_iff U

theorem ofRep_le_iff (r s : Representative M) : ofRep U r ≤ ofRep U s ↔
    ∀ᶠ i in (U : Filter M), r.eval i ≤ s.eval i := Iff.rfl

theorem ofRep_lt_iff (r s : Representative M) : ofRep U r < ofRep U s ↔
    ∀ᶠ i in (U : Filter M), r.eval i < s.eval i := ArithGerm.ofFunction_lt_iff U

@[simp] theorem ofRep_constant_zero : ofRep U (Representative.constant 0) = 0 := rfl
@[simp] theorem ofRep_constant_one : ofRep U (Representative.constant 1) = 1 := rfl
@[simp] theorem ofRep_add (r s : Representative M) :
    ofRep U (r.add s) = ofRep U r + ofRep U s := rfl
@[simp] theorem ofRep_mul (r s : Representative M) :
    ofRep U (r.mul s) = ofRep U r * ofRep U s := rfl
@[simp] theorem ofRep_exp2 (r : Representative M) :
    ofRep U r.exp2 = ExpArith.exp2 (ofRep U r) := rfl

def termRepresentative {m : ℕ} (t : L2Term m)
    (f : Fin m → Representative M) : Representative M :=
  match t with
  | .var j => f j
  | .zero => .constant 0
  | .one => .constant 1
  | .add s t => (termRepresentative s f).add (termRepresentative t f)
  | .mul s t => (termRepresentative s f).mul (termRepresentative t f)
  | .exp2 t => (termRepresentative t f).exp2

theorem eval_termRepresentative {m : ℕ} (t : L2Term m)
    (f : Fin m → Representative M) (i : M) :
    (termRepresentative t f).eval i = t.eval (fun j ↦ (f j).eval i) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add _ _ ihs iht => simp only [termRepresentative, Representative.eval_add, L2Term.eval_add, ihs, iht]
  | mul _ _ ihs iht => simp only [termRepresentative, Representative.eval_mul, L2Term.eval_mul, ihs, iht]
  | exp2 _ ih => simp only [termRepresentative, Representative.eval_exp2, L2Term.eval_exp2, ih]

theorem ofRep_termRepresentative {m : ℕ} (t : L2Term m)
    (f : Fin m → Representative M) :
    ofRep U (termRepresentative t f) = t.eval (fun j ↦ ofRep U (f j)) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add _ _ ihs iht => simp only [termRepresentative, ofRep_add, L2Term.eval_add, ihs, iht]
  | mul _ _ ihs iht => simp only [termRepresentative, ofRep_mul, L2Term.eval_mul, ihs, iht]
  | exp2 _ ih => simp only [termRepresentative, ofRep_exp2, L2Term.eval_exp2, ih]

end Pigeonhole_Principle.ElementaryExtension
