module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ElementaryCut.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptation: `HyperNat.instExpArithHyperNat` is generalized to arbitrary
`ExpArith` models, index types, and ultrafilters.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.CodedChoice
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace Pigeonhole_Principle

universe u v

variable {M : Type u} [ExpArith M] {ι : Type v}

def ArithGerm (U : Ultrafilter ι) : Type (max u v) :=
  Filter.Germ (U : Filter ι) M

namespace ArithGerm

variable (U : Ultrafilter ι)

def ofFunction (f : ι → M) : ArithGerm (M := M) U :=
  (f : Filter.Germ (U : Filter ι) M)

omit [ExpArith M] in
theorem ofFunction_eq_iff {f g : ι → M} :
    ofFunction U f = ofFunction U g ↔ ∀ᶠ i in (U : Filter ι), f i = g i :=
  Filter.Germ.coe_eq

noncomputable instance : ExpArith (ArithGerm (M := M) U) := by
  let _ : CommSemiring (ArithGerm (M := M) U) :=
    inferInstanceAs (CommSemiring (Filter.Germ (U : Filter ι) M))
  let _ : PartialOrder (ArithGerm (M := M) U) :=
    inferInstanceAs (PartialOrder (Filter.Germ (U : Filter ι) M))
  let _ : ExistsAddOfLE (ArithGerm (M := M) U) :=
    inferInstanceAs (ExistsAddOfLE (Filter.Germ (U : Filter ι) M))
  have hlt_iff : ∀ {f g : ι → M}, ofFunction U f < ofFunction U g ↔
      ∀ᶠ i in (U : Filter ι), f i < g i := by
    intro f g
    rw [lt_iff_le_not_ge]
    change (∀ᶠ i in (U : Filter ι), f i ≤ g i) ∧
      ¬ (∀ᶠ i in (U : Filter ι), g i ≤ f i) ↔ _
    rw [← Ultrafilter.eventually_not (f := U), ← Filter.eventually_and]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦
      (lt_iff_le_not_ge).symm)
  let _ : LinearOrder (ArithGerm (M := M) U) :=
    { (inferInstance : PartialOrder (ArithGerm (M := M) U)) with
      le_total x y := Filter.Germ.inductionOn₂ x y fun f g ↦
        (Ultrafilter.eventually_or (f := U)).mp
          (Filter.Eventually.of_forall fun i ↦ le_total (f i) (g i))
      toDecidableLE := Classical.decRel _ }
  let _ : IsStrictOrderedRing (ArithGerm (M := M) U) :=
    { add_le_add_left x y h z := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦
          add_le_add hn le_rfl) h
      le_of_add_le_add_left x y z h := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦
          le_of_add_le_add_left hn) h
      zero_le_one := Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ ↦ zero_le)
      exists_pair_ne := ⟨0, 1, fun h ↦ by
        obtain ⟨_, hn⟩ := (ofFunction_eq_iff U).mp h |>.exists
        exact zero_ne_one hn⟩
      mul_lt_mul_of_pos_left x hx y z hyz := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ h1 h2 ↦ hlt_iff.mpr <|
          (hlt_iff.mp h1).mp <| (hlt_iff.mp h2).mono fun _ ↦
            mul_lt_mul_of_pos_left) hx hyz
      mul_lt_mul_of_pos_right x hx y z hyz := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ h1 h2 ↦ hlt_iff.mpr <|
          (hlt_iff.mp h1).mp <| (hlt_iff.mp h2).mono fun _ ↦
            mul_lt_mul_of_pos_right) hx hyz }
  let _ : CanonicallyOrderedAdd (ArithGerm (M := M) U) :=
    { le_add_self x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦
        Filter.Eventually.of_forall fun _ ↦ le_add_self
      le_self_add x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦
        Filter.Eventually.of_forall fun _ ↦ le_self_add }
  let _ : SuccAddOrder (ArithGerm (M := M) U) :=
    { succ x := x + 1
      le_succ _ := le_self_add
      max_of_succ_le {x} h :=
        absurd h (not_le_of_gt (lt_add_of_pos_right x
          (zero_lt_one : (0 : ArithGerm (M := M) U) < 1)))
      succ_le_of_lt {x y} hlt := Filter.Germ.inductionOn₂ x y
        (fun _ _ h ↦ (hlt_iff.mp h).mono fun _ hn ↦
          ExpArith.add_one_le_iff.mpr hn) hlt
      succ_eq_add_one _ := rfl }
  exact
    { toCommSemiring := inferInstance
      toLinearOrder := inferInstance
      toIsStrictOrderedRing := inferInstance
      toCanonicallyOrderedAdd := inferInstance
      toSuccAddOrder := inferInstance
      exp2 := Filter.Germ.map ExpArith.exp2
      exp2_zero := (ofFunction_eq_iff U).mpr
        (Filter.Eventually.of_forall fun _ ↦ ExpArith.exp2_zero)
      exp2_succ x := Filter.Germ.inductionOn x fun _ ↦
        (ofFunction_eq_iff U).mpr
          (Filter.Eventually.of_forall fun _ ↦ ExpArith.exp2_succ _)
      exp2_add x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦
        (ofFunction_eq_iff U).mpr
          (Filter.Eventually.of_forall fun _ ↦ ExpArith.exp2_add _ _)
      exp2_mono x y h := Filter.Germ.inductionOn₂ x y
        (fun _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦
          ExpArith.exp2_mono hn) h
      lt_exp2 x := Filter.Germ.inductionOn x fun _ ↦
        hlt_iff.mpr (Filter.Eventually.of_forall fun _ ↦ ExpArith.lt_exp2 _) }

@[simp] theorem ofFunction_le_iff {f g : ι → M} :
    ofFunction U f ≤ ofFunction U g ↔ ∀ᶠ i in (U : Filter ι), f i ≤ g i :=
  Iff.rfl

@[simp] theorem ofFunction_lt_iff {f g : ι → M} :
    ofFunction U f < ofFunction U g ↔ ∀ᶠ i in (U : Filter ι), f i < g i := by
  rw [lt_iff_le_not_ge, ofFunction_le_iff, ofFunction_le_iff,
    ← Ultrafilter.eventually_not (f := U), ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦
    (lt_iff_le_not_ge).symm)

@[simp] theorem ofFunction_zero : ofFunction U (fun _ ↦ (0 : M)) = 0 := rfl
@[simp] theorem ofFunction_one : ofFunction U (fun _ ↦ (1 : M)) = 1 := rfl
@[simp] theorem ofFunction_add (f g : ι → M) :
    ofFunction U (fun i ↦ f i + g i) = ofFunction U f + ofFunction U g := rfl
@[simp] theorem ofFunction_mul (f g : ι → M) :
    ofFunction U (fun i ↦ f i * g i) = ofFunction U f * ofFunction U g := rfl
@[simp] theorem exp2_ofFunction (f : ι → M) :
    ExpArith.exp2 (ofFunction U f) = ofFunction U (fun i ↦ ExpArith.exp2 (f i)) := rfl

end ArithGerm

end Pigeonhole_Principle
