module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ElementaryCut.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: the `ElemCut` arithmetic structure, term evaluation, and
bounded-formula transfer proofs are generalized to cofinal hulls.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.Cuts
public import Pigeonhole_Principle.PreservationTasks

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

def CofinalHull (_he : IsSigmaElementary 0 e) : Type u :=
  {x : N // ∃ b : M, x ≤ e b}

namespace CofinalHull

variable (he : IsSigmaElementary 0 e)

@[ext] theorem ext {x y : CofinalHull he} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

theorem mem_of_le {x : CofinalHull he} {y : N} (h : y ≤ x.1) :
    ∃ b : M, y ≤ e b :=
  let ⟨b, hb⟩ := x.2
  ⟨b, h.trans hb⟩

noncomputable instance : ExpArith (CofinalHull he) :=
  let _ : Zero (CofinalHull he) := ⟨⟨0, 0, by rw [he.map_zero]⟩⟩
  let _ : One (CofinalHull he) := ⟨⟨1, 1, by rw [he.map_one]⟩⟩
  let _ : Add (CofinalHull he) := ⟨fun x y ↦ ⟨x.1 + y.1, by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    exact ⟨a + b, by rw [he.map_add]; exact add_le_add ha hb⟩⟩⟩
  let _ : Mul (CofinalHull he) := ⟨fun x y ↦ ⟨x.1 * y.1, by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    exact ⟨a * b, by rw [he.map_mul]; exact mul_le_mul ha hb zero_le zero_le⟩⟩⟩
  let _ : NatCast (CofinalHull he) := ⟨fun n ↦ ⟨(n : N), (n : M), by rw [he.map_natCast]⟩⟩
  let _ : CommSemiring (CofinalHull he) :=
    { add_assoc a b c := ext he (add_assoc a.1 b.1 c.1)
      zero_add a := ext he (zero_add a.1)
      add_zero a := ext he (add_zero a.1)
      nsmul := nsmulRec
      add_comm a b := ext he (add_comm a.1 b.1)
      left_distrib a b c := ext he (left_distrib a.1 b.1 c.1)
      right_distrib a b c := ext he (right_distrib a.1 b.1 c.1)
      zero_mul a := ext he (zero_mul a.1)
      mul_zero a := ext he (mul_zero a.1)
      mul_assoc a b c := ext he (mul_assoc a.1 b.1 c.1)
      one_mul a := ext he (one_mul a.1)
      mul_one a := ext he (mul_one a.1)
      npow := npowRec
      mul_comm a b := ext he (mul_comm a.1 b.1)
      natCast_zero := ext he Nat.cast_zero
      natCast_succ n := ext he (Nat.cast_succ n) }
  let _ : LinearOrder (CofinalHull he) :=
    { le x y := x.1 ≤ y.1
      lt x y := x.1 < y.1
      le_refl x := le_refl x.1
      le_trans _ _ _ := le_trans
      lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
      le_antisymm _ _ h₁ h₂ := ext he (le_antisymm h₁ h₂)
      le_total x y := le_total x.1 y.1
      toDecidableLE := Classical.decRel _ }
  let _ : IsStrictOrderedRing (CofinalHull he) :=
    { add_le_add_left _ _ h c := add_le_add_left (α := N) h c.1
      le_of_add_le_add_left _ _ _ h := le_of_add_le_add_left (α := N) h
      zero_le_one := (zero_le_one : (0 : N) ≤ 1)
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      mul_lt_mul_of_pos_left _ h _ _ hlt := mul_lt_mul_of_pos_left (α := N) hlt h
      mul_lt_mul_of_pos_right _ h _ _ hlt := mul_lt_mul_of_pos_right (α := N) hlt h }
  let _ : CanonicallyOrderedAdd (CofinalHull he) :=
    { exists_add_of_le {x y} h := by
        obtain ⟨d, hd⟩ := exists_add_of_le (α := N) h
        exact ⟨⟨d, mem_of_le he (by rw [hd]; exact le_add_self)⟩, ext he hd⟩
      le_add_self x y := (le_add_self : x.1 ≤ y.1 + x.1)
      le_self_add x y := (le_self_add : x.1 ≤ x.1 + y.1) }
  let _ : SuccAddOrder (CofinalHull he) :=
    { succ x := x + 1
      le_succ _ := le_self_add
      max_of_succ_le {x} h := absurd (h : x.1 + 1 ≤ x.1)
        (not_le_of_gt (ExpArith.lt_add_one x.1))
      succ_le_of_lt {x y} h := ExpArith.add_one_le_iff (M := N).mpr (h : x.1 < y.1)
      succ_eq_add_one _ := rfl }
  { toCommSemiring := inferInstance
    toLinearOrder := inferInstance
    toIsStrictOrderedRing := inferInstance
    toCanonicallyOrderedAdd := inferInstance
    toSuccAddOrder := inferInstance
    exp2 x := ⟨ExpArith.exp2 x.1, by
      obtain ⟨b, hb⟩ := x.2
      exact ⟨ExpArith.exp2 b, by rw [he.map_exp2]; exact ExpArith.exp2_mono hb⟩⟩
    exp2_zero := ext he ExpArith.exp2_zero
    exp2_succ x := ext he (ExpArith.exp2_succ x.1)
    exp2_add x y := ext he (ExpArith.exp2_add x.1 y.1)
    exp2_mono _ _ h := ExpArith.exp2_mono (M := N) h
    lt_exp2 x := ExpArith.lt_exp2 x.1 }

noncomputable instance : Inhabited (CofinalHull he) := ⟨0⟩

instance [Countable N] : Countable (CofinalHull he) :=
  inferInstanceAs (Countable {x : N // ∃ b : M, x ≤ e b})

abbrev val (x : CofinalHull he) : N := x.1

def embed (x : M) : CofinalHull he := ⟨e x, x, le_rfl⟩

@[simp] theorem val_embed (x : M) : val he (embed he x) = e x := rfl

theorem val_injective : Function.Injective (val he) := Subtype.val_injective

theorem embed_injective : Function.Injective (embed he) :=
  fun _ _ h ↦ he.injective (congrArg (val he) h)

@[simp] theorem val_zero : val he 0 = 0 := rfl
@[simp] theorem val_one : val he 1 = 1 := rfl
@[simp] theorem val_add (x y : CofinalHull he) : val he (x + y) = val he x + val he y := rfl
@[simp] theorem val_mul (x y : CofinalHull he) : val he (x * y) = val he x * val he y := rfl
@[simp] theorem val_exp2 (x : CofinalHull he) :
    val he (ExpArith.exp2 x) = ExpArith.exp2 (val he x) := rfl
@[simp] theorem val_natCast (k : ℕ) : val he (k : CofinalHull he) = (k : N) := rfl
@[simp] theorem val_le_iff {x y : CofinalHull he} : val he x ≤ val he y ↔ x ≤ y := Iff.rfl
@[simp] theorem val_lt_iff {x y : CofinalHull he} : val he x < val he y ↔ x < y := Iff.rfl

theorem initial {x : CofinalHull he} {y : N} (hy : y ≤ val he x) :
    ∃ z : CofinalHull he, val he z = y :=
  ⟨⟨y, mem_of_le he hy⟩, rfl⟩

theorem cofinal : IsCofinalMap (embed he) := by
  intro x
  obtain ⟨b, hb⟩ := x.2
  exact ⟨b, hb⟩

theorem exists_old_strict_bound (x : CofinalHull he) :
    ∃ b : M, val he x < e b := by
  obtain ⟨b, hb⟩ := x.2
  refine ⟨b + 1, ?_⟩
  rw [he.map_add, he.map_one]
  exact hb.trans_lt (ExpArith.lt_add_one _)

theorem lt_upper {c : N} (hc : ∀ b : M, e b < c) (x : CofinalHull he) :
    val he x < c := by
  obtain ⟨b, hb⟩ := x.2
  exact hb.trans_lt (hc b)

theorem eval_val {m : ℕ} (t : L2Term m) (v : Fin m → CofinalHull he) :
    val he (t.eval v) = t.eval (val he ∘ v) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [L2Term.eval_add, val_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [L2Term.eval_mul, val_mul, ih₁, ih₂]
  | exp2 _ ih => simp only [L2Term.eval_exp2, val_exp2, ih]

theorem snoc_val {m : ℕ} (v : Fin m → CofinalHull he) (x : CofinalHull he) :
    val he ∘ Fin.snoc v x = Fin.snoc (val he ∘ v) (val he x) := by
  ext i
  cases i using Fin.lastCases <;> simp

private theorem holds_isSigma0_iff_aux {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) (hk : k = 0) (v : Fin m → CofinalHull he) :
    φ.Holds v (hk ▸ Fin.elim0) ↔ φ.Holds (val he ∘ v) (hk ▸ Fin.elim0) := by
  induction hφ with
  | falsum => exact Iff.rfl
  | eq _ _ => simp only [L2Formula.holds_eq, ← eval_val]; exact Subtype.ext_iff
  | le _ _ => simp only [L2Formula.holds_le, ← eval_val, val_le_iff]
  | mem j _ => exact Fin.elim0 (hk ▸ j)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hk v) (ih₂ hk v)
  | bdAllLe b _ ih =>
    simp only [L2Formula.holds_bdAllLe, ← eval_val]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · let y' : CofinalHull he := ⟨y, mem_of_le he hy⟩
      have h' := (ih hk (Fin.snoc v y')).mp (h y' hy)
      rwa [snoc_val] at h'
    · have h' := h (val he y) hy
      rw [← snoc_val] at h'
      exact (ih hk (Fin.snoc v y)).mpr h'
  | bdExLe b _ ih =>
    simp only [L2Formula.holds_bdExLe, ← eval_val]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨val he y, hy, ?_⟩, fun ⟨y, hy, h⟩ ↦ ?_⟩
    · rw [← snoc_val]
      exact (ih hk (Fin.snoc v y)).mp h
    · let y' : CofinalHull he := ⟨y, mem_of_le he hy⟩
      exact ⟨y', hy, (ih hk (Fin.snoc v y')).mpr (by rwa [snoc_val])⟩

theorem val_isSigmaElementary_zero : IsSigmaElementary 0 (val he) := by
  intro m φ hφ v
  exact holds_isSigma0_iff_aux he hφ rfl v

theorem embed_isSigmaElementary_zero : IsSigmaElementary 0 (embed he) := by
  intro m φ hφ v
  exact (he φ hφ v).trans ((val_isSigmaElementary_zero he) φ hφ (embed he ∘ v)).symm

end CofinalHull

end Pigeonhole_Principle
