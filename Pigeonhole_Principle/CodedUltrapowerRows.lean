module

public import Pigeonhole_Principle.CodedUltrapowerGerms
public import Pigeonhole_Principle.FunctionTabulation
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Set.Countable

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace Delta0Function

theorem exists_interval_code {f : (Fin 1 → M) → M} (hf : Delta0Function f)
    (hI0 : ModelsISigma 0 M ∅) (a : M) :
    ∃ K c : M, c < ExpArith.exp2 (K * a) ∧
      ∀ i < a, ExpArith.seqAt K c i = f ![i] := by
  obtain ⟨b, ⟨m, p, t, ht⟩, hfb⟩ := hf.2
  let K := b ![a]
  refine ⟨K, ?_⟩
  apply hf.exists_seq_code hI0 K a
  intro i hi
  have hb : b ![i] ≤ b ![a] := by
    rw [← ht, ← ht]
    apply term_eval_mono
    intro j
    refine Fin.addCases (fun j ↦ by simp only [Fin.append_left]; exact le_rfl)
      (fun j ↦ ?_) j
    fin_cases j
    simpa using le_of_lt hi
  exact lt_trans (lt_of_lt_of_le (hfb ![i]) hb) (lt_exp2 K)

theorem subM {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ ExpArith.subM (f v) (g v)) := by
  let f' : (Fin (n + 1) → M) → M := fun v ↦ f (fun i ↦ v i.castSucc)
  let g' : (Fin (n + 1) → M) → M := fun v ↦ g (fun i ↦ v i.castSucc)
  have hfg : Delta0Function f' := hf.reindex Fin.castSucc
  have hgg : Delta0Function g' := hg.reindex Fin.castSucc
  have hgraph := ((hgg.le hfg).and ((hgg.add (.var (Fin.last n))).eq hfg)).or
    ((hfg.lt hgg).and ((Delta0Function.var (Fin.last n)).eq (.const 0)))
  refine ⟨hgraph.congr (fun v ↦ ?_), ?_⟩
  · change ((g' v ≤ f' v ∧ g' v + v (Fin.last n) = f' v) ∨
      (f' v < g' v ∧ v (Fin.last n) = 0)) ↔
        ExpArith.subM (f' v) (g' v) = v (Fin.last n)
    rcases le_or_gt (g' v) (f' v) with h | h
    · rw [subM_eq_iff h]
      constructor
      · rintro (⟨_, heq⟩ | ⟨hlt, _⟩)
        · exact heq
        · exact (not_lt_of_ge h hlt).elim
      · exact fun heq ↦ Or.inl ⟨h, heq⟩
    · rw [subM_eq_zero_of_le (le_of_lt h)]
      constructor
      · rintro (⟨hle, _⟩ | ⟨_, heq⟩)
        · exact (not_le_of_gt h hle).elim
        · exact heq.symm
      · exact fun heq ↦ Or.inr ⟨h, heq.symm⟩
  · obtain ⟨b, hb, hfb⟩ := hf.2
    exact ⟨b, hb, fun v ↦ lt_of_le_of_lt (subM_le _ _) (hfb v)⟩

end Delta0Function

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a})

def IsCoded (x : ArithGerm (M := M) U) : Prop :=
  ∃ K c : M, ArithGerm.ofFunction U (fun i ↦ seqAt K c i.1) = x

theorem isCoded_of_definable (hI0 : ModelsISigma 0 M ∅)
    {f : (Fin 1 → M) → M} (hf : Delta0Function f) :
    IsCoded a U (ArithGerm.ofFunction U (fun i ↦ f ![i.1])) := by
  obtain ⟨K, c, _, hs⟩ := hf.exists_interval_code hI0 a
  exact ⟨K, c, congrArg (ArithGerm.ofFunction U)
    (funext fun i ↦ hs i.1 i.2)⟩

theorem isCoded_add (hI0 : ModelsISigma 0 M ∅)
    {x y : ArithGerm (M := M) U} (hx : IsCoded a U x) (hy : IsCoded a U y) :
    IsCoded a U (x + y) := by
  obtain ⟨K, c, rfl⟩ := hx
  obtain ⟨L, d, rfl⟩ := hy
  exact isCoded_of_definable a U hI0
    ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).add
      (Delta0Function.seq hI0 (.const L) (.const d) (.var 0)))

theorem isCoded_mul (hI0 : ModelsISigma 0 M ∅)
    {x y : ArithGerm (M := M) U} (hx : IsCoded a U x) (hy : IsCoded a U y) :
    IsCoded a U (x * y) := by
  obtain ⟨K, c, rfl⟩ := hx
  obtain ⟨L, d, rfl⟩ := hy
  exact isCoded_of_definable a U hI0
    ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).mul
      (Delta0Function.seq hI0 (.const L) (.const d) (.var 0)))

theorem isCoded_exp2 (hI0 : ModelsISigma 0 M ∅)
    {x : ArithGerm (M := M) U} (hx : IsCoded a U x) :
    IsCoded a U (exp2 x) := by
  obtain ⟨K, c, rfl⟩ := hx
  exact isCoded_of_definable a U hI0
    (Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).exp2

def subsemiring (hI0 : ModelsISigma 0 M ∅) : Subsemiring (ArithGerm (M := M) U) where
  carrier := {x | IsCoded a U x}
  zero_mem' := isCoded_of_definable a U hI0 (.const 0)
  one_mem' := isCoded_of_definable a U hI0 (.const 1)
  add_mem' := isCoded_add a U hI0
  mul_mem' := isCoded_mul a U hI0

abbrev Carrier (hI0 : ModelsISigma 0 M ∅) := subsemiring a U hI0

variable (hI0 : ModelsISigma 0 M ∅)

def ofRow (K c : M) : Carrier a U hI0 :=
  ⟨ArithGerm.ofFunction U (fun i ↦ seqAt K c i.1), K, c, rfl⟩

theorem ofRow_surjective : Function.Surjective
    (fun p : M × M ↦ ofRow a U hI0 p.1 p.2) := by
  rintro ⟨x, K, c, rfl⟩
  exact ⟨(K, c), rfl⟩

instance [Countable M] : Countable (Carrier a U hI0) :=
  (ofRow_surjective a U hI0).countable

def ofDefinable {f : (Fin 1 → M) → M} (hf : Delta0Function f) : Carrier a U hI0 :=
  ⟨ArithGerm.ofFunction U (fun i ↦ f ![i.1]), isCoded_of_definable a U hI0 hf⟩

def embed (x : M) : Carrier a U hI0 := ofDefinable a U hI0 (.const x)

instance : LinearOrder (Carrier a U hI0) := inferInstanceAs
  (LinearOrder {x : ArithGerm (M := M) U // x ∈ subsemiring a U hI0})

instance : IsStrictOrderedRing (Carrier a U hI0) :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) Iff.rfl Iff.rfl

instance : ExistsAddOfLE (Carrier a U hI0) where
  exists_add_of_le {x y} hxy := by
    obtain ⟨K, c, hx⟩ := x.2
    obtain ⟨L, d, hy⟩ := y.2
    let z := ofDefinable a U hI0
      ((Delta0Function.seq hI0 (.const L) (.const d) (.var 0)).subM
        (Delta0Function.seq hI0 (.const K) (.const c) (.var 0)))
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change y.1 = x.1 + z.1
    rw [← hx, ← hy]
    apply (ArithGerm.ofFunction_eq_iff U).mpr
    have he : ∀ᶠ i in (U : Filter {i : M // i < a}),
        seqAt K c i.1 ≤ seqAt L d i.1 := by
      change x.1 ≤ y.1 at hxy
      rwa [← hx, ← hy, ArithGerm.ofFunction_le_iff] at hxy
    exact he.mono fun i hi ↦ (add_subM_cancel hi).symm

instance : CanonicallyOrderedAdd (Carrier a U hI0) where
  le_add_self _ _ := le_add_self (α := ArithGerm (M := M) U)
  le_self_add _ _ := le_self_add (α := ArithGerm (M := M) U)

instance : SuccAddOrder (Carrier a U hI0) where
  succ x := x + 1
  le_succ _ := le_self_add
  max_of_succ_le {x} h := absurd h (not_le_of_gt (lt_add_of_pos_right x zero_lt_one))
  succ_le_of_lt {x y} h := ExpArith.add_one_le_iff.mpr
    (show x.1 < y.1 from h)
  succ_eq_add_one _ := rfl

noncomputable instance : ExpArith (Carrier a U hI0) where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder := inferInstance
  exp2 x := ⟨exp2 x.1, isCoded_exp2 a U hI0 x.2⟩
  exp2_zero := Subtype.ext ExpArith.exp2_zero
  exp2_succ x := Subtype.ext (ExpArith.exp2_succ x.1)
  exp2_add x y := Subtype.ext (ExpArith.exp2_add x.1 y.1)
  exp2_mono x y h := show exp2 x.1 ≤ exp2 y.1 from ExpArith.exp2_mono h
  lt_exp2 x := ExpArith.lt_exp2 x.1

theorem embed_injective : Function.Injective (embed a U hI0) := by
  intro x y hxy
  have he := (ArithGerm.ofFunction_eq_iff U).mp (congrArg Subtype.val hxy)
  exact he.exists.choose_spec

theorem cofinal (x : Carrier a U hI0) : ∃ b : M, x < embed a U hI0 b := by
  obtain ⟨K, c, hx⟩ := x.2
  refine ⟨exp2 K, ?_⟩
  change x.1 < ArithGerm.ofFunction U (fun _ ↦ exp2 K)
  rw [← hx, ArithGerm.ofFunction_lt_iff]
  exact Filter.Eventually.of_forall fun i ↦ seqAt_lt hI0 K c i.1

end CodedUltrapower

end Pigeonhole_Principle
