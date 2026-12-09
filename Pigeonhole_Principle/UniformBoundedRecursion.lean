module

public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

def BoundedFunctionTrace {M : Type u} [ExpArith M] {r : ℕ}
    (F : UniformBoundedFunction.{u} (r + 2)) (v : Fin r → M) (K a N c : M) : Prop :=
  c < exp2 (K * (N + 1)) ∧ seqAt K c 0 = a ∧
    ∀ i < N, seqAt K c (i + 1) = F.eval (Fin.snoc (Fin.snoc v i) (seqAt K c i))

theorem BoundedFunctionTrace.unique_prefix {M : Type u} [ExpArith M] {r : ℕ}
    (hI0 : ModelsISigma 0 M ∅) {F : UniformBoundedFunction.{u} (r + 2)}
    {v : Fin r → M} {K J a N N' c d : M}
    (hc : BoundedFunctionTrace F v K a N c) (hd : BoundedFunctionTrace F v J a N' d) :
    ∀ i ≤ N, i ≤ N' → seqAt K c i = seqAt J d i := by
  have hp : Delta0Definable (fun w : Fin 1 → M ↦
      w 0 ≤ N → w 0 ≤ N' → seqAt K c (w 0) = seqAt J d (w 0)) :=
    ((Delta0Function.var 0).le (.const N)).imp
      (((Delta0Function.var 0).le (.const N')).imp
        ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).eq
          (.seq hI0 (.const J) (.const d) (.var 0))))
  apply hp.induction hI0
  · intro _ _
    exact hc.2.1.trans hd.2.1.symm
  · intro i hi hiN hiN'
    have hi₁ := add_one_le_iff.mp hiN
    have hi₂ := add_one_le_iff.mp hiN'
    change i ≤ N → i ≤ N' → seqAt K c i = seqAt J d i at hi
    change seqAt K c (i + 1) = seqAt J d (i + 1)
    rw [hc.2.2 i hi₁, hd.2.2 i hi₂, hi hi₁.le hi₂.le]

theorem BoundedFunctionTrace.unique {M : Type u} [ExpArith M] {r : ℕ}
    (hI0 : ModelsISigma 0 M ∅) {F : UniformBoundedFunction.{u} (r + 2)}
    {v : Fin r → M} {K a N c d : M}
    (hc : BoundedFunctionTrace F v K a N c) (hd : BoundedFunctionTrace F v K a N d) :
    c = d :=
  seqAt_ext hI0 hc.1 hd.1 (fun i hi ↦
    hc.unique_prefix hI0 hd i (lt_add_one_iff.mp hi) (lt_add_one_iff.mp hi))

namespace UniformBoundedFunction

theorem exists_boundedRecursion {r : ℕ} (F : UniformBoundedFunction.{u} (r + 2))
    (K A N : UniformBoundedFunction.{u} r)
    (hinit : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
      A.eval v < ExpArith.exp2 (K.eval v))
    (hstep : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin r → M) i, i < N.eval v → ∀ s < ExpArith.exp2 (K.eval v),
      F.eval (Fin.snoc (Fin.snoc v i) s) < ExpArith.exp2 (K.eval v)) :
    ∃ G : UniformBoundedFunction.{u} r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
        BoundedFunctionTrace F v (K.eval v) (A.eval v) (N.eval v) (G.eval v) := by
  let ι : Fin r → UniformBoundedFunction.{u} (r + 1) := fun i ↦ .var i.castSucc
  let κ : Fin r → UniformBoundedFunction.{u} (r + 2) := fun i ↦ .var i.castSucc.castSucc
  let c : UniformBoundedFunction.{u} (r + 1) := .var (Fin.last r)
  let c' : UniformBoundedFunction.{u} (r + 2) := .var (Fin.last r).castSucc
  let j : UniformBoundedFunction.{u} (r + 2) := .var (Fin.last (r + 1))
  let ρ : Fin (r + 2) → UniformBoundedFunction.{u} (r + 2) :=
    Fin.snoc (Fin.snoc κ j) (.seq (K.comp κ) c' j)
  let C := (K.mul (N.add (.const 1))).exp2
  let body : UniformBoundedPredicate.{u} (r + 2) := UniformBoundedPredicate.eq
    (.seq (K.comp κ) c' (j.add (.const 1))) (F.comp ρ)
  let P : UniformBoundedPredicate.{u} (r + 1) :=
    (UniformBoundedPredicate.lt c (C.comp ι)).and
      ((UniformBoundedPredicate.eq (.seq (K.comp ι) c (.const 0)) (A.comp ι)).and
        (body.allBound (N.comp ι)))
  have hP {M : Type u} [ExpArith M] (v : Fin r → M) (z : M) :
      P.eval (Fin.snoc v z) ↔
        BoundedFunctionTrace F v (K.eval v) (A.eval v) (N.eval v) z := by
    have hι : (fun i ↦ (ι i).eval (Fin.snoc v z)) = v := by
      ext i
      simp [ι]
    have hκ (x : M) : (fun i ↦ (κ i).eval (Fin.snoc (Fin.snoc v z) x)) = v := by
      ext i
      simp [κ]
    have hρ (x : M) : (fun i ↦ (ρ i).eval (Fin.snoc (Fin.snoc v z) x)) =
        Fin.snoc (Fin.snoc v x) (seqAt (K.eval v) z x) := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [ρ, c', j, hκ]
      | cast i => cases i using Fin.lastCases <;> simp [ρ, κ, j]
    simp only [P, UniformBoundedPredicate.eval_and, UniformBoundedPredicate.eval_lt,
      UniformBoundedPredicate.eval_eq, UniformBoundedPredicate.eval_allBound,
      c, c', j, eval_var, Fin.snoc_last, eval_comp, hι, C, eval_exp2, eval_mul,
      eval_add, eval_const, body, eval_seq, hκ, hρ, Fin.snoc_castSucc,
      BoundedFunctionTrace, Nat.cast_zero, Nat.cast_one]
  have he : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
      ∃! z, z < C.bound.eval v ∧ P.eval (Fin.snoc v z) := by
    intro M _ hI0 v
    obtain ⟨z, hz, hz0, hzs⟩ := ModelsISigma.exists_bounded_primRec hI0
      F.graph F.graph_delta0 v (emptySetAssignment M) (fun i ↦ i.elim0)
      (K.eval v) (A.eval v) (N.eval v) (hinit hI0 v) (by
        intro i hi s hs
        refine ⟨F.eval (Fin.snoc (Fin.snoc v i) s), hstep hI0 v i hi s hs, ?_⟩
        exact (F.graph_iff hI0 _ _).mpr rfl)
    have ht : BoundedFunctionTrace F v (K.eval v) (A.eval v) (N.eval v) z :=
      ⟨hz, hz0, fun i hi ↦ ((F.graph_iff hI0 _ _).mp (hzs i hi)).symm⟩
    have hcb : ExpArith.exp2 (K.eval v * (N.eval v + 1)) < C.bound.eval v := by
      simpa [C] using C.lt_bound hI0 v
    refine ⟨z, ⟨lt_trans hz hcb, (hP v z).mpr ht⟩, fun y hy ↦ ?_⟩
    exact ((hP v y).mp hy.2).unique hI0 ht
  refine ⟨of_unique P C.bound he, fun {M} _ hI0 v ↦ ?_⟩
  exact (hP v _).mp (of_unique_spec P C.bound he hI0 v)

end UniformBoundedFunction

end Pigeonhole_Principle
