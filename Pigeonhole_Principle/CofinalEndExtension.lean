module

public import Pigeonhole_Principle.CodedSkolemCover
public import Pigeonhole_Principle.CountableElementaryEndExtension
public import Pigeonhole_Principle.PackedParameterFamilies

@[expose] public section

namespace Pigeonhole_Principle.CofinalEndExtension

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

theorem thin_bounded_pattern (hPA : ModelsFirstOrderPA M) (C : UnboundedDefinableSet M)
    (R : M → M → Prop) (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (b : M) : ∃ D : UnboundedDefinableSet M, D.support ⊆ C.support ∧
      ∀ x ∈ D.support, ∀ x' ∈ D.support, ∀ q < b, R x q ↔ R x' q := by
  let pat (x a : M) := ∀ q < b, bitM a q = 1 ↔ R x q
  have hp : FirstOrderDefinable (fun w : Fin 2 → M ↦ pat (w 0) (w 1)) := by
    have hql : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < b) :=
      .of_delta0 ((Delta0Function.var 2).lt (.const b))
    have hbit : FirstOrderDefinable (fun w : Fin 3 → M ↦ bitM (w 1) (w 2) = 1) :=
      .of_delta0 ((Delta0Function.bit hPA.isSigma0 (.var 1) (.var 2)).eq (.const 1))
    exact (hql.imp (hbit.iff (hR.reindex ![0,2]))).all.congr (fun _ ↦ Iff.rfl)
  have seen (x : M) : ∃ a < exp2 b, pat x a := by
    have hr : FirstOrderDefinable (fun w : Fin 1 → M ↦ R x (w 0)) :=
      hR.comp ![fun _ ↦ x, fun w ↦ w 0] (by
        intro i; fin_cases i; exact .const x; exact .var 0)
    exact CodedSkolemCover.mask_of_definable hr hPA b
  have hc : FirstOrderDefinable (fun w : Fin 2 → M ↦ w 0 ∈ C.support) :=
    C.definable.reindex ![0]
  obtain ⟨a, _, hup⟩ := (hc.and hp).regularity hPA (exp2 b) (by
    intro z
    obtain ⟨x, hx, hC⟩ := C.unbounded z
    obtain ⟨a, ha, hpat⟩ := seen x
    exact ⟨x, hx, a, ha, hC, hpat⟩)
  let D : UnboundedDefinableSet M := {
    support := {x | x ∈ C.support ∧ pat x a}
    definable := C.definable.and (hp.specialize_last a)
    unbounded := hup }
  exact ⟨D, fun _ hx ↦ hx.1, fun _ hx _ hx' q hq ↦
    (hx.2 q hq).symm.trans (hx'.2 q hq)⟩

def test {p : ℕ} (θ : FOFormula (p+2)) (x q : M) : Prop :=
  FOHolds θ (Fin.append (packedParameters (mUnpair1 q) : Fin p → M) ![x, mUnpair2 q])

theorem test_definable (hPA : ModelsFirstOrderPA M) {p : ℕ} (θ : FOFormula (p+2)) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ test θ (w 0) (w 1)) := by
  let fs : Fin (p+2) → (Fin 2 → M) → M := Fin.append
    (fun i w ↦ packedParameters (mUnpair1 (w 1)) i)
    ![fun w ↦ w 0, fun w ↦ mUnpair2 (w 1)]
  have hf : ∀ i, FirstOrderFunction (fs i) := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [fs, Fin.append_left] using
        FirstOrderFunction.of_delta0 (Delta0Function.packedParameter hPA.isSigma0
          (Delta0Function.unpairLeft hPA.isSigma0 (Delta0Function.var (1 : Fin 2))) j)
    · simp only [fs, Fin.append_right]
      fin_cases j
      · exact FirstOrderFunction.var (M := M) (0 : Fin 2)
      · exact FirstOrderFunction.of_delta0 (Delta0Function.unpairRight hPA.isSigma0 (Delta0Function.var (1 : Fin 2)))
  refine ((FirstOrderDefinable.of_formula θ).comp fs hf).congr (fun w ↦ ?_)
  have heq : (fun i ↦ fs i w) =
      Fin.append (packedParameters (mUnpair1 (w 1)) : Fin p → M) ![w 0, mUnpair2 (w 1)] := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [fs, Fin.append_left]
    · fin_cases j <;> simp [fs, Fin.append_right]
  simp only [test, heq]

theorem exists_cofinal_complete (hPA : ModelsFirstOrderPA M)
    (v : ℕ → M) (hv : ∀ a, ∃ i, a < v i) :
    ∃ U : Ultrafilter M, (U : Filter M) ≤ Filter.atTop ∧
      ∀ (f : M → M), FirstOrderFunction (fun w : Fin 1 → M ↦ f (w 0)) →
        ∀ a, (∀ᶠ x in (U : Filter M), f x < a) →
          ∃ b < a, ∀ᶠ x in (U : Filter M), f x = b := by
  classical
  let Req := ℕ ⊕ ((Σ p : ℕ, FOFormula (p+2)) × ℕ)
  let good (r : Req) (C : UnboundedDefinableSet M) : Prop := match r with
    | .inl k => ∀ x ∈ C.support, v k < x
    | .inr (⟨_,θ⟩,k) => ∀ x ∈ C.support, ∀ x' ∈ C.support,
        ∀ q < v k, test θ x q ↔ test θ x' q
  have step (C : UnboundedDefinableSet M) (r : Req) :
      ∃ D : UnboundedDefinableSet M, D.support ⊆ C.support ∧ good r D := by
    rcases r with k | ⟨⟨p,θ⟩, k⟩
    · exact ⟨C.above (v k), fun _ hx ↦ hx.1, fun _ hx ↦ hx.2⟩
    · exact thin_bounded_pattern hPA C (test θ) (test_definable hPA θ) (v k)
  obtain ⟨U, _, hgood⟩ := exists_ultrafilter_of_countable_refinements
    UnboundedDefinableSet.support (fun C ↦ by
      obtain ⟨x, _, hx⟩ := C.unbounded 0
      exact ⟨x, hx⟩) good step (UnboundedDefinableSet.univ (M := M))
  refine ⟨U, ?_, ?_⟩
  · intro S hS
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hS
    obtain ⟨k, hk⟩ := hv a
    obtain ⟨C, hC, hCU⟩ := hgood (.inl k)
    exact Filter.mem_of_superset hCU (fun x hx ↦ ha _ (hk.trans (hC x hx)).le)
  · intro f hf a small
    obtain ⟨p, params, θ, hθ⟩ := hf
    obtain ⟨s, hs⟩ := exists_packedParameters hPA.isSigma0 params
    obtain ⟨k, hk⟩ := hv ((s+a)*(s+a+1)+2*a)
    obtain ⟨C, homogeneous, hCU⟩ := hgood (.inr (⟨p, θ⟩, k))
    obtain ⟨x, hx, hsmall⟩ := (Filter.Eventually.and hCU small).exists
    let q := mPair s (f x)
    have hq : q < v k := by
      apply lt_of_le_of_lt (mPair_le_polynomial hPA.isSigma0 s (f x))
      apply lt_of_le_of_lt _ hk
      gcongr
    have ht (z : M) : test θ z q ↔ f z = f x := by
      change FOHolds θ (Fin.append _ _) ↔ _
      have H : FOHolds θ (Fin.append params ![z, f x]) ↔ f z = f x := hθ ![z, f x]
      simpa only [q, mUnpair1_mPair hPA.isSigma0, mUnpair2_mPair hPA.isSigma0, hs] using H
    exact ⟨f x, hsmall, Filter.mem_of_superset hCU (fun z hz ↦
      (ht z).mp ((homogeneous x hx z hz q hq).mp ((ht x).mpr rfl)))⟩

theorem exists_proper_end_extension (hPA : ModelsFirstOrderPA M)
    (v : ℕ → M) (hv : ∀ a, ∃ i, a < v i) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), IsFirstOrderElementary e ∧ ModelsFirstOrderPA N ∧
        (∀ (a : M) (y : N), y ≤ e a → ∃ b, e b = y) ∧
        ∃ c : N, ∀ a : M, e a < c := by
  obtain ⟨U, hU, complete⟩ := exists_cofinal_complete hPA v hv
  exact ⟨DefinableEndExtension.Carrier hPA U, inferInstance,
    DefinableEndExtension.embed hPA U, DefinableEndExtension.embed_elementary hPA U,
    DefinableEndExtension.modelsFirstOrderPA hPA U,
    DefinableEndExtension.embed_initial hPA U (fun r ↦ complete (r.eval hPA) (r.eval_definable hPA)),
    DefinableEndExtension.diagonal hPA U, DefinableEndExtension.diagonal_above_constants hPA U hU⟩

end Pigeonhole_Principle.CofinalEndExtension
