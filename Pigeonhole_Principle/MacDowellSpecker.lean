module

public import Pigeonhole_Principle.DefinableThinning
public import Pigeonhole_Principle.CodedIntervalExtension

@[expose] public section

namespace Pigeonhole_Principle.MacDowellSpecker

open ExpArith CofinalEndExtension DefinableThinning DefinableEndExtension

universe u
variable {M : Type u} [ExpArith M]

private theorem cofinal_ultrafilter_for_sequence (C : ℕ → UnboundedDefinableSet M)
    (mono : ∀ {i j}, i ≤ j → (C j).support ⊆ (C i).support) :
    ∃ U : Ultrafilter M, (U : Filter M) ≤ Filter.atTop ∧ ∀ i, (C i).support ∈ U := by
  let part (i : ℕ) (a : M) := {x | x ∈ (C i).support ∧ a ≤ x}
  let B : FilterBasis M := {
    sets := {s | ∃ i a, s = part i a}
    nonempty := ⟨_,0,0,rfl⟩
    inter_sets := by
      rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩
      refine ⟨_, ⟨max i j, max a b,rfl⟩, fun x hx ↦ ?_⟩
      exact ⟨⟨mono (Nat.le_max_left ..) hx.1, (le_max_left ..).trans hx.2⟩,
        ⟨mono (Nat.le_max_right ..) hx.1, (le_max_right ..).trans hx.2⟩⟩ }
  have hne : Filter.NeBot B.filter := by
    refine ⟨fun h ↦ ?_⟩
    have hempty : (∅ : Set M) ∈ B.filter := by rw [h]; exact Filter.mem_bot
    obtain ⟨_,⟨i,a,rfl⟩,hn⟩ := B.mem_filter_iff.mp hempty
    obtain ⟨x,hx,hc⟩ := (C i).unbounded a
    exact hn (show x ∈ part i a from ⟨hc,hx.le⟩)
  let _ := hne
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_le B.filter
  have mem (i : ℕ) (a : M) : part i a ∈ U := hU (B.mem_filter_of_mem ⟨i,a,rfl⟩)
  refine ⟨U, ?_, fun i ↦ Filter.mem_of_superset (mem i 0) (fun _ hx ↦ hx.1)⟩
  intro s hs
  obtain ⟨a,ha⟩ := Filter.mem_atTop_sets.mp hs
  exact Filter.mem_of_superset (mem 0 a) (fun x hx ↦ ha x hx.2)

theorem exists_complete_cofinal_ultrafilter (hPA : ModelsFirstOrderPA M) :
    ∃ U : Ultrafilter M, (U : Filter M) ≤ Filter.atTop ∧
      ∀ (f : M → M), FirstOrderFunction (fun w : Fin 1 → M ↦ f (w 0)) →
        ∀ a, (∀ᶠ x in (U : Filter M), f x < a) →
          ∃ b < a, ∀ᶠ x in (U : Filter M), f x = b := by
  classical
  obtain ⟨idx, onto⟩ := exists_surjective_nat (Σ p : ℕ, FOFormula (p+2))
  have step (n : ℕ) (C : UnboundedDefinableSet M) :=
    stable_thinning hPA C (test (idx n).2) (test_definable hPA (idx n).2)
  choose refine hr hom using step
  let C : ℕ → UnboundedDefinableSet M :=
    Nat.rec UnboundedDefinableSet.univ (fun n prev ↦ refine n prev)
  have hsub (i j : ℕ) (h : i ≤ j) : (C j).support ⊆ (C i).support := by
    induction j,h using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact (hr j (C j)).trans ih
  obtain ⟨U,hu,hC⟩ := cofinal_ultrafilter_for_sequence C (fun h ↦ hsub _ _ h)
  refine ⟨U,hu,fun f hf a small ↦ ?_⟩
  obtain ⟨p,params,θ,hθ⟩ := hf
  obtain ⟨i, hi⟩ := onto ⟨p,θ⟩
  obtain ⟨s, hs⟩ := exists_packedParameters hPA.isSigma0 params
  let bound := (s+a)*(s+a+1)+2*a+1
  obtain ⟨t, ht⟩ := hom i (C i) bound
  change ∀ x ∈ (C (i+1)).support, t ≤ x → ∀ x' ∈ (C (i+1)).support, t ≤ x' →
      ∀ q < bound, test (idx i).2 x q ↔ test (idx i).2 x' q at ht
  rw [hi] at ht
  have tail : ∀ᶠ x in (U : Filter M), t ≤ x := hu (Filter.eventually_ge_atTop t)
  have good := Filter.Eventually.and (hC (i+1)) tail
  obtain ⟨x,⟨hx,hxt⟩,hsmall⟩ := (good.and small).exists
  let q := mPair s (f x)
  have hq : q < bound := by
    apply lt_of_le_of_lt (mPair_le_polynomial hPA.isSigma0 s (f x))
    apply lt_of_le_of_lt _ (ExpArith.lt_add_one _)
    gcongr
  have graph (z : M) : test θ z q ↔ f z = f x := by
    have H : FOHolds θ (Fin.append params ![z, f x]) ↔ f z = f x := hθ ![z, f x]
    simpa only [test, q, mUnpair1_mPair hPA.isSigma0, mUnpair2_mPair hPA.isSigma0, hs] using H
  exact ⟨f x, hsmall, good.mono (fun z hz ↦
    (graph z).mp ((ht x hx hxt z hz.1 hz.2 q hq).mp ((graph x).mpr rfl)))⟩

theorem exists_proper_elementary_end_extension (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (hN : ModelsFirstOrderPA N) (e : M → N) (c : N),
        IsFirstOrderElementary e ∧ (∀ a y, y ≤ e a → ∃ b, e b = y) ∧
        (∀ a, e a < c) ∧ Cardinal.mk N = Cardinal.mk M ∧
        (∀ y : N, ∃ i s, CodedIntervalExtension.skolemAt hN c i (e s) = y) := by
  classical
  obtain ⟨U,hu,complete⟩ := exists_complete_cofinal_ultrafilter hPA
  let N : Type u := Carrier hPA U
  have hN : ModelsFirstOrderPA N := modelsFirstOrderPA hPA U
  let e := embed hPA U
  let c := diagonal hPA U
  have he : IsFirstOrderElementary e := embed_elementary hPA U
  have generated := CodedIntervalExtension.generated_by_diagonal hPA U
  have card : Cardinal.mk N = Cardinal.mk M := by
    obtain ⟨idx, onto⟩ := exists_surjective_nat (Σ p : ℕ, FOFormula (p+2))
    let f (b : ℕ × M) := CodedIntervalExtension.skolemAt hN c (idx b.1) (e b.2)
    have hf : Function.Surjective f := fun y ↦ by
      obtain ⟨t,s,hs⟩ := generated y
      obtain ⟨i,rfl⟩ := onto t
      exact ⟨⟨i,s⟩, hs⟩
    exact le_antisymm (by simpa using Cardinal.mk_le_of_surjective hf)
      (Cardinal.mk_le_of_injective he.injective)
  exact ⟨N, inferInstance, hN, e, c, he, embed_initial hPA U
    (fun r ↦ complete (r.eval hPA) (r.eval_definable hPA)), diagonal_above_constants hPA U hu,
    card, generated⟩

end Pigeonhole_Principle.MacDowellSpecker
