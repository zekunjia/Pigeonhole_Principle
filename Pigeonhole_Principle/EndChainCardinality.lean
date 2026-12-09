module

public import Pigeonhole_Principle.EndChainBounds
public import Pigeonhole_Principle.EndChainSigmaTruth
public import Pigeonhole_Principle.GeneralizedPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem FormulaInjection.nonempty_embedding
    {M : Type u} [ExpArith M] {p : ℕ}
    {θ : FOFormula (p + 2)} {v : Fin p → M} {a b : M}
    (h : FormulaInjection θ v a b) :
    Nonempty ({x : M // x < a} ↪ {y : M // y < b}) := by
  classical
  choose f hf hgraph using fun x : {x : M // x < a} ↦ h.1 x.val x.property
  refine ⟨⟨fun x ↦ ⟨f x, hf x⟩, ?_⟩⟩
  intro x x' hxx'
  apply Subtype.ext
  exact (h.2 x.val x.property x'.val x'.property
    (f x) (hf x) (f x') (hf x') (hgraph x) (hgraph x')).mpr
      (congrArg Subtype.val hxx')

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)

theorem exists_interval_not_injects
    (hE : C.IsEndChain)
    (hcard : ∀ i, Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i + 1)))
    (x : C.Limit) :
    ∃ y : C.Limit,
      ∀ f : {a : C.Limit // a < y} → {b : C.Limit // b < x},
        ¬ Function.Injective f := by
  classical
  obtain ⟨i, a, rfl⟩ := C.exists_of x
  obtain ⟨y, hy⟩ := C.exists_bound_of_cardinal_lt hE (i + 1) (hcard (i + 1))
  refine ⟨y, fun f hf ↦ ?_⟩
  let e : C.Model (i + 1) → {b : C.Limit // b < y} :=
    fun b ↦ ⟨C.of (i + 1) b, hy b⟩
  have hpre (b : C.Model (i + 1)) :
      ∃ c : C.Model i, C.of i c = (f (e b)).val :=
    C.of_initial hE i a (f (e b)).val (f (e b)).property.le
  choose g hg using hpre
  have hg_inj : Function.Injective g := by
    intro b b' hbb'
    have hval : (f (e b)).val = (f (e b')).val := by
      rw [← hg b, ← hg b', hbb']
    have heq : e b = e b' := hf (Subtype.ext hval)
    exact C.of_injective (i + 1) (congrArg Subtype.val heq)
  exact (hcard i).not_ge (Cardinal.mk_le_of_injective hg_inj)

theorem exists_bound_for_all_formula_injections
    (hE : C.IsEndChain)
    (hcard : ∀ i, Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i + 1)))
    (x : C.Limit) :
    ∃ y : C.Limit, ∀ {p : ℕ} (θ : FOFormula (p + 2)) (v : Fin p → C.Limit),
      ¬ FormulaInjection θ v y x := by
  obtain ⟨y, hy⟩ := C.exists_interval_not_injects hE hcard x
  refine ⟨y, fun θ v h ↦ ?_⟩
  obtain ⟨f⟩ := h.nonempty_embedding
  exact hy f f.injective

theorem limit_modelsGPHP_of_cardinal_growth
    (hE : C.IsEndChain)
    (hcard : ∀ i, Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i + 1)))
    (n : ℕ) : ModelsGPHP n C.Limit := by
  intro p θ _hθ x
  obtain ⟨y, hy⟩ := C.exists_bound_for_all_formula_injections hE hcard x
  exact ⟨y, hy θ⟩

theorem sigma_one_union_modelsISigma_and_GPHP
    (C : ArithmeticChain.{u} 1)
    (hI : ∀ i, ModelsFirstOrderISigma 1 (C.Model i))
    (hE : C.IsEndChain)
    (hcard : ∀ i, Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i + 1))) :
    ModelsFirstOrderISigma 1 C.Limit ∧ ModelsGPHP 2 C.Limit :=
  ⟨C.limit_modelsISigma le_rfl hI,
    C.limit_modelsGPHP_of_cardinal_growth hE hcard 2⟩

end ArithmeticChain

end Pigeonhole_Principle
