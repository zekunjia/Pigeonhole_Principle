module

public import Pigeonhole_Principle.CountableChainLogic
public import Pigeonhole_Principle.PHPDefinitions
public import Pigeonhole_Principle.UniversalGraphSentence

@[expose] public section

namespace Pigeonhole_Principle.ArithmeticChain

universe u

private theorem map_tuple3 {A B : Type u} (f : A → B) (p x y : A) :
    f ∘ ![p,x,y] = ![f p, f x, f y] := by ext i; fin_cases i <;> rfl

private theorem snoc_tuple3 {A : Type u} (p x y : A) :
    Fin.snoc (Fin.snoc ![p] x) y = ![p,x,y] := by ext i; fin_cases i <;> rfl

theorem injection_of_tail (C : ArithmeticChain.{u} 2) {θ : FOFormula 3}
    (hθ : θ.IsSigma 2) (i : ℕ) (p d c : C.Model i)
    (hstage : ∀ t (h : i ≤ t),
      FormulaInjection θ ![C.transition i t h p] (C.transition i t h d) (C.transition i t h c)) :
    FormulaInjection θ ![C.of i p] (C.of i d) (C.of i c) := by
  have graph (t) (p x a : C.Model t) :
      FOHolds θ ![p,x,a] ↔ FOHolds θ ![C.of t p,C.of t x,C.of t a] := by
    simpa only [map_tuple3] using (C.of_elementary t) θ hθ ![p,x,a]
  simp only [FormulaInjection, snoc_tuple3] at hstage ⊢
  constructor
  · intro x hx
    obtain ⟨t, hit, b, rfl⟩ := C.exists_of_above i x
    have hd := (C.of_lt_of t b (C.transition i t hit d)).mp (by simpa only [C.of_transition] using hx)
    obtain ⟨a, ha, hg⟩ := (hstage t hit).1 b hd
    refine ⟨C.of t a, ?_, ?_⟩
    · simpa only [C.of_transition] using (C.of_lt_of t _ _).mpr ha
    · simpa only [C.of_transition] using (graph t _ _ _).mp hg
  · intro x hx x' hx' a ha a' ha' h h'
    obtain ⟨t, hit, w, hw⟩ := C.exists_tuple_above i ![x,x',a,a']
    have hx0 : C.of t (w 0) = x := congrFun hw 0
    have hx1 : C.of t (w 1) = x' := congrFun hw 1
    have ha0 : C.of t (w 2) = a := congrFun hw 2
    have ha1 : C.of t (w 3) = a' := congrFun hw 3
    subst x; subst x'; subst a; subst a'
    have below (v : C.Model t) (b : C.Model i) (hb : C.of t v < C.of i b) :
        v < C.transition i t hit b :=
      (C.of_lt_of t v _).mp (by simpa only [C.of_transition] using hb)
    have reflectEdge (v u : C.Model t)
        (edge : FOHolds θ ![C.of i p,C.of t v,C.of t u]) :
        FOHolds θ ![C.transition i t hit p,v,u] :=
      (graph t _ _ _).mpr (by simpa only [C.of_transition] using edge)
    have eqv := (hstage t hit).2 _ (below _ _ hx) _ (below _ _ hx')
      _ (below _ _ ha) _ (below _ _ ha') (reflectEdge _ _ h) (reflectEdge _ _ h')
    simpa only [(C.of_injective t).eq_iff] using eqv

theorem not_gamma_of_cofinal_injections {K : Type u} [ExpArith K] (c : K)
    (d : ℕ → K) (p : ℕ → K) (hcof : ∀ b : K, ∃ j, b ≤ d j)
    (hj : ∀ j, FormulaInjection Randomness.universalGraphFormula.{u} ![p j] (d j) c) :
    (∀ b : K, ∃ q, FormulaInjection Randomness.universalGraphFormula.{u} ![q] b c) ∧
      ¬FOHolds Randomness.gammaSentence.{u} (Fin.elim0 : Fin 0 → K) := by
  have hit (b : K) : ∃ q, FormulaInjection Randomness.universalGraphFormula.{u} ![q] b c := by
    obtain ⟨j, hb⟩ := hcof b
    exact ⟨p j, (hj j).restrict hb⟩
  refine ⟨hit, fun h ↦ ?_⟩
  obtain ⟨b, excludes⟩ := (Randomness.gammaSentence_iff.mp h) c
  obtain ⟨q, hq⟩ := hit b
  exact excludes q hq

end Pigeonhole_Principle.ArithmeticChain
