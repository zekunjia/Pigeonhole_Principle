module

public import Pigeonhole_Principle.GroundTripleColors

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def dummyTriple (E : M) : M := tripleCode E (E + 1) (E + 2)

theorem dummyTriple_below (hI0 : ModelsISigma 0 M ∅) (E : M) :
    TripleBelow (E + 3) (dummyTriple E) := by
  simp only [dummyTriple, TripleBelow, tripleFirst_code hI0,
    tripleSecond_code hI0, tripleThird_code hI0]
  refine ⟨ExpArith.lt_add_one _, ?_, ?_⟩
  · simpa only [add_assoc, one_add_one_eq_two] using ExpArith.lt_add_one (E + 1)
  · simpa only [add_assoc, show (2 : M) + 1 = 3 from by norm_num] using ExpArith.lt_add_one (E + 2)

theorem tripleBelow_mono {E D τ : M} (hτ : TripleBelow E τ) (hED : E ≤ D) :
    TripleBelow D τ := ⟨hτ.1, hτ.2.1, hτ.2.2.trans_le hED⟩

def NoSequenceColor (p s χ i : M) : Prop :=
  ∀ j < tripleIndexBound (parameterC p), TripleBelow (parameterC p) j →
    colorValue χ (rowTriple (mUnpair2 s) j) ≠ i + 1

def UncoloredSequenceTriple (p s χ τ : M) : Prop :=
  TripleBelow (parameterE p) τ ∧ SequenceTriple (parameterC p) (mUnpair2 s) τ ∧
    colorValue χ τ = 0

namespace Syntax

noncomputable def dummyTriple {r : ℕ} (E : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := .tripleCode E (E.add (.const 1)) (E.add (.const 2))

noncomputable def tripleTarget : UniformBoundedFunction.{u} 2 :=
  .ite tripleQuery (UniformBoundedFunction.unpairRight (.var 1))
    (dummyTriple (UniformBoundedFunction.unpairRight (.var 0)))

noncomputable def noSequenceColor : UniformBoundedPredicate.{u} 4 :=
  let C : UniformBoundedFunction.{u} 5 := (UniformBoundedFunction.var 0).unpairLeft.unpairLeft
  ((PairProductSyntax.tripleBelow.comp ![C, .var 4]).imp
    (UniformBoundedPredicate.eq (.seq (.const 2) (.var 2)
      (rowTriple (UniformBoundedFunction.unpairRight (.var 1)) (.var 4)))
        ((UniformBoundedFunction.var 3).add (.const 1))).not).allBound
          (.tripleBound (UniformBoundedFunction.var 0).unpairLeft.unpairLeft)

noncomputable def uncoloredSequenceTriple : UniformBoundedPredicate.{u} 4 :=
  (PairProductSyntax.tripleBelow.comp ![(UniformBoundedFunction.var 0).unpairRight, .var 3]).and
    ((sequenceTriple.comp ![(UniformBoundedFunction.var 0).unpairLeft.unpairLeft,
      (UniformBoundedFunction.var 1).unpairRight, .var 3]).and
        (UniformBoundedPredicate.eq (.seq (.const 2) (.var 2) (.var 3)) (.const 0)))

@[simp] theorem eval_dummyTriple {r : ℕ} (E : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (dummyTriple E).eval v = GroundTriples.dummyTriple (E.eval v) := by
  simp [dummyTriple, GroundTriples.dummyTriple]

theorem eval_noSequenceColor (v : Fin 4 → M) :
    noSequenceColor.{u}.eval v ↔ NoSequenceColor (v 0) (v 1) (v 2) (v 3) := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [noSequenceColor, NoSequenceColor, parameterC, parameterA, colorValue,
    PairProductSyntax.tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird]

theorem eval_uncoloredSequenceTriple (v : Fin 4 → M) :
    uncoloredSequenceTriple.{u}.eval v ↔ UncoloredSequenceTriple (v 0) (v 1) (v 2) (v 3) := by
  simp [uncoloredSequenceTriple, UncoloredSequenceTriple, parameterE, parameterC, parameterA,
    colorValue, PairProductSyntax.tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird]

end Syntax

theorem exists_uniformUncoloredChoice : ∃ F : UniformBoundedFunction.{u} 3,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (p s χ : M),
      F.eval ![p, s, χ] ≤ tripleIndexBound (parameterE p) ∧
      (F.eval ![p, s, χ] < tripleIndexBound (parameterE p) →
        UncoloredSequenceTriple p s χ (F.eval ![p, s, χ])) ∧
      ∀ τ < F.eval ![p, s, χ], ¬ UncoloredSequenceTriple p s χ τ := by
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_minimum Syntax.uncoloredSequenceTriple
    (.tripleBound (UniformBoundedFunction.var 0).unpairRight)
  refine ⟨F, fun {M} _ hI0 p s χ ↦ ?_⟩
  obtain ⟨hb, hs, hm⟩ := hF hI0 ![p, s, χ]
  refine ⟨by simpa [parameterE] using hb, fun hx ↦ ?_, fun τ hτ ht ↦ ?_⟩
  · exact (Syntax.eval_uncoloredSequenceTriple _).mp (hs (by simpa [parameterE] using hx))
  · exact hm τ hτ ((Syntax.eval_uncoloredSequenceTriple _).mpr ht)

noncomputable def uncoloredChoiceFunction : UniformBoundedFunction.{u} 3 :=
  exists_uniformUncoloredChoice.choose

noncomputable def uncoloredChoice (p s χ : M) : M := uncoloredChoiceFunction.{u}.eval ![p, s, χ]

namespace Syntax

noncomputable def sequenceTargetGuard : UniformBoundedPredicate.{u} 4 :=
  ((sequenceQuery.comp ![.var 0, .var 1]).and noSequenceColor).and
    (UniformBoundedPredicate.lt (uncoloredChoiceFunction.comp ![.var 0, .var 1, .var 2])
      (.tripleBound (UniformBoundedFunction.var 0).unpairRight))

noncomputable def sequenceTarget : UniformBoundedFunction.{u} 4 :=
  .ite sequenceTargetGuard (uncoloredChoiceFunction.comp ![.var 0, .var 1, .var 2])
    (dummyTriple (UniformBoundedFunction.var 0).unpairRight)

theorem eval_sequenceTargetGuard (v : Fin 4 → M) :
    sequenceTargetGuard.{u}.eval v ↔
      (SequenceQuery (v 0) (v 1) ∧ NoSequenceColor (v 0) (v 1) (v 2) (v 3)) ∧
      uncoloredChoice (v 0) (v 1) (v 2) < tripleIndexBound (parameterE (v 0)) := by
  simp [sequenceTargetGuard, eval_noSequenceColor, uncoloredChoice, parameterE,
    Matrix.cons_fin_one]

end Syntax

noncomputable def tripleTarget (p s : M) : M := Syntax.tripleTarget.{u}.eval ![p, s]

noncomputable def sequenceTarget (p s χ i : M) : M := Syntax.sequenceTarget.{u}.eval ![p, s, χ, i]

theorem tripleTarget_of_query {p s : M} (hq : TripleQuery p s) :
    tripleTarget p s = mUnpair2 s := by
  classical
  simp [tripleTarget, Syntax.tripleTarget, hq]

theorem tripleTarget_below (hI0 : ModelsISigma 0 M ∅) (p s : M) :
    TripleBelow (parameterE p + 3) (tripleTarget p s) := by
  classical
  by_cases hq : TripleQuery p s
  · rw [tripleTarget_of_query hq]
    exact tripleBelow_mono hq.2 le_self_add
  · simpa [tripleTarget, Syntax.tripleTarget, hq, parameterE] using dummyTriple_below hI0 (parameterE p)

theorem sequenceTarget_of_guard {p s χ i : M}
    (hg : Syntax.sequenceTargetGuard.eval ![p, s, χ, i]) :
    sequenceTarget p s χ i = uncoloredChoice p s χ := by
  classical
  change (UniformBoundedFunction.ite Syntax.sequenceTargetGuard _ _).eval ![p, s, χ, i] = _
  rw [UniformBoundedFunction.eval_ite, ite_eq_left hg]
  change uncoloredChoiceFunction.eval
    (fun j ↦ (![UniformBoundedFunction.var 0, .var 1, .var 2] j).eval ![p, s, χ, i]) =
      uncoloredChoiceFunction.eval ![p, s, χ]
  congr 1
  ext j
  fin_cases j <;> rfl

theorem sequenceTarget_below (hI0 : ModelsISigma 0 M ∅) (p s χ i : M) :
    TripleBelow (parameterE p + 3) (sequenceTarget p s χ i) := by
  classical
  by_cases hg : Syntax.sequenceTargetGuard.eval ![p, s, χ, i]
  · have hmin := ((Syntax.eval_sequenceTargetGuard _).mp hg).2
    have ht := (exists_uniformUncoloredChoice.choose_spec hI0 p s χ).2.1 hmin
    rw [sequenceTarget_of_guard hg]
    exact tripleBelow_mono ht.1 le_self_add
  · simpa [sequenceTarget, Syntax.sequenceTarget, hg, parameterE]
      using dummyTriple_below hI0 (parameterE p)

theorem sequenceTarget_uncolored (hI0 : ModelsISigma 0 M ∅) {p s χ i : M}
    (hq : SequenceQuery p s) (hn : NoSequenceColor p s χ i)
    (hex : ∃ τ, UncoloredSequenceTriple p s χ τ) :
    UncoloredSequenceTriple p s χ (sequenceTarget p s χ i) := by
  classical
  obtain ⟨τ, hτ⟩ := hex
  have hmin := (exists_uniformUncoloredChoice.choose_spec hI0 p s χ).2.2
  have hle : uncoloredChoice p s χ ≤ τ := by
    by_contra hh
    exact hmin τ (lt_of_not_ge hh) hτ
  have hb := hle.trans_lt (hτ.1.lt_bound hI0)
  have hg : Syntax.sequenceTargetGuard.eval ![p, s, χ, i] :=
    (Syntax.eval_sequenceTargetGuard _).mpr ⟨⟨hq, hn⟩, hb⟩
  rw [sequenceTarget_of_guard hg]
  exact (exists_uniformUncoloredChoice.choose_spec hI0 p s χ).2.1 hb

end Pigeonhole_Principle.GroundTriples
