module

public import Pigeonhole_Principle.GroundTripleTargets

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

theorem exists_uniformFullMask : ∃ F : UniformBoundedFunction.{u} 1,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (E : M),
      F.eval ![E] < exp2 E ∧ ∀ x < E, bitM (F.eval ![E]) x = 1 := by
  let P : UniformBoundedPredicate.{u} 2 := .eq (.var 0) (.var 0)
  obtain ⟨F, hF⟩ := P.exists_mask (.var 0)
  exact ⟨F, fun {M} _ hI0 E ↦ ⟨(hF hI0 ![E]).1,
    fun x hx ↦ ((hF hI0 ![E]).2 x hx).mpr rfl⟩⟩

noncomputable def fullMaskFunction : UniformBoundedFunction.{u} 1 := exists_uniformFullMask.choose

theorem exists_uniformFullSelection : ∃ F : UniformBoundedFunction.{u} 2,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (h L : M),
      Selection h L (F.eval ![h, L]) L ∧
      ∀ j < h, ∀ x < rowAt L j, bitM (rowAt (F.eval ![h, L]) j) x = 1 := by
  let G : UniformBoundedFunction.{u} 3 := fullMaskFunction.comp ![.rowAt (.var 1) (.var 2)]
  have hG {M : Type u} [ExpArith M] (v : Fin 2 → M) (x : M) :
      G.eval (Fin.snoc v x) = fullMaskFunction.{u}.eval ![rowAt (v 1) x] := by
    change fullMaskFunction.eval (fun i ↦ (![UniformBoundedFunction.rowAt (.var 1) (.var 2)] i).eval
      (Fin.snoc v x)) = _
    congr 1
    ext i
    fin_cases i
    rfl
  let K : UniformBoundedFunction.{u} 2 := (UniformBoundedFunction.var 1).unpairLeft.exp2
  have hb : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin 2 → M) x, x < v 0 → G.eval (Fin.snoc v x) < exp2 (K.eval v) := by
    intro M _ hI0 v x _hx
    rw [hG]
    have hh : fullMaskFunction.{u}.eval ![rowAt (v 1) x] < exp2 (rowAt (v 1) x) :=
      (exists_uniformFullMask.{u}.choose_spec hI0 (rowAt (v 1) x)).1
    exact lt_of_lt_of_le hh (exp2_mono (rowAt_lt hI0 (v 1) x).le)
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_rowTabulation G K (.var 0) hb
  refine ⟨F, fun {M} _ hI0 h L ↦ ?_⟩
  have he (j : M) (hj : j < h) :
      rowAt (F.eval ![h, L]) j = fullMaskFunction.eval ![rowAt L j] := by
    have hh := hF hI0 ![h, L] j hj
    rw [hG] at hh
    exact hh
  refine ⟨fun j hj ↦ ?_, fun j hj x hx ↦ ?_⟩
  · rw [he j hj]
    have hf := exists_uniformFullMask.choose_spec hI0 (rowAt L j)
    exact ⟨hf.1, cardMask_eq_endpoint_of_all_bits hI0 _ _ hf.2⟩
  · rw [he j hj]
    exact (exists_uniformFullMask.choose_spec hI0 (rowAt L j)).2 x hx

noncomputable def fullSelectionFunction : UniformBoundedFunction.{u} 2 :=
  exists_uniformFullSelection.choose

noncomputable def fullSelection (h L : M) : M := fullSelectionFunction.{u}.eval ![h, L]

theorem fullSelection_selection (hI0 : ModelsISigma 0 M ∅) (h L : M) :
    Selection h L (fullSelection h L) L := (exists_uniformFullSelection.choose_spec hI0 h L).1

theorem selection_refines_full (hI0 : ModelsISigma 0 M ∅) (h L W : M) :
    SelectionRefines h L W (fullSelection h L) :=
  fun j hj x hx _hbit ↦ (exists_uniformFullSelection.choose_spec hI0 h L).2 j hj x hx

theorem exists_uniformTripleTargetArray : ∃ F : UniformBoundedFunction.{u} 4,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (p h L A : M),
      ∀ π < pairProductBound h L,
        rowAt (F.eval ![p, h, L, A]) π = tripleTarget p (rowAt A π) := by
  let G : UniformBoundedFunction.{u} 5 := Syntax.tripleTarget.comp ![.var 0, .rowAt (.var 3) (.var 4)]
  have hG {M : Type u} [ExpArith M] (v : Fin 4 → M) (x : M) :
      G.eval (Fin.snoc v x) = tripleTarget (v 0) (rowAt (v 3) x) := by
    change Syntax.tripleTarget.eval
      (fun i ↦ (![UniformBoundedFunction.var 0, .rowAt (.var 3) (.var 4)] i).eval (Fin.snoc v x)) =
      Syntax.tripleTarget.eval ![v 0, rowAt (v 3) x]
    congr 1
    ext i
    fin_cases i <;> rfl
  let K : UniformBoundedFunction.{u} 4 :=
    .tripleBound ((UniformBoundedFunction.var 0).unpairRight.add (.const 3))
  let B : UniformBoundedFunction.{u} 4 := PairProductSyntax.productBound (.var 1) (.var 2)
  have hb : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin 4 → M) x, x < B.eval v → G.eval (Fin.snoc v x) < exp2 (K.eval v) := by
    intro M _ hI0 v x _hx
    have ht := (tripleTarget_below hI0 (v 0) (rowAt (v 3) x)).lt_bound hI0
    have hh := ht.trans (lt_exp2 _)
    rw [hG]
    simpa [K, parameterE] using hh
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_rowTabulation G K B hb
  refine ⟨F, fun {M} _ hI0 p h L A π hπ ↦ ?_⟩
  have hh := hF hI0 ![p, h, L, A] π (by simpa [B] using hπ)
  rw [hG] at hh
  exact hh

noncomputable def tripleTargetArrayFunction : UniformBoundedFunction.{u} 4 :=
  exists_uniformTripleTargetArray.choose

noncomputable def tripleTargetArray (p h L A : M) : M :=
  tripleTargetArrayFunction.{u}.eval ![p, h, L, A]

theorem tripleTargetArray_value (hI0 : ModelsISigma 0 M ∅) (p h L A π : M)
    (hπ : π < pairProductBound h L) :
    rowAt (tripleTargetArray p h L A) π = tripleTarget p (rowAt A π) :=
  exists_uniformTripleTargetArray.choose_spec hI0 p h L A π hπ

theorem exists_uniformSequenceTargetArray : ∃ F : UniformBoundedFunction.{u} 6,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (p h L A χ i : M),
      ∀ π < pairProductBound h L,
        rowAt (F.eval ![p, h, L, A, χ, i]) π = sequenceTarget p (rowAt A π) χ i := by
  let G : UniformBoundedFunction.{u} 7 :=
    Syntax.sequenceTarget.comp ![.var 0, .rowAt (.var 3) (.var 6), .var 4, .var 5]
  have hG {M : Type u} [ExpArith M] (v : Fin 6 → M) (x : M) :
      G.eval (Fin.snoc v x) = sequenceTarget (v 0) (rowAt (v 3) x) (v 4) (v 5) := by
    change Syntax.sequenceTarget.eval
      (fun i ↦ (![UniformBoundedFunction.var 0, .rowAt (.var 3) (.var 6), .var 4, .var 5] i).eval
        (Fin.snoc v x)) = Syntax.sequenceTarget.eval ![v 0, rowAt (v 3) x, v 4, v 5]
    congr 1
    ext i
    fin_cases i <;> rfl
  let K : UniformBoundedFunction.{u} 6 :=
    .tripleBound ((UniformBoundedFunction.var 0).unpairRight.add (.const 3))
  let B : UniformBoundedFunction.{u} 6 := PairProductSyntax.productBound (.var 1) (.var 2)
  have hb : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin 6 → M) x, x < B.eval v → G.eval (Fin.snoc v x) < exp2 (K.eval v) := by
    intro M _ hI0 v x _hx
    have ht := (sequenceTarget_below hI0 (v 0) (rowAt (v 3) x) (v 4) (v 5)).lt_bound hI0
    have hh := ht.trans (lt_exp2 _)
    rw [hG]
    simpa [K, parameterE] using hh
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_rowTabulation G K B hb
  refine ⟨F, fun {M} _ hI0 p h L A χ i π hπ ↦ ?_⟩
  have hh := hF hI0 ![p, h, L, A, χ, i] π (by simpa [B] using hπ)
  rw [hG] at hh
  exact hh

noncomputable def sequenceTargetArrayFunction : UniformBoundedFunction.{u} 6 :=
  exists_uniformSequenceTargetArray.choose

noncomputable def sequenceTargetArray (p h L A χ i : M) : M :=
  sequenceTargetArrayFunction.{u}.eval ![p, h, L, A, χ, i]

theorem sequenceTargetArray_value (hI0 : ModelsISigma 0 M ∅) (p h L A χ i π : M)
    (hπ : π < pairProductBound h L) :
    rowAt (sequenceTargetArray p h L A χ i) π = sequenceTarget p (rowAt A π) χ i :=
  exists_uniformSequenceTargetArray.choose_spec hI0 p h L A χ i π hπ

end Pigeonhole_Principle.GroundTriples
