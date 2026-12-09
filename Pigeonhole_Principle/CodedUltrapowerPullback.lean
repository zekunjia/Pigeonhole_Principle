module

public import Pigeonhole_Principle.CodedUltrapowerLos
public import Pigeonhole_Principle.CofinalHierarchyRaising

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.CodedUltrapower

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

structure IndexProjection (a b : M) where
  value : M → M
  definable : Delta0Function (fun v : Fin 1 → M ↦ value (v 0))
  bound : ∀ i < b, value i < a

namespace IndexProjection

variable {a b : M} (P : IndexProjection a b)

def index : {i : M // i < b} → {i : M // i < a} :=
  fun i ↦ ⟨P.value i.1, P.bound i.1 i.2⟩

def sourceUltrafilter (V : Ultrafilter {i : M // i < b}) : Ultrafilter {i : M // i < a} :=
  V.map P.index

theorem compose_definable {f : (Fin 1 → M) → M} (hf : Delta0Function f) :
    Delta0Function (fun v : Fin 1 → M ↦ f ![P.value (v 0)]) := by
  refine (hf.comp (fun _ ↦ fun v : Fin 1 → M ↦ P.value (v 0))
    (fun _ ↦ P.definable)).congr fun v ↦ ?_
  exact congrArg f (by funext j; fin_cases j; rfl)

variable (V : Ultrafilter {i : M // i < b}) (hI0 : ModelsISigma 0 M ∅)

def rowWidth (x : Carrier a (P.sourceUltrafilter V) hI0) : M := x.2.choose

def rowCode (x : Carrier a (P.sourceUltrafilter V) hI0) : M := x.2.choose_spec.choose

theorem row_eq (x : Carrier a (P.sourceUltrafilter V) hI0) :
    ofRow a (P.sourceUltrafilter V) hI0 (P.rowWidth V hI0 x) (P.rowCode V hI0 x) = x :=
  Subtype.ext x.2.choose_spec.choose_spec

def pullback (x : Carrier a (P.sourceUltrafilter V) hI0) : Carrier b V hI0 :=
  ofDefinable b V hI0 (P.compose_definable
    (Delta0Function.seq hI0 (.const (P.rowWidth V hI0 x))
      (.const (P.rowCode V hI0 x)) (.var 0)))

theorem pullback_ofDefinable {f : (Fin 1 → M) → M} (hf : Delta0Function f) :
    P.pullback V hI0 (ofDefinable a (P.sourceUltrafilter V) hI0 hf) =
      ofDefinable b V hI0 (P.compose_definable hf) := by
  let x := ofDefinable a (P.sourceUltrafilter V) hI0 hf
  let g : (Fin 1 → M) → M := fun v ↦
    seqAt (P.rowWidth V hI0 x) (P.rowCode V hI0 x) (v 0)
  have hg : Delta0Function g := .seq hI0 (.const _) (.const _) (.var 0)
  have he : ofDefinable a (P.sourceUltrafilter V) hI0 hg =
      ofDefinable a (P.sourceUltrafilter V) hI0 hf := P.row_eq V hI0 x
  have hs := (ofDefinable_eq_iff a (P.sourceUltrafilter V) hI0 hg hf).mp he
  apply (ofDefinable_eq_iff b V hI0 (P.compose_definable hg) (P.compose_definable hf)).mpr
  exact hs

theorem pullback_embed (x : M) :
    P.pullback V hI0 (embed a (P.sourceUltrafilter V) hI0 x) = embed b V hI0 x := by
  change P.pullback V hI0 (ofDefinable a (P.sourceUltrafilter V) hI0 (.const x)) =
    ofDefinable b V hI0 (.const x)
  rw [P.pullback_ofDefinable]

theorem pullback_isSigmaElementary {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    IsSigmaElementary n (P.pullback V hI0) := by
  intro m φ hφ v
  choose f hf hfv using fun j ↦ exists_definable_representative a (P.sourceUltrafilter V) hI0 (v j)
  have hv : v = fun j ↦ ofDefinable a (P.sourceUltrafilter V) hI0 (hf j) :=
    funext fun j ↦ (hfv j).symm
  have hw : P.pullback V hI0 ∘ v =
      fun j ↦ ofDefinable b V hI0 (P.compose_definable (hf j)) := by
    funext j
    change P.pullback V hI0 (v j) = _
    rw [← hfv j, P.pullback_ofDefinable]
  calc
    FOHolds φ v ↔ ∀ᶠ i in (P.sourceUltrafilter V : Filter {i : M // i < a}),
        FOHolds φ (fun j ↦ f j ![i.1]) := by
      rw [hv]
      exact hasLos_sigma a (P.sourceUltrafilter V) hI0 hM hφ f hf
    _ ↔ ∀ᶠ i in (V : Filter {i : M // i < b}),
        FOHolds φ (fun j ↦ f j ![P.value i.1]) := Iff.rfl
    _ ↔ FOHolds φ (P.pullback V hI0 ∘ v) := by
      rw [hw]
      exact (hasLos_sigma b V hI0 hM hφ
        (fun j v ↦ f j ![P.value (v 0)]) (fun j ↦ P.compose_definable (hf j))).symm

theorem pullback_cofinal : IsCofinalMap (P.pullback V hI0) := by
  intro x
  obtain ⟨c, hc⟩ := cofinal b V hI0 x
  refine ⟨embed a (P.sourceUltrafilter V) hI0 c, ?_⟩
  rw [P.pullback_embed]
  exact hc.le

theorem pullback_isSigmaElementary_succ {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    IsSigmaElementary (n + 1) (P.pullback V hI0) :=
  IsSigmaElementary.succ_of_cofinal (P.pullback_isSigmaElementary V hI0 hM)
    (P.pullback_cofinal V hI0)
    (modelsFirstOrderISigma a (P.sourceUltrafilter V) hI0 hM)
    (modelsFirstOrderISigma b V hI0 hM)

theorem pullback_injective : Function.Injective (P.pullback V hI0) :=
  IsSigmaElementary.injective
    (P.pullback_isSigmaElementary V hI0 ((modelsFirstOrderISigma_iff 0 M).mpr hI0))

theorem exists_elementary_pullback {n : ℕ} (hM : ModelsFirstOrderISigma n M)
    (U : Ultrafilter {i : M // i < a}) (hU : P.sourceUltrafilter V = U) :
    ∃ e : Carrier a U hI0 → Carrier b V hI0,
      IsSigmaElementary (n + 1) e ∧ IsCofinalMap e ∧
      (∀ x, e (embed a U hI0 x) = embed b V hI0 x) ∧
      ∀ (f : (Fin 1 → M) → M) (hf : Delta0Function f),
        e (ofDefinable a U hI0 hf) = ofDefinable b V hI0 (P.compose_definable hf) := by
  subst U
  exact ⟨P.pullback V hI0, P.pullback_isSigmaElementary_succ V hI0 hM,
    P.pullback_cofinal V hI0, P.pullback_embed V hI0,
    fun _f hf ↦ P.pullback_ofDefinable V hI0 hf⟩

end IndexProjection

end Pigeonhole_Principle.CodedUltrapower
