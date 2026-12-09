module

public import Pigeonhole_Principle.CodedUltrapowerRows
public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace Delta0Definable

theorem exists_partial_bounded_witnesses {R : (Fin 2 → M) → Prop}
    (hR : Delta0Definable R) (hI0 : ModelsISigma 0 M ∅) (a K : M) :
    ∃ c < exp2 (K * a), ∀ i < a,
      (∃ y < exp2 K, R ![i, y]) → R ![i, seqAt K c i] := by
  classical
  have he₀ := hR.bounded_ex (TermDefinable.const (exp2 K))
  have he : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ y < exp2 K, R ![v 0, y]) := by
    refine he₀.congr fun v ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hv : Fin.snoc v y = ![v 0, y] := by
      ext j
      fin_cases j <;> simp [Fin.snoc]
    rw [hv]
  have hg := (he.reindex (fun _ : Fin 1 ↦ (0 : Fin 2))).imp hR
  obtain ⟨c, hc, hs⟩ := hg.exists_seq_code hI0 K a (fun i _ ↦ by
    by_cases h : ∃ y < exp2 K, R ![i, y]
    · obtain ⟨y, hy, hR⟩ := h
      refine ⟨y, hy, fun _ ↦ hR⟩
    · refine ⟨0, exp2_pos K, ?_⟩
      intro hh
      apply (h ?_).elim
      exact hh)
  refine ⟨c, hc, fun i hi hex ↦ ?_⟩
  apply hs i hi
  exact hex

end Delta0Definable

namespace PiDefinable

theorem exists_partial_coded_witnesses {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : PiDefinable n R) (hI : ModelsFirstOrderISigma (n + 1) M) (a : M) :
    ∃ K c : M, ∀ i < a, (∃ y : M, R ![i, y]) → R ![i, seqAt K c i] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hR
  have hev (i y : M) :
      φ.Holds (Fin.snoc (Fin.snoc v i) y) (emptySetAssignment M) ↔ R ![i, y] := by
    simpa only [FOHolds, append_two] using heq ![i, y]
  obtain ⟨K, c, A, _, hbit, hsat⟩ := exists_bitmask_and_witnesses_of_pi
    ((modelsFirstOrderISigma_iff _ M).mp hI) φ hφ v (emptySetAssignment M)
    (fun j ↦ j.elim0) a
  refine ⟨K, c, fun i hi hex ↦ (hev i _).mp (hsat i hi ?_)⟩
  obtain ⟨y, hy⟩ := hex
  exact (hbit i hi).mpr ⟨y, (hev i y).mpr hy⟩

end PiDefinable

namespace Delta0Function

theorem snocFamily {m q : ℕ} {f : Fin m → (Fin q → M) → M}
    (hf : ∀ j, Delta0Function (f j)) {g : (Fin q → M) → M}
    (hg : Delta0Function g) (j : Fin (m + 1)) :
    Delta0Function (Fin.snoc (α := fun _ ↦ (Fin q → M) → M) f g j) := by
  cases j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  · exact hg
  · exact hf _

theorem termEval {m q : ℕ} (t : L2Term m)
    (f : Fin m → (Fin q → M) → M) (hf : ∀ j, Delta0Function (f j)) :
    Delta0Function (fun v ↦ t.eval (fun j ↦ f j v)) := by
  induction t with
  | var j => exact hf j
  | zero => exact .const 0
  | one => exact .const 1
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | exp2 _ ih => exact ih.exp2

end Delta0Function

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a}) (hI0 : ModelsISigma 0 M ∅)

theorem ofDefinable_eq_iff {f g : (Fin 1 → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    ofDefinable a U hI0 hf = ofDefinable a U hI0 hg ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}), f ![i.1] = g ![i.1] := by
  rw [Subtype.ext_iff]
  exact ArithGerm.ofFunction_eq_iff U

theorem ofDefinable_le_iff {f g : (Fin 1 → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    ofDefinable a U hI0 hf ≤ ofDefinable a U hI0 hg ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}), f ![i.1] ≤ g ![i.1] := Iff.rfl

theorem ofDefinable_lt_iff {f g : (Fin 1 → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    ofDefinable a U hI0 hf < ofDefinable a U hI0 hg ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}), f ![i.1] < g ![i.1] :=
  ArithGerm.ofFunction_lt_iff U

theorem eval_ofDefinable {m : ℕ} (t : L2Term m)
    (f : Fin m → (Fin 1 → M) → M) (hf : ∀ j, Delta0Function (f j)) :
    t.eval (fun j ↦ ofDefinable a U hI0 (hf j)) =
      ofDefinable a U hI0 (Delta0Function.termEval t f hf) := by
  apply Subtype.ext
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add _ _ ih₁ ih₂ => change _ + _ = _; rw [ih₁, ih₂]; rfl
  | mul _ _ ih₁ ih₂ => change _ * _ = _; rw [ih₁, ih₂]; rfl
  | exp2 _ ih => change exp2 _ = _; rw [ih]; rfl

theorem exists_definable_representative (x : Carrier a U hI0) :
    ∃ (f : (Fin 1 → M) → M) (hf : Delta0Function f), ofDefinable a U hI0 hf = x := by
  obtain ⟨K, c, hx⟩ := x.2
  exact ⟨(fun v ↦ seqAt K c (v 0)),
    Delta0Function.seq hI0 (.const K) (.const c) (.var 0), Subtype.ext hx⟩

theorem snoc_ofDefinable {m : ℕ} (f : Fin m → (Fin 1 → M) → M)
    (hf : ∀ j, Delta0Function (f j)) {g : (Fin 1 → M) → M} (hg : Delta0Function g) :
    Fin.snoc (fun j ↦ ofDefinable a U hI0 (hf j)) (ofDefinable a U hI0 hg) =
      fun j ↦ ofDefinable a U hI0 (Delta0Function.snocFamily hf hg j) := by
  ext j
  cases j using Fin.lastCases <;> simp

omit [ExpArith M] in
theorem snoc_eval_function {m : ℕ} (f : Fin m → (Fin 1 → M) → M)
    (g : (Fin 1 → M) → M) (i : M) :
    (fun j ↦ Fin.snoc (α := fun _ ↦ (Fin 1 → M) → M) f g j ![i]) =
      Fin.snoc (fun j ↦ f j ![i]) (g ![i]) := by
  ext j
  cases j using Fin.lastCases <;> simp

end CodedUltrapower

end Pigeonhole_Principle
