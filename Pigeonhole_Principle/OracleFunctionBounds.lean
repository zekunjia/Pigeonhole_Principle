module

public import Pigeonhole_Principle.OracleBoundedComposition

@[expose] public section

namespace Pigeonhole_Principle.OracleDelta0Definable

variable {M : Type*} [ExpArith M] {Z : Set M} {q : ℕ}

theorem bounded_all_function {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OracleDelta0Definable Z P) (hb : Delta0Function b) :
    OracleDelta0Definable Z (fun v ↦ ∀ x < b v, P (Fin.snoc v x)) := by
  obtain ⟨B, hB, hbound⟩ := hb.2
  have hg : OracleDelta0Definable Z (fun v : Fin (q + 1) → M ↦
      v (Fin.last q) < b (Fin.init v)) :=
    .of_delta0 ((Delta0Function.var (Fin.last q)).lt (hb.reindex Fin.castSucc))
  refine ((hg.imp hP).bounded_all hB).congr fun v ↦ ?_
  simp only [Fin.snoc_last, Fin.init_snoc]
  constructor
  · intro h x hx
    exact h x (hx.trans (hbound v)) hx
  · exact fun h x _ hx ↦ h x hx

theorem bounded_ex_function {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OracleDelta0Definable Z P) (hb : Delta0Function b) :
    OracleDelta0Definable Z (fun v ↦ ∃ x < b v, P (Fin.snoc v x)) :=
  (hP.not.bounded_all_function hb).not.congr (fun _ ↦ by simp)

end Pigeonhole_Principle.OracleDelta0Definable
