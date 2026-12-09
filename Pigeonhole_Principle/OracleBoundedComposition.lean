module

public import Pigeonhole_Principle.OracleDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace OracleDelta0Definable

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem bounded_exs {n q : ℕ} {P : (Fin (n + q) → M) → Prop}
    {b : (Fin n → M) → M} (hP : OracleDelta0Definable Z P) (hb : TermDefinable b) :
    OracleDelta0Definable Z (fun v : Fin n → M ↦
      ∃ w : Fin q → M, (∀ i, w i < b v) ∧ P (Fin.append v w)) := by
  induction q with
  | zero =>
    exact hP.congr (fun v ↦ by
      constructor
      · intro h
        exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h⟩
      · rintro ⟨w, _, h⟩
        have hw : w = Fin.elim0 := funext fun i ↦ i.elim0
        simpa [hw] using h)
  | succ q ih =>
    have hex := hP.bounded_ex (hb.reindex (Fin.castAdd q))
    have h := ih hex
    refine h.congr fun v ↦ ?_
    have hv (w : Fin q → M) : Fin.append v w ∘ Fin.castAdd q = v := by
      funext i
      simp
    constructor
    · rintro ⟨w, hw, x, hx, hP⟩
      rw [hv] at hx
      refine ⟨Fin.snoc w x, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hx
        · exact hw _
      · simpa only [Fin.append_snoc] using hP
    · rintro ⟨w, hw, hP⟩
      refine ⟨Fin.init w, fun i ↦ hw i.castSucc, w (Fin.last q), ?_, ?_⟩
      · rw [hv]
        exact hw _
      · simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hP

theorem comp {n p : ℕ} {P : (Fin n → M) → Prop} (hP : OracleDelta0Definable Z P)
    (f : Fin n → (Fin p → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    OracleDelta0Definable Z (fun v ↦ P (fun i ↦ f i v)) := by
  classical
  choose b hb hfb using fun i ↦ (hf i).2
  let B : (Fin p → M) → M := fun v ↦ ∑ i, b i v
  have hB : TermDefinable B := TermDefinable.fin_sum hb
  have hbound (i : Fin n) (v : Fin p → M) : f i v < B v := by
    exact lt_of_lt_of_le (hfb i v)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ b j v)) (Finset.mem_univ i))
  have hgraphs (i : Fin n) : OracleDelta0Definable Z (fun v : Fin (p + n) → M ↦
      f i (fun j ↦ v (Fin.castAdd n j)) = v (Fin.natAdd p i)) := by
    exact of_delta0 (((hf i).1.reindex
      (Fin.snoc (fun j : Fin p ↦ Fin.castAdd n j) (Fin.natAdd p i))).congr (fun v ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]))
  have h := ((hP.reindex (Fin.natAdd p)).and (fin_all hgraphs)).bounded_exs hB
  refine h.congr fun v ↦ ?_
  simp only [Fin.append_left, Fin.append_right]
  have henv (w : Fin n → M) : Fin.append v w ∘ Fin.natAdd p = w := by
    funext i
    simp
  constructor
  · rintro ⟨w, _, hw, heq⟩
    have heq' : (fun i ↦ f i v) = w := funext heq
    simpa only [henv, heq'] using hw
  · intro hv
    exact ⟨fun i ↦ f i v, fun i ↦ hbound i v, by simpa only [henv] using hv, fun _ ↦ rfl⟩

theorem oracle_mem {n : ℕ} {f : (Fin n → M) → M} (hf : Delta0Function f) :
    OracleDelta0Definable Z (fun v ↦ f v ∈ Z) := by
  have hmem : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ v 0 ∈ Z) :=
    (of_formula (Z := Z) (.mem 0 (.var 0) : OracleFormula 1) (.mem _ _)).congr
      (fun _ ↦ by simp only [OracleHolds, L2Formula.holds_mem, L2Term.eval_var,
        Matrix.cons_val_zero])
  exact (hmem.comp ![f] (by intro i; fin_cases i; exact hf)).congr (fun _ ↦ Iff.rfl)

end OracleDelta0Definable

end Pigeonhole_Principle
