module

public import Pigeonhole_Principle.Definability
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def Delta0Function {n : ℕ} (f : (Fin n → M) → M) : Prop :=
  Delta0Definable (fun v : Fin (n + 1) → M ↦
    f (fun i ↦ v i.castSucc) = v (Fin.last n)) ∧
  ∃ b : (Fin n → M) → M, TermDefinable b ∧ ∀ v, f v < b v

namespace TermDefinable

theorem fin_sum {n q : ℕ} {f : Fin q → (Fin n → M) → M}
    (hf : ∀ i, TermDefinable (f i)) :
    TermDefinable (fun v ↦ ∑ i, f i v) := by
  induction q with
  | zero => exact (const (n := n) (0 : M)).congr (fun _ ↦ by simp)
  | succ q ih =>
    exact ((hf 0).add (ih (fun i ↦ hf i.succ))).congr
      (fun v ↦ (Fin.sum_univ_succ (fun i ↦ f i v)).symm)

theorem graph {n : ℕ} {f : (Fin n → M) → M} (hf : TermDefinable f) :
    Delta0Definable (fun v : Fin (n + 1) → M ↦
      f (fun i ↦ v i.castSucc) = v (Fin.last n)) := by
  obtain ⟨m, a, t, ht⟩ := hf
  refine ⟨m, a, .eq t.lift (.var (Fin.last (m + n))), .eq _ _, fun v ↦ ?_⟩
  simp only [L2Formula.holds_eq, L2Term.lift_def, L2Term.eval_rename, L2Term.eval_var]
  have hv : Fin.append a v ∘ Fin.castSucc = Fin.append a (fun i ↦ v i.castSucc) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
      rw [show (Fin.castAdd n j).castSucc = Fin.castAdd (n + 1) j from Fin.ext rfl]
      exact Fin.append_left a v j
    · simp
  rw [hv, ht]
  have hvlast : Fin.append a v (Fin.last (m + n)) = v (Fin.last n) :=
    Fin.append_right a v (Fin.last n)
  rw [hvlast]

theorem delta0Function {n : ℕ} {f : (Fin n → M) → M} (hf : TermDefinable f) :
    Delta0Function f :=
  ⟨hf.graph, fun v ↦ f v + 1, hf.add (const 1), fun _v ↦ ExpArith.lt_add_one _⟩

end TermDefinable

namespace Delta0Definable

theorem bounded_exs {n q : ℕ} {P : (Fin (n + q) → M) → Prop}
    {b : (Fin n → M) → M} (hP : Delta0Definable P) (hb : TermDefinable b) :
    Delta0Definable (fun v : Fin n → M ↦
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

theorem comp {n p : ℕ} {P : (Fin n → M) → Prop} (hP : Delta0Definable P)
    (f : Fin n → (Fin p → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    Delta0Definable (fun v ↦ P (fun i ↦ f i v)) := by
  classical
  choose b hb hfb using fun i ↦ (hf i).2
  let B : (Fin p → M) → M := fun v ↦ ∑ i, b i v
  have hB : TermDefinable B := TermDefinable.fin_sum hb
  have hbound (i : Fin n) (v : Fin p → M) : f i v < B v := by
    exact lt_of_lt_of_le (hfb i v)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ b j v)) (Finset.mem_univ i))
  have hgraphs (i : Fin n) : Delta0Definable (fun v : Fin (p + n) → M ↦
      f i (fun j ↦ v (Fin.castAdd n j)) = v (Fin.natAdd p i)) := by
    exact ((hf i).1.reindex
      (Fin.snoc (fun j : Fin p ↦ Fin.castAdd n j) (Fin.natAdd p i))).congr (fun v ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last])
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

end Delta0Definable

namespace Delta0Function

theorem congr {n : ℕ} {f g : (Fin n → M) → M} (hf : Delta0Function f)
    (h : ∀ v, f v = g v) : Delta0Function g := by
  obtain ⟨hg, b, hb, hlt⟩ := hf
  exact ⟨hg.congr (fun v ↦ by rw [h]), b, hb, fun v ↦ h v ▸ hlt v⟩

theorem var {n : ℕ} (i : Fin n) : Delta0Function (fun v : Fin n → M ↦ v i) :=
  (TermDefinable.var i).delta0Function

theorem const {n : ℕ} (a : M) : Delta0Function (fun _ : Fin n → M ↦ a) :=
  (TermDefinable.const a).delta0Function

theorem reindex {n p : ℕ} {f : (Fin n → M) → M}
    (hf : Delta0Function f) (ρ : Fin n → Fin p) :
    Delta0Function (fun v ↦ f (v ∘ ρ)) := by
  obtain ⟨hg, b, hb, hlt⟩ := hf
  refine ⟨?_, fun v ↦ b (v ∘ ρ), hb.reindex ρ, fun v ↦ hlt _⟩
  exact (hg.reindex (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last p))).congr
    (fun v ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]; rfl)

theorem seqAt (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 3 → M ↦ ExpArith.seqAt (v 0) (v 1) (v 2)) := by
  have hg : Delta0Definable (fun v : Fin 4 → M ↦
      ExpArith.seqAt (v 0) (v 1) (v 2) = v 3) := by
    exact (Delta0Definable.of_formula
      (seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3))
      (isSigma0_seqAtEqFormula _ _ _ _)).congr (fun v ↦ by
        simp only [holds_seqAtEqFormula_iff hI0, L2Term.eval_var])
  exact ⟨hg, fun v ↦ ExpArith.exp2 (v 0), (TermDefinable.var 0).exp2,
    fun v ↦ seqAt_lt hI0 _ _ _⟩

theorem bitM (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ ExpArith.bitM (v 0) (v 1)) := by
  have hg : Delta0Definable (fun v : Fin 3 → M ↦ ExpArith.bitM (v 0) (v 1) = v 2) := by
    exact (Delta0Definable.of_formula
      (bitMEqFormula (.var 0) (.var 1) (.var 2))
      (isSigma0_bitMEqFormula _ _ _)).congr (fun v ↦ by
        simp only [holds_bitMEqFormula_iff hI0, L2Term.eval_var])
  exact ⟨hg, fun _ ↦ 2, TermDefinable.const 2,
    fun v ↦ lt_of_le_of_lt (bitM_le_one hI0 _ _) one_lt_two⟩

theorem cardMask (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ ExpArith.cardMask (v 0) (v 1)) := by
  have hg : Delta0Definable (fun v : Fin 3 → M ↦ ExpArith.cardMask (v 0) (v 1) = v 2) := by
    exact (Delta0Definable.of_formula
      (cardMaskEqFormula (.var 0) (.var 1) (.var 2))
      (isSigma0_cardMaskEqFormula _ _ _)).congr (fun v ↦ by
        simp only [holds_cardMaskEqFormula_iff hI0, L2Term.eval_var])
  exact ⟨hg, fun v ↦ v 0 + 1, (TermDefinable.var 0).add (TermDefinable.const 1),
    fun v ↦ lt_of_le_of_lt (cardMask_le hI0 _ _) (ExpArith.lt_add_one _)⟩

end Delta0Function

end Pigeonhole_Principle
