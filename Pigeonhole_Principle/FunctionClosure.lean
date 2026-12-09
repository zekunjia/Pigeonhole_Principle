module

public import Pigeonhole_Principle.BoundedFunctions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem term_eval_mono {n : ℕ} (t : L2Term n) {v w : Fin n → M}
    (h : ∀ i, v i ≤ w i) : t.eval v ≤ t.eval w := by
  induction t with
  | var i => exact h i
  | zero => exact le_rfl
  | one => exact le_rfl
  | add t u iht ihu => exact add_le_add iht ihu
  | mul t u iht ihu => exact mul_le_mul iht ihu zero_le zero_le
  | exp2 t ih => exact exp2_mono ih

namespace TermDefinable

theorem eval {n p : ℕ} (t : L2Term n) (f : Fin n → (Fin p → M) → M)
    (hf : ∀ i, TermDefinable (f i)) :
    TermDefinable (fun v ↦ t.eval (fun i ↦ f i v)) := by
  induction t with
  | var i => exact hf i
  | zero => exact const 0
  | one => exact const 1
  | add t u iht ihu => exact iht.add ihu
  | mul t u iht ihu => exact iht.mul ihu
  | exp2 t ih => exact ih.exp2

theorem comp {n p : ℕ} {f : (Fin n → M) → M} (hf : TermDefinable f)
    (g : Fin n → (Fin p → M) → M) (hg : ∀ i, TermDefinable (g i)) :
    TermDefinable (fun v ↦ f (fun i ↦ g i v)) := by
  obtain ⟨m, a, t, ht⟩ := hf
  let fs : Fin (m + n) → (Fin p → M) → M :=
    Fin.addCases (fun i _ ↦ a i) g
  have hfs : ∀ i, TermDefinable (fs i) := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [fs, Fin.addCases_left] using (const (n := p) (a j))
    · simpa only [fs, Fin.addCases_right] using hg j
  exact (eval t fs hfs).congr (fun v ↦ by
    have heq : (fun i ↦ fs i v) = Fin.append a (fun i ↦ g i v) := by
      funext i
      exact Fin.addCases (fun j ↦ by simp [fs]) (fun j ↦ by simp [fs]) i
    rw [heq, ht])

end TermDefinable

namespace Delta0Function

theorem comp {n p : ℕ} {f : (Fin n → M) → M} (hf : Delta0Function f)
    (g : Fin n → (Fin p → M) → M) (hg : ∀ i, Delta0Function (g i)) :
    Delta0Function (fun v ↦ f (fun i ↦ g i v)) := by
  classical
  let gs : Fin (n + 1) → (Fin (p + 1) → M) → M :=
    Fin.snoc (fun i v ↦ g i (fun j ↦ v j.castSucc)) (fun v ↦ v (Fin.last p))
  have hgs : ∀ i, Delta0Function (gs i) := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [gs, Fin.snoc_last] using (var (M := M) (Fin.last p))
    | cast i => simpa only [gs, Fin.snoc_castSucc, Function.comp_def] using (hg i).reindex Fin.castSucc
  have hgraph := hf.1.comp gs hgs
  refine ⟨hgraph.congr (fun v ↦ by
    simp only [gs, Fin.snoc_last, Fin.snoc_castSucc]), ?_⟩
  obtain ⟨b, hb, hfb⟩ := hf.2
  choose c hc hgc using fun i ↦ (hg i).2
  refine ⟨fun v ↦ b (fun i ↦ c i v), hb.comp c hc, fun v ↦ ?_⟩
  apply lt_of_lt_of_le (hfb _)
  obtain ⟨m, a, t, ht⟩ := hb
  change b (fun i ↦ g i v) ≤ b (fun i ↦ c i v)
  rw [← ht (fun i ↦ g i v), ← ht (fun i ↦ c i v)]
  apply term_eval_mono
  exact Fin.addCases (fun i ↦ by simp)
    (fun i ↦ by simpa using le_of_lt (hgc i v))

theorem eq {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Definable (fun v ↦ f v = g v) := by
  have h := (Delta0Definable.term_eq (.var 0) (.var 1)).comp ![f, g]
    (by intro i; fin_cases i <;> assumption)
  exact h.congr (fun _ ↦ Iff.rfl)

theorem le {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Definable (fun v ↦ f v ≤ g v) := by
  have h := (Delta0Definable.term_le (.var 0) (.var 1)).comp ![f, g]
    (by intro i; fin_cases i <;> assumption)
  exact h.congr (fun _ ↦ Iff.rfl)

theorem lt {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Definable (fun v ↦ f v < g v) :=
  (hg.le hf).not.congr (fun _ ↦ not_le)

theorem add {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ f v + g v) := by
  have h := (TermDefinable.of_term (.add (.var 0) (.var 1))).delta0Function.comp ![f, g]
    (by intro i; fin_cases i <;> assumption)
  exact h.congr (fun _ ↦ rfl)

theorem mul {n : ℕ} {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ f v * g v) := by
  have h := (TermDefinable.of_term (.mul (.var 0) (.var 1))).delta0Function.comp ![f, g]
    (by intro i; fin_cases i <;> assumption)
  exact h.congr (fun _ ↦ rfl)

theorem exp2 {n : ℕ} {f : (Fin n → M) → M}
    (hf : Delta0Function f) :
    Delta0Function (fun v ↦ ExpArith.exp2 (f v)) := by
  have h := (TermDefinable.of_term (.exp2 (.var 0))).delta0Function.comp ![f]
    (by intro i; fin_cases i; exact hf)
  exact h.congr (fun _ ↦ rfl)

end Delta0Function

end Pigeonhole_Principle
