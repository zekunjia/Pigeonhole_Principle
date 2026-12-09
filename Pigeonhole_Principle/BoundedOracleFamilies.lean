module

public import Pigeonhole_Principle.OracleBoundedComposition

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem oracleDelta0_bounded_family {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) :
    ∀ {q : ℕ} (V : Fin m → (Fin q → M) → M)
      (_hV : ∀ j, TermDefinable (V j))
      (S : (Fin q → M) → Fin k → Set M),
      (∀ j, OracleDelta0Definable Z (fun v : Fin (q + 1) → M ↦
        v (Fin.last q) ∈ S (Fin.init v) j)) →
      OracleDelta0Definable Z
        (fun v : Fin q → M ↦ φ.Holds (fun j ↦ V j v) (S v)) := by
  induction hφ with
  | falsum => exact fun _ _ _ _ ↦ OracleDelta0Definable.falsity
  | eq s t =>
    intro q V hV S _hS
    exact .of_delta0 ((TermDefinable.eval s V hV).delta0Function.eq
      (TermDefinable.eval t V hV).delta0Function)
  | le s t =>
    intro q V hV S _hS
    exact .of_delta0 ((TermDefinable.eval s V hV).delta0Function.le
      (TermDefinable.eval t V hV).delta0Function)
  | mem j t =>
    intro q V hV S hS
    let f : Fin (q + 1) → (Fin q → M) → M :=
      Fin.snoc (fun i v ↦ v i) (fun v ↦ t.eval (fun i ↦ V i v))
    have hf : ∀ i, Delta0Function (f i) := by
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [f, Fin.snoc_last] using (TermDefinable.eval t V hV).delta0Function
      | cast i => simpa only [f, Fin.snoc_castSucc] using (Delta0Function.var (M := M) i)
    refine ((hS j).comp f hf).congr fun v ↦ ?_
    have he : (fun i ↦ f i v) = Fin.snoc v (t.eval (fun i ↦ V i v)) := by
      ext i
      cases i using Fin.lastCases <;> simp [f]
    change (fun i ↦ f i v) (Fin.last q) ∈ S (Fin.init (fun i ↦ f i v)) j ↔ _
    rw [he]
    simp only [Fin.snoc_last, Fin.init_snoc, L2Formula.holds_mem]
  | imp _ _ ihφ ihψ =>
    intro q V hV S hS
    exact (ihφ V hV S hS).imp (ihψ V hV S hS)
  | @bdAllLe m k b ψ _ ih =>
    intro q V hV S hS
    let V' : Fin (m + 1) → (Fin (q + 1) → M) → M :=
      Fin.snoc (fun j v ↦ V j (Fin.init v)) (fun v ↦ v (Fin.last q))
    let S' : (Fin (q + 1) → M) → Fin k → Set M := fun v ↦ S (Fin.init v)
    have hV' : ∀ j, TermDefinable (V' j) := by
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [V', Fin.snoc_last] using (TermDefinable.var (M := M) (Fin.last q))
      | cast j => simpa [V', Fin.init_def, Function.comp_def] using (hV j).reindex Fin.castSucc
    have hS' (j : Fin k) : OracleDelta0Definable Z
        (fun v : Fin ((q + 1) + 1) → M ↦ v (Fin.last (q + 1)) ∈ S' (Fin.init v) j) := by
      refine ((hS j).reindex (Fin.snoc (fun i : Fin q ↦ i.castSucc.castSucc)
        (Fin.last (q + 1)))).congr fun v ↦ ?_
      simp only [Function.comp_apply, Fin.snoc_last, Fin.init_def, Fin.snoc_castSucc, S']
    have hh := (ih V' hV' S' hS').bounded_all ((TermDefinable.eval b V hV).add (.const 1))
    refine hh.congr fun v ↦ ?_
    have he (x : M) : (fun j ↦ V' j (Fin.snoc v x)) =
        Fin.snoc (fun j ↦ V j v) x := by
      ext j
      cases j using Fin.lastCases <;> simp [V']
    simp only [he, S', Fin.init_snoc, lt_add_one_iff, L2Formula.holds_bdAllLe]
  | @bdExLe m k b ψ _ ih =>
    intro q V hV S hS
    let V' : Fin (m + 1) → (Fin (q + 1) → M) → M :=
      Fin.snoc (fun j v ↦ V j (Fin.init v)) (fun v ↦ v (Fin.last q))
    let S' : (Fin (q + 1) → M) → Fin k → Set M := fun v ↦ S (Fin.init v)
    have hV' : ∀ j, TermDefinable (V' j) := by
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [V', Fin.snoc_last] using (TermDefinable.var (M := M) (Fin.last q))
      | cast j => simpa [V', Fin.init_def, Function.comp_def] using (hV j).reindex Fin.castSucc
    have hS' (j : Fin k) : OracleDelta0Definable Z
        (fun v : Fin ((q + 1) + 1) → M ↦ v (Fin.last (q + 1)) ∈ S' (Fin.init v) j) := by
      refine ((hS j).reindex (Fin.snoc (fun i : Fin q ↦ i.castSucc.castSucc)
        (Fin.last (q + 1)))).congr fun v ↦ ?_
      simp only [Function.comp_apply, Fin.snoc_last, Fin.init_def, Fin.snoc_castSucc, S']
    have hh := (ih V' hV' S' hS').bounded_ex ((TermDefinable.eval b V hV).add (.const 1))
    refine hh.congr fun v ↦ ?_
    have he (x : M) : (fun j ↦ V' j (Fin.snoc v x)) =
        Fin.snoc (fun j ↦ V j v) x := by
      ext j
      cases j using Fin.lastCases <;> simp [V']
    simp only [he, S', Fin.init_snoc, lt_add_one_iff, L2Formula.holds_bdExLe]

end Pigeonhole_Principle
