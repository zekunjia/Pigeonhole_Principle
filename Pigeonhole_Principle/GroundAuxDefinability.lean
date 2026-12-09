module

public import Pigeonhole_Principle.GroundAuxSource

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundMatrix GroundCode
universe u
variable {M : Type u} [ExpArith M] {r : ℕ}

private theorem finite_ex (P : ℕ → (Fin r → M) → Prop)
    (h : ∀ n, FirstOrderDefinable (P n)) (K : ℕ) :
    FirstOrderDefinable (fun v ↦ ∃ n < K, P n v) := by
  induction K with
  | zero => exact FirstOrderDefinable.falsity.congr (by simp)
  | succ k ih =>
    apply (ih.or (h k)).congr
    intro v
    constructor
    · rintro (⟨n,hn,hp⟩ | hp)
      · exact ⟨n,by omega,hp⟩
      · exact ⟨k,by omega,hp⟩
    · rintro ⟨n,hn,hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hl|rfl
      · exact Or.inl ⟨_,hl,hp⟩
      · exact Or.inr hp

private theorem syntax_ex (A : ℕ → Type) (key : {n : ℕ} → A n → ℕ)
    (inj : ∀ n, Function.Injective (@key n))
    (P : (n : ℕ) → A n → (Fin r → M) → Prop)
    (defP : ∀ n t, FirstOrderDefinable (P n t)) (K : ℕ) :
    FirstOrderDefinable (fun v ↦ ∃ n t, n < K ∧ key t < K ∧ P n t v) := by
  have atKey (n j : ℕ) : FirstOrderDefinable (fun v ↦ ∃ t : A n, key t = j ∧ P n t v) := by
    classical
    by_cases has : ∃ t : A n, key t = j
    · obtain ⟨t,ht⟩ := has
      exact (defP n t).congr (fun _ ↦ ⟨fun h ↦ ⟨t,ht,h⟩,fun ⟨s,hs,h⟩ ↦ (inj n (hs.trans ht.symm)) ▸ h⟩)
    · exact FirstOrderDefinable.falsity.congr (fun _ ↦ ⟨False.elim,fun ⟨t,ht,_⟩ ↦ has ⟨t,ht⟩⟩)
  apply (finite_ex _ (fun n ↦ finite_ex _ (atKey n) K) K).congr
  intro v
  constructor
  · rintro ⟨n,hn,j,hj,t,he,h⟩
    exact ⟨n,t,hn,he.symm ▸ hj,h⟩
  · rintro ⟨n,t,hn,hj,h⟩
    exact ⟨n,hn,key t,hj,t,rfl,h⟩

private theorem read_def (h0 : ModelsISigma 0 M ∅) {X : Set M}
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) (f : F r) :
    FirstOrderDefinable (fun v ↦ f.eval v ∈ X) :=
  hx.comp ![f.eval] (by intro i; fin_cases i; exact .of_delta0 (f.delta0 h0))

private theorem sat_def (h0 : ModelsISigma 0 M ∅) {X : Set M}
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X))
    {n : ℕ} (φ : FOFormula n) (v : Fin n → F r) :
    FirstOrderDefinable (fun x ↦ sat X (canonicalCounter formulaKey) φ (fun i ↦ (v i).eval x)) := by
  cases φ with
  | falsum => simpa only [sat] using (FirstOrderDefinable.falsity (M := M) (q := r))
  | mem i _ => exact i.elim0
  | eq s t =>
    simpa only [sat,atomF_eval,UniformBoundedFunction.eval_const,Nat.cast_zero,term_eval] using
      read_def h0 hx (atomF (.const 0) (term v s) (term v t))
  | le s t =>
    simpa only [sat,atomF_eval,UniformBoundedFunction.eval_const,Nat.cast_one,term_eval] using
      read_def h0 hx (atomF (.const 1) (term v s) (term v t))
  | imp φ ψ => simpa only [sat] using (sat_def h0 hx φ v).imp (sat_def h0 hx ψ v)
  | all φ =>
    simp only [sat]
    apply (sat_def h0 hx φ (Fin.snoc v (witness φ v))).congr
    intro x
    apply iff_of_eq
    apply congrArg (sat X _ φ)
    ext i
    cases i using Fin.lastCases <;> simp [witness_eval]
termination_by sizeOf φ

private theorem eq_def (h0 : ModelsISigma 0 M ∅) (a b : F r) :
    FirstOrderDefinable (fun v : Fin r → M ↦ a.eval v = b.eval v) :=
  .of_delta0 ((a.delta0 h0).eq (b.delta0 h0))

theorem source_definable (h0 : ModelsISigma 0 M ∅) {X : Set M}
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) (K : ℕ) :
    FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ source X K) := by
  let q : F 1 := .var 0
  let tag := q.unpairLeft
  let s := q.unpairRight.unpairLeft
  let t := q.unpairRight.unpairRight
  have test (i : ℕ) := eq_def h0 tag (.const i)
  have grammar (A : ℕ → Type) (key : {n : ℕ} → A n → ℕ) (inj : ∀ n, Function.Injective (@key n)) :
      FirstOrderDefinable (fun v : Fin 1 → M ↦ srcG A key K (s.eval v) (t.eval v)) := by
    simpa only [srcG,UniformBoundedFunction.eval_const] using syntax_ex A key inj _ (fun n a ↦ (eq_def h0 s (.const n)).and (eq_def h0 t (.const (key a)))) K
  let env (e : F 1) {n : ℕ} (i : Fin n) := e.rowAt (.const i.val)
  have vdef : FirstOrderDefinable (fun v : Fin 1 → M ↦ srcV K (s.unpairLeft.eval v) (s.unpairRight.eval v)
      (t.unpairLeft.eval v) (t.unpairRight.eval v)) := by
    apply syntax_ex L2Term termKey (fun _ ↦ termKey_injective)
    intro n a
    simpa only [UniformBoundedFunction.eval_const] using (eq_def h0 s.unpairLeft (.const n)).and ((eq_def h0 s.unpairRight (.const (termKey a))).and
      ((eq_def h0 (term (env t.unpairLeft) a) t.unpairRight).congr (by simp [term_eval,env])))
  have fdef : FirstOrderDefinable (fun v : Fin 1 → M ↦ srcT X K (s.eval v) (t.eval v)) := by
    apply syntax_ex FOFormula formulaKey (fun _ ↦ formulaKey_injective)
    intro n φ
    simpa only [UniformBoundedFunction.eval_const] using (eq_def h0 s (.const (formulaKey φ))).and ((sat_def h0 hx φ (env t)).congr (by simp [env]))
  change FirstOrderDefinable (fun v : Fin 1 → M ↦ (_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _)
  simpa only [tag,s,t,q,UniformBoundedFunction.eval_var,UniformBoundedFunction.eval_const,UniformBoundedFunction.eval_unpairLeft,UniformBoundedFunction.eval_unpairRight,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (((test 0).or (test 1)).and hx).or (((test 2).and (grammar L2Term termKey (fun _ ↦ termKey_injective))).or
    (((test 3).and (grammar FOFormula formulaKey (fun _ ↦ formulaKey_injective))).or
      (((test 4).and vdef).or ((test 5).and fdef))))

end Pigeonhole_Principle.UniversalSequence.GroundAux
