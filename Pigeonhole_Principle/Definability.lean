module

public import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def Delta0Definable {n : ℕ} (P : (Fin n → M) → Prop) : Prop :=
  ∃ m : ℕ, ∃ a : Fin m → M, ∃ φ : L2Formula (m + n) 0,
    φ.IsSigma0 ∧ ∀ v, φ.Holds (Fin.append a v) Fin.elim0 ↔ P v

def TermDefinable {n : ℕ} (f : (Fin n → M) → M) : Prop :=
  ∃ m : ℕ, ∃ a : Fin m → M, ∃ t : L2Term (m + n),
    ∀ v, t.eval (Fin.append a v) = f v

namespace Delta0Definable

variable {n p : ℕ} {P Q : (Fin n → M) → Prop}

theorem of_formula_params {m : ℕ} (φ : L2Formula (m + n) 0)
    (hφ : φ.IsSigma0) (a : Fin m → M) :
    Delta0Definable (fun v ↦ φ.Holds (Fin.append a v) Fin.elim0) :=
  ⟨m, a, φ, hφ, fun _ ↦ Iff.rfl⟩

theorem of_formula (φ : L2Formula n 0) (hφ : φ.IsSigma0) :
    Delta0Definable (fun v : Fin n → M ↦ φ.Holds v Fin.elim0) := by
  refine ⟨0, Fin.elim0, φ.renameVars (Fin.natAdd 0), hφ.renameVars _, fun v ↦ ?_⟩
  rw [L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.append_right _ _ i) (fun _ ↦ rfl)

theorem congr (hP : Delta0Definable P) (h : ∀ v, P v ↔ Q v) :
    Delta0Definable Q := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  exact ⟨m, a, φ, hφ, fun v ↦ (heq v).trans (h v)⟩

theorem not (hP : Delta0Definable P) :
    Delta0Definable (fun v ↦ ¬ P v) := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  exact ⟨m, a, φ.not, hφ.not, fun v ↦
    (L2Formula.holds_not φ (Fin.append a v) Fin.elim0).trans (not_congr (heq v))⟩

theorem and (hP : Delta0Definable P) (hQ : Delta0Definable Q) :
    Delta0Definable (fun v ↦ P v ∧ Q v) := by
  obtain ⟨m₁, a₁, φ₁, hφ₁, heq₁⟩ := hP
  obtain ⟨m₂, a₂, φ₂, hφ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (m₁ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, (φ₁.renameVars ρ₁).and (φ₂.renameVars ρ₂),
    .and (hφ₁.renameVars _) (hφ₂.renameVars _), fun v ↦ ?_⟩
  have hv₁ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₁ = Fin.append a₁ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [L2Formula.holds_and, L2Formula.holds_renameVars, hv₁, hv₂, heq₁, heq₂]

theorem or (hP : Delta0Definable P) (hQ : Delta0Definable Q) :
    Delta0Definable (fun v ↦ P v ∨ Q v) :=
  (hP.not.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem imp (hP : Delta0Definable P) (hQ : Delta0Definable Q) :
    Delta0Definable (fun v ↦ P v → Q v) :=
  (hP.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem iff (hP : Delta0Definable P) (hQ : Delta0Definable Q) :
    Delta0Definable (fun v ↦ P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun _ ↦ by tauto)

theorem reindex (hP : Delta0Definable P) (ρ : Fin n → Fin p) :
    Delta0Definable (fun v ↦ P (v ∘ ρ)) := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  let ρ' : Fin (m + n) → Fin (m + p) :=
    Fin.addCases (Fin.castAdd p) (fun i ↦ Fin.natAdd m (ρ i))
  refine ⟨m, a, φ.renameVars ρ', hφ.renameVars _, fun v ↦ ?_⟩
  rw [L2Formula.holds_renameVars]
  have hv : Fin.append a v ∘ ρ' = Fin.append a (v ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hv, heq]

theorem specialize_last {P : (Fin (n + 1) → M) → Prop}
    (hP : Delta0Definable P) (b : M) :
    Delta0Definable (fun v ↦ P (Fin.snoc v b)) := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  let ρ : Fin (m + (n + 1)) → Fin ((m + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n i.castSucc)
      (Fin.lastCases (Fin.castAdd n (Fin.last m)) (Fin.natAdd (m + 1)))
  refine ⟨m + 1, Fin.snoc a b, φ.renameVars ρ, hφ.renameVars _, fun v ↦ ?_⟩
  rw [L2Formula.holds_renameVars]
  have hv : Fin.append (Fin.snoc a b) v ∘ ρ = Fin.append a (Fin.snoc v b) := by
    funext i
    refine Fin.addCases (fun j ↦ by simp [ρ]) (fun j ↦ ?_) i
    simp only [Function.comp_apply, ρ, Fin.addCases_right, Fin.append_right]
    cases j using Fin.lastCases <;> simp
  rw [hv, heq]

theorem truth : Delta0Definable (fun _ : Fin n → M ↦ True) :=
  (of_formula (.top : L2Formula n 0) .top).congr
    (fun _ ↦ L2Formula.holds_top _ _)

theorem falsity : Delta0Definable (fun _ : Fin n → M ↦ False) :=
  (of_formula (.falsum : L2Formula n 0) .falsum).congr (fun _ ↦ Iff.rfl)

theorem fin_all {q : ℕ} {P : Fin q → (Fin n → M) → Prop}
    (hP : ∀ i, Delta0Definable (P i)) :
    Delta0Definable (fun v ↦ ∀ i, P i v) := by
  induction q with
  | zero => exact truth.congr (fun _ ↦ by simp)
  | succ q ih =>
    exact ((hP 0).and (ih (fun i ↦ hP i.succ))).congr
      (fun _ ↦ ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i,
        fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩)

theorem term_eq (t u : L2Term n) :
    Delta0Definable (fun v : Fin n → M ↦ t.eval v = u.eval v) :=
  (of_formula (.eq t u) (.eq _ _)).congr (fun _ ↦ Iff.rfl)

theorem term_le (t u : L2Term n) :
    Delta0Definable (fun v : Fin n → M ↦ t.eval v ≤ u.eval v) :=
  (of_formula (.le t u) (.le _ _)).congr (fun _ ↦ Iff.rfl)

theorem term_lt (t u : L2Term n) :
    Delta0Definable (fun v : Fin n → M ↦ t.eval v < u.eval v) :=
  (term_le u t).not.congr (fun _ ↦ not_le)

theorem bounded_ex {P : (Fin (n + 1) → M) → Prop} {b : (Fin n → M) → M}
    (hP : Delta0Definable P) (hb : TermDefinable b) :
    Delta0Definable (fun v ↦ ∃ x < b v, P (Fin.snoc v x)) := by
  obtain ⟨m₁, a₁, φ, hφ, heq⟩ := hP
  obtain ⟨m₂, a₂, t, ht⟩ := hb
  let ρ₁ : Fin (m₁ + (n + 1)) → Fin ((m₁ + m₂) + (n + 1)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + 1) (Fin.castAdd m₂ i))
      (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, .bdExLt (t.rename ρ₂) (φ.renameVars ρ₁),
    .bdExLt _ (hφ.renameVars _), fun v ↦ ?_⟩
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [L2Formula.holds_bdExLt, L2Term.eval_rename, hv₂, ht,
    L2Formula.holds_renameVars]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hv₁ : Fin.snoc (Fin.append (Fin.append a₁ a₂) v) x ∘ ρ₁ =
      Fin.append a₁ (Fin.snoc v x) := by
    rw [← Fin.append_snoc]
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  rw [hv₁, heq]

theorem bounded_all {P : (Fin (n + 1) → M) → Prop} {b : (Fin n → M) → M}
    (hP : Delta0Definable P) (hb : TermDefinable b) :
    Delta0Definable (fun v ↦ ∀ x < b v, P (Fin.snoc v x)) :=
  (hP.not.bounded_ex hb).not.congr (fun _ ↦ by simp)

theorem induction {P : (Fin 1 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅)
    (h0 : P ![0]) (hstep : ∀ x, P ![x] → P ![x + 1]) :
    ∀ x, P ![x] := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  have hv (x : M) : φ.Holds (Fin.snoc a x) Fin.elim0 ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  exact fun x ↦ (hv x).mp (hI0 φ hφ a Fin.elim0 (fun j ↦ j.elim0)
    ((hv 0).mpr h0) (fun y hy ↦ (hv (y + 1)).mpr (hstep y ((hv y).mp hy))) x)

end Delta0Definable

namespace TermDefinable

variable {n p : ℕ} {f g : (Fin n → M) → M}

theorem of_term (t : L2Term n) : TermDefinable (fun v : Fin n → M ↦ t.eval v) := by
  refine ⟨0, Fin.elim0, t.rename (Fin.natAdd 0), fun v ↦ ?_⟩
  rw [L2Term.eval_rename]
  congr 1
  funext i
  exact Fin.append_right _ _ i

theorem congr (hf : TermDefinable f) (h : ∀ v, f v = g v) : TermDefinable g := by
  obtain ⟨m, a, t, ht⟩ := hf
  exact ⟨m, a, t, fun v ↦ (ht v).trans (h v)⟩

theorem var (i : Fin n) : TermDefinable (fun v : Fin n → M ↦ v i) :=
  of_term (.var i)

theorem const (b : M) : TermDefinable (fun _ : Fin n → M ↦ b) := by
  refine ⟨1, fun _ ↦ b, .var (Fin.castAdd n (0 : Fin 1)), fun v ↦ ?_⟩
  simp only [L2Term.eval_var, Fin.append_left]

theorem reindex (hf : TermDefinable f) (ρ : Fin n → Fin p) :
    TermDefinable (fun v ↦ f (v ∘ ρ)) := by
  obtain ⟨m, a, t, ht⟩ := hf
  let ρ' : Fin (m + n) → Fin (m + p) :=
    Fin.addCases (Fin.castAdd p) (fun i ↦ Fin.natAdd m (ρ i))
  refine ⟨m, a, t.rename ρ', fun v ↦ ?_⟩
  rw [L2Term.eval_rename]
  have hv : Fin.append a v ∘ ρ' = Fin.append a (v ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hv, ht]

theorem exp2 (hf : TermDefinable f) :
    TermDefinable (fun v ↦ ExpArith.exp2 (f v)) := by
  obtain ⟨m, a, t, ht⟩ := hf
  exact ⟨m, a, .exp2 t, fun v ↦ by simp only [L2Term.eval_exp2, ht]⟩

theorem add (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable (fun v ↦ f v + g v) := by
  obtain ⟨m₁, a₁, t₁, ht₁⟩ := hf
  obtain ⟨m₂, a₂, t₂, ht₂⟩ := hg
  let ρ₁ : Fin (m₁ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, .add (t₁.rename ρ₁) (t₂.rename ρ₂), fun v ↦ ?_⟩
  have hv₁ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₁ = Fin.append a₁ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [L2Term.eval_add, L2Term.eval_rename, hv₁, hv₂, ht₁, ht₂]

theorem mul (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable (fun v ↦ f v * g v) := by
  obtain ⟨m₁, a₁, t₁, ht₁⟩ := hf
  obtain ⟨m₂, a₂, t₂, ht₂⟩ := hg
  let ρ₁ : Fin (m₁ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, .mul (t₁.rename ρ₁) (t₂.rename ρ₂), fun v ↦ ?_⟩
  have hv₁ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₁ = Fin.append a₁ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [L2Term.eval_mul, L2Term.eval_rename, hv₁, hv₂, ht₁, ht₂]

end TermDefinable

end Pigeonhole_Principle
