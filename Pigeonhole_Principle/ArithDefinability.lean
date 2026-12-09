module

public import Pigeonhole_Principle.HigherComprehension
public import Pigeonhole_Principle.DefinableColoring
public import Pigeonhole_Principle.CodedChoice
public import Pigeonhole_Principle.CodedSetOperations

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def ArithDefinable (polarity : Bool) (n : ℕ) {q : ℕ}
    (P : (Fin q → M) → Prop) : Prop :=
  ∃ p : ℕ, ∃ v : Fin p → M, ∃ φ : FOFormula (p + q),
    L2Formula.IsHier polarity n φ ∧
      ∀ x, FOHolds φ (Fin.append v x) ↔ P x

abbrev SigmaDefinable (n : ℕ) {q : ℕ} (P : (Fin q → M) → Prop) : Prop :=
  ArithDefinable true n P

abbrev PiDefinable (n : ℕ) {q : ℕ} (P : (Fin q → M) → Prop) : Prop :=
  ArithDefinable false n P

namespace ArithDefinable

variable {polarity : Bool} {n q q' : ℕ} {P Q : (Fin q → M) → Prop}

theorem of_formula_params {p : ℕ} (φ : FOFormula (p + q))
    (hφ : L2Formula.IsHier polarity n φ) (v : Fin p → M) :
    ArithDefinable polarity n (fun x ↦ FOHolds φ (Fin.append v x)) :=
  ⟨p, v, φ, hφ, fun _ ↦ Iff.rfl⟩

theorem of_formula (φ : FOFormula q) (hφ : L2Formula.IsHier polarity n φ) :
    ArithDefinable polarity n (fun x : Fin q → M ↦ FOHolds φ x) := by
  refine ⟨0, Fin.elim0, φ.renameVars (Fin.natAdd 0), hφ.substVars _, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.append_right _ _ i) (fun _ ↦ rfl)

theorem congr (hP : ArithDefinable polarity n P) (h : ∀ x, P x ↔ Q x) :
    ArithDefinable polarity n Q := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, hφ, fun x ↦ (heq x).trans (h x)⟩

theorem reindex (hP : ArithDefinable polarity n P) (ρ : Fin q → Fin q') :
    ArithDefinable polarity n (fun x ↦ P (x ∘ ρ)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  let ρ' : Fin (p + q) → Fin (p + q') :=
    Fin.addCases (Fin.castAdd q') (fun i ↦ Fin.natAdd p (ρ i))
  refine ⟨p, v, φ.renameVars ρ', hφ.substVars _, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  have hx : Fin.append v x ∘ ρ' = Fin.append v (x ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hx]
  exact heq _

theorem specialize_last {P : (Fin (q + 1) → M) → Prop}
    (hP : ArithDefinable polarity n P) (a : M) :
    ArithDefinable polarity n (fun x ↦ P (Fin.snoc x a)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  let ρ : Fin (p + (q + 1)) → Fin ((p + 1) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q i.castSucc)
      (Fin.lastCases (Fin.castAdd q (Fin.last p)) (Fin.natAdd (p + 1)))
  refine ⟨p + 1, Fin.snoc v a, φ.renameVars ρ, hφ.substVars _, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  have hx : Fin.append (Fin.snoc v a) x ∘ ρ = Fin.append v (Fin.snoc x a) := by
    funext i
    refine Fin.addCases (fun j ↦ by simp [ρ]) (fun j ↦ ?_) i
    simp only [Function.comp_apply, ρ, Fin.addCases_right, Fin.append_right]
    cases j using Fin.lastCases <;> simp
  rw [hx]
  exact heq _

theorem mono {n' : ℕ} (hP : ArithDefinable polarity n P) (h : n ≤ n') :
    ArithDefinable polarity n' P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, isHier_mono h hφ, heq⟩

theorem not (hP : ArithDefinable polarity n P) :
    ArithDefinable (!polarity) n (fun x ↦ ¬ P x) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isHier_not hφ
  exact ⟨p, v, ψ, hψ, fun x ↦
    (hψiff M (Fin.append v x) (emptySetAssignment M)).trans (not_congr (heq x))⟩

theorem and_delta0 (hP : ArithDefinable polarity n P) (hQ : Delta0Definable Q) :
    ArithDefinable polarity n (fun x ↦ P x ∧ Q x) := by
  obtain ⟨p₁, v₁, φ₁, hφ₁, heq₁⟩ := hP
  obtain ⟨p₂, v₂, φ₂, hφ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (p₁ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.castAdd p₂ i)) (Fin.natAdd (p₁ + p₂))
  let ρ₂ : Fin (p₂ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.natAdd p₁ i)) (Fin.natAdd (p₁ + p₂))
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isHier_and_sigma0
    (hφ₁.substVars (fun j ↦ .var (ρ₁ j))) (φ₂.renameVars ρ₂) (hφ₂.renameVars ρ₂)
  refine ⟨p₁ + p₂, Fin.append v₁ v₂, ψ, hψ, fun x ↦ ?_⟩
  have hx₁ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₁ = Fin.append v₁ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hx₂ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₂ = Fin.append v₂ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  have hψM := hψiff M (Fin.append (Fin.append v₁ v₂) x) (emptySetAssignment M)
  change ψ.Holds _ _ ↔ _
  rw [hψM]
  change (φ₁.renameVars ρ₁).Holds _ _ ∧ (φ₂.renameVars ρ₂).Holds _ _ ↔ _
  rw [L2Formula.holds_renameVars, L2Formula.holds_renameVars, hx₁, hx₂]
  exact and_congr (heq₁ x) (heq₂ x)

theorem or_delta0 (hP : ArithDefinable polarity n P) (hQ : Delta0Definable Q) :
    ArithDefinable polarity n (fun x ↦ P x ∨ Q x) := by
  have h := (hP.not.and_delta0 hQ.not).not.congr (fun x ↦ not_and_or)
  simpa only [Bool.not_not, not_not] using h

theorem guard_delta0 (hP : ArithDefinable polarity n P) (hQ : Delta0Definable Q) :
    ArithDefinable polarity n (fun x ↦ Q x → P x) := by
  have h : ArithDefinable (!(!polarity)) n (fun x ↦ Q x → P x) :=
    (hP.not.and_delta0 hQ).not.congr (fun x ↦ by tauto)
  simpa only [Bool.not_not] using h

theorem exists_bitmask {P : (Fin 1 → M) → Prop}
    (hP : ArithDefinable polarity n P) (hI : ModelsFirstOrderISigma n M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : FOHolds φ (Fin.snoc v x) ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  have hcode : ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ FOHolds φ (Fin.snoc v x) := by
    cases polarity with
    | true => exact hI.boundedComprehension φ hφ v a
    | false => exact hI.boundedComprehensionPi φ hφ v a
  obtain ⟨A, hA, hAiff⟩ := hcode
  exact ⟨A, hA, fun x hx ↦ (hAiff x hx).trans (hev x)⟩

theorem exists_least {P : (Fin 1 → M) → Prop}
    (hP : ArithDefinable polarity n P) (hI : ModelsFirstOrderISigma n M)
    (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] := by
  obtain ⟨a, ha⟩ := hex
  obtain ⟨A, _, hA⟩ := hP.exists_bitmask hI (a + 1)
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hD : Delta0Definable (fun w : Fin 1 → M ↦
      w 0 < a + 1 ∧ bitM A (w 0) = 1) :=
    ((Delta0Function.var 0).lt (.const (a + 1))).and
      ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1))
  obtain ⟨x, ⟨hx, hbit⟩, hmin⟩ := hD.exists_least hI0
    ⟨a, ExpArith.lt_add_one a, (hA a (ExpArith.lt_add_one a)).mpr ha⟩
  refine ⟨x, (hA x hx).mp hbit, fun y hy hPy ↦ ?_⟩
  exact hmin y hy ⟨lt_trans hy hx, (hA y (lt_trans hy hx)).mpr hPy⟩

end ArithDefinable

namespace SigmaDefinable

variable {n q q' : ℕ} {P Q : (Fin q → M) → Prop}

theorem of_formula_params {p : ℕ} (φ : FOFormula (p + q))
    (hφ : φ.IsSigma n) (v : Fin p → M) :
    SigmaDefinable n (fun x ↦ FOHolds φ (Fin.append v x)) :=
  ArithDefinable.of_formula_params φ hφ v

theorem of_formula (φ : FOFormula q) (hφ : φ.IsSigma n) :
    SigmaDefinable n (fun x : Fin q → M ↦ FOHolds φ x) :=
  ArithDefinable.of_formula φ hφ

theorem congr (hP : SigmaDefinable n P) (h : ∀ x, P x ↔ Q x) : SigmaDefinable n Q :=
  ArithDefinable.congr hP h

theorem reindex (hP : SigmaDefinable n P) (ρ : Fin q → Fin q') :
    SigmaDefinable n (fun x ↦ P (x ∘ ρ)) := ArithDefinable.reindex hP ρ

theorem specialize_last {P : (Fin (q + 1) → M) → Prop}
    (hP : SigmaDefinable n P) (a : M) :
    SigmaDefinable n (fun x ↦ P (Fin.snoc x a)) := ArithDefinable.specialize_last hP a

theorem mono {n' : ℕ} (hP : SigmaDefinable n P) (h : n ≤ n') : SigmaDefinable n' P :=
  ArithDefinable.mono hP h

theorem not (hP : SigmaDefinable n P) : PiDefinable n (fun x ↦ ¬ P x) :=
  ArithDefinable.not hP

theorem and_delta0 (hP : SigmaDefinable n P) (hQ : Delta0Definable Q) :
    SigmaDefinable n (fun x ↦ P x ∧ Q x) := ArithDefinable.and_delta0 hP hQ

theorem or_delta0 (hP : SigmaDefinable n P) (hQ : Delta0Definable Q) :
    SigmaDefinable n (fun x ↦ P x ∨ Q x) := ArithDefinable.or_delta0 hP hQ

theorem guard_delta0 (hP : SigmaDefinable n P) (hQ : Delta0Definable Q) :
    SigmaDefinable n (fun x ↦ Q x → P x) := ArithDefinable.guard_delta0 hP hQ

theorem exists_bitmask {P : (Fin 1 → M) → Prop} (hP : SigmaDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] :=
  ArithDefinable.exists_bitmask hP hI a

theorem exists_least {P : (Fin 1 → M) → Prop} (hP : SigmaDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] :=
  ArithDefinable.exists_least hP hI hex

theorem pi_succ {n q : ℕ} {P : (Fin q → M) → Prop}
    (hP : SigmaDefinable n P) : PiDefinable (n + 1) P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, L2Formula.IsPi.of_isSigma hφ, heq⟩

theorem ex {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    (hP : SigmaDefinable (n + 1) P) :
    SigmaDefinable (n + 1) (fun x ↦ ∃ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  refine ⟨p, v, φ.ex, L2Formula.IsSigma.ex hφ, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_ex]
  refine exists_congr fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

end SigmaDefinable

namespace PiDefinable

variable {n q q' : ℕ} {P Q : (Fin q → M) → Prop}

theorem of_formula_params {p : ℕ} (φ : FOFormula (p + q))
    (hφ : φ.IsPi n) (v : Fin p → M) :
    PiDefinable n (fun x ↦ FOHolds φ (Fin.append v x)) :=
  ArithDefinable.of_formula_params φ hφ v

theorem of_formula (φ : FOFormula q) (hφ : φ.IsPi n) :
    PiDefinable n (fun x : Fin q → M ↦ FOHolds φ x) :=
  ArithDefinable.of_formula φ hφ

theorem congr (hP : PiDefinable n P) (h : ∀ x, P x ↔ Q x) : PiDefinable n Q :=
  ArithDefinable.congr hP h

theorem reindex (hP : PiDefinable n P) (ρ : Fin q → Fin q') :
    PiDefinable n (fun x ↦ P (x ∘ ρ)) := ArithDefinable.reindex hP ρ

theorem specialize_last {P : (Fin (q + 1) → M) → Prop}
    (hP : PiDefinable n P) (a : M) :
    PiDefinable n (fun x ↦ P (Fin.snoc x a)) := ArithDefinable.specialize_last hP a

theorem mono {n' : ℕ} (hP : PiDefinable n P) (h : n ≤ n') : PiDefinable n' P :=
  ArithDefinable.mono hP h

theorem not (hP : PiDefinable n P) : SigmaDefinable n (fun x ↦ ¬ P x) :=
  ArithDefinable.not hP

theorem and_delta0 (hP : PiDefinable n P) (hQ : Delta0Definable Q) :
    PiDefinable n (fun x ↦ P x ∧ Q x) := ArithDefinable.and_delta0 hP hQ

theorem or_delta0 (hP : PiDefinable n P) (hQ : Delta0Definable Q) :
    PiDefinable n (fun x ↦ P x ∨ Q x) := ArithDefinable.or_delta0 hP hQ

theorem guard_delta0 (hP : PiDefinable n P) (hQ : Delta0Definable Q) :
    PiDefinable n (fun x ↦ Q x → P x) := ArithDefinable.guard_delta0 hP hQ

theorem exists_bitmask {P : (Fin 1 → M) → Prop} (hP : PiDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] :=
  ArithDefinable.exists_bitmask hP hI a

theorem exists_least {P : (Fin 1 → M) → Prop} (hP : PiDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] :=
  ArithDefinable.exists_least hP hI hex

theorem sigma_succ {n q : ℕ} {P : (Fin q → M) → Prop}
    (hP : PiDefinable n P) : SigmaDefinable (n + 1) P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, L2Formula.IsSigma.of_isPi hφ, heq⟩

theorem all {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    (hP : PiDefinable (n + 1) P) :
    PiDefinable (n + 1) (fun x ↦ ∀ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  refine ⟨p, v, φ.all, L2Formula.IsPi.all hφ, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_all]
  refine forall_congr' fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

end PiDefinable

namespace Delta0Definable

theorem arith {q : ℕ} {P : (Fin q → M) → Prop}
    (hP : Delta0Definable P) (polarity : Bool) (n : ℕ) :
    ArithDefinable polarity n P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, L2Formula.IsHier.of_isSigma0 hφ, heq⟩

theorem sigma {q : ℕ} {P : (Fin q → M) → Prop}
    (hP : Delta0Definable P) (n : ℕ) : SigmaDefinable n P := hP.arith true n

theorem pi {q : ℕ} {P : (Fin q → M) → Prop}
    (hP : Delta0Definable P) (n : ℕ) : PiDefinable n P := hP.arith false n

end Delta0Definable

namespace PiDefinable

theorem bounded_all {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : PiDefinable n P) (hb : TermDefinable b) :
    PiDefinable n (fun x ↦ ∀ y < b x, P (Fin.snoc x y)) := by
  obtain ⟨p₁, v₁, φ, hφ, heq⟩ := hP
  obtain ⟨p₂, v₂, t, ht⟩ := hb
  let ρ₁ : Fin (p₁ + (q + 1)) → Fin ((p₁ + p₂) + (q + 1)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (q + 1) (Fin.castAdd p₂ i))
      (Fin.natAdd (p₁ + p₂))
  let ρ₂ : Fin (p₂ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.natAdd p₁ i)) (Fin.natAdd (p₁ + p₂))
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isPi_boundedAll_lt (M := M)
    (t.rename ρ₂) (L2Formula.IsPi.renameVars hφ ρ₁)
  refine ⟨p₁ + p₂, Fin.append v₁ v₂, ψ, hψ, fun x ↦ ?_⟩
  have hx₂ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₂ = Fin.append v₂ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  change ψ.Holds _ _ ↔ _
  rw [hψiff, L2Term.eval_rename, hx₂, ht]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [L2Formula.holds_renameVars]
  have hx₁ : Fin.snoc (Fin.append (Fin.append v₁ v₂) x) y ∘ ρ₁ =
      Fin.append v₁ (Fin.snoc x y) := by
    rw [← Fin.append_snoc]
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  rw [hx₁]
  exact heq _

end PiDefinable

namespace SigmaDefinable

theorem bounded_ex {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : SigmaDefinable n P) (hb : TermDefinable b) :
    SigmaDefinable n (fun x ↦ ∃ y < b x, P (Fin.snoc x y)) :=
  (hP.not.bounded_all hb).not.congr (fun _ ↦ by simp)

theorem bounded_exs {n q r : ℕ} {P : (Fin (q + r) → M) → Prop}
    {b : (Fin q → M) → M} (hP : SigmaDefinable n P) (hb : TermDefinable b) :
    SigmaDefinable n (fun x : Fin q → M ↦
      ∃ w : Fin r → M, (∀ i, w i < b x) ∧ P (Fin.append x w)) := by
  induction r with
  | zero =>
    exact hP.congr (fun x ↦ by
      constructor
      · intro h
        exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h⟩
      · rintro ⟨w, _, h⟩
        have hw : w = Fin.elim0 := funext fun i ↦ i.elim0
        simpa [hw] using h)
  | succ r ih =>
    have hex := hP.bounded_ex (hb.reindex (Fin.castAdd r))
    have h := ih hex
    refine h.congr fun x ↦ ?_
    have hx (w : Fin r → M) : Fin.append x w ∘ Fin.castAdd r = x := by
      funext i
      simp
    constructor
    · rintro ⟨w, hw, y, hy, hP⟩
      rw [hx] at hy
      refine ⟨Fin.snoc w y, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hy
        · exact hw _
      · simpa only [Fin.append_snoc] using hP
    · rintro ⟨w, hw, hP⟩
      refine ⟨Fin.init w, fun i ↦ hw i.castSucc, w (Fin.last r), ?_, ?_⟩
      · rw [hx]
        exact hw _
      · simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hP

theorem comp {n q q' : ℕ} {P : (Fin q → M) → Prop} (hP : SigmaDefinable n P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    SigmaDefinable n (fun x ↦ P (fun i ↦ f i x)) := by
  classical
  choose b hb hfb using fun i ↦ (hf i).2
  let B : (Fin q' → M) → M := fun x ↦ ∑ i, b i x
  have hB : TermDefinable B := TermDefinable.fin_sum hb
  have hbound (i : Fin q) (x : Fin q' → M) : f i x < B x :=
    lt_of_lt_of_le (hfb i x)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ b j x)) (Finset.mem_univ i))
  have hgraphs (i : Fin q) : Delta0Definable (fun x : Fin (q' + q) → M ↦
      f i (fun j ↦ x (Fin.castAdd q j)) = x (Fin.natAdd q' i)) := by
    exact ((hf i).1.reindex
      (Fin.snoc (fun j : Fin q' ↦ Fin.castAdd q j) (Fin.natAdd q' i))).congr (fun x ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last])
  have h := ((hP.reindex (Fin.natAdd q')).and_delta0
    (Delta0Definable.fin_all hgraphs)).bounded_exs hB
  refine h.congr fun x ↦ ?_
  simp only [Fin.append_left, Fin.append_right]
  have henv (w : Fin q → M) : Fin.append x w ∘ Fin.natAdd q' = w := by
    funext i
    simp
  constructor
  · rintro ⟨w, _, hw, heq⟩
    have heq' : (fun i ↦ f i x) = w := funext heq
    simpa only [henv, heq'] using hw
  · intro hx
    exact ⟨fun i ↦ f i x, fun i ↦ hbound i x, by simpa only [henv] using hx, fun _ ↦ rfl⟩

end SigmaDefinable

namespace PiDefinable

theorem bounded_alls {n q r : ℕ} {P : (Fin (q + r) → M) → Prop}
    {b : (Fin q → M) → M} (hP : PiDefinable n P) (hb : TermDefinable b) :
    PiDefinable n (fun x : Fin q → M ↦
      ∀ w : Fin r → M, (∀ i, w i < b x) → P (Fin.append x w)) :=
  (hP.not.bounded_exs hb).not.congr (fun _ ↦ by simp)

theorem comp {n q q' : ℕ} {P : (Fin q → M) → Prop} (hP : PiDefinable n P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    PiDefinable n (fun x ↦ P (fun i ↦ f i x)) :=
  (hP.not.comp f hf).not.congr (fun _ ↦ by simp)

end PiDefinable

namespace ArithDefinable

theorem comp {polarity : Bool} {n q q' : ℕ} {P : (Fin q → M) → Prop}
    (hP : ArithDefinable polarity n P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    ArithDefinable polarity n (fun x ↦ P (fun i ↦ f i x)) := by
  cases polarity with
  | true => exact SigmaDefinable.comp hP f hf
  | false => exact PiDefinable.comp hP f hf

theorem exists_seq_code {polarity : Bool} {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : ArithDefinable polarity n R) (hI : ModelsFirstOrderISigma n M) (K a : M)
    (htotal : ∀ x < a, ∃ y < exp2 K, R ![x, y]) :
    ∃ c < exp2 (K * a), ∀ x < a, R ![x, seqAt K c x] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let W : M := a + K + 1
  have hKa : K ≤ W := le_trans le_add_self (ExpArith.lt_add_one (a + K)).le
  have haW : a ≤ W := le_trans le_self_add (ExpArith.lt_add_one (a + K)).le
  have hdecode : ArithDefinable polarity n (fun w : Fin 1 → M ↦
      R (tupleDecode W (w 0))) :=
    hR.comp (fun i : Fin 2 ↦ fun w : Fin 1 → M ↦ tupleDecode W (w 0) i)
      (fun i ↦ Delta0Function.tupleDecode hI0 (.const W) (.var 0) i)
  obtain ⟨A, _, hA⟩ := hdecode.exists_bitmask hI (exp2 (W * (2 : M)))
  have hbits (x : M) (hx : x < a) (y : M) (hy : y < exp2 K) :
      bitM A (tupleCode W ![x, y]) = 1 ↔ R ![x, y] := by
    have hv : ∀ i : Fin 2, ![x, y] i < exp2 W := by
      intro i
      fin_cases i
      · exact lt_trans (lt_of_lt_of_le hx haW) (lt_exp2 W)
      · exact lt_of_lt_of_le hy (exp2_mono hKa)
    have hcode := hA (tupleCode W ![x, y]) (tupleCode_lt hI0 W ![x, y] hv)
    simpa only [Matrix.cons_val_zero, tupleDecode_tupleCode hI0 W ![x, y] hv] using hcode
  have hD : Delta0Definable (fun w : Fin 2 → M ↦ bitM A (tupleCode W w) = 1) :=
    (Delta0Function.bit hI0 (.const A)
      (termDefinable_tupleCode W 2).delta0Function).eq (.const 1)
  obtain ⟨c, hc, htable⟩ := hD.exists_seq_code hI0 K a (fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := htotal x hx
    exact ⟨y, hy, (hbits x hx y hy).mpr hxy⟩)
  exact ⟨c, hc, fun x hx ↦
    (hbits x hx (seqAt K c x) (seqAt_lt hI0 K c x)).mp (htable x hx)⟩

end ArithDefinable

namespace PiDefinable

theorem exists_seq_code {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : PiDefinable n R) (hI : ModelsFirstOrderISigma n M) (K a : M)
    (htotal : ∀ x < a, ∃ y < exp2 K, R ![x, y]) :
    ∃ c < exp2 (K * a), ∀ x < a, R ![x, seqAt K c x] :=
  ArithDefinable.exists_seq_code hR hI K a htotal

end PiDefinable

namespace SigmaDefinable

theorem exists_seq_code {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : SigmaDefinable n R) (hI : ModelsFirstOrderISigma n M) (K a : M)
    (htotal : ∀ x < a, ∃ y < exp2 K, R ![x, y]) :
    ∃ c < exp2 (K * a), ∀ x < a, R ![x, seqAt K c x] :=
  ArithDefinable.exists_seq_code hR hI K a htotal

end SigmaDefinable

end Pigeonhole_Principle
