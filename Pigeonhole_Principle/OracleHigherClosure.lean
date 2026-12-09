module

public import Pigeonhole_Principle.OracleHierarchy
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

variable {M : Type*} [ExpArith M] {Z : Set M}

namespace OracleArithDefinable

theorem and {polarity : Bool} {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : OracleArithDefinable polarity n Z P) (hQ : OracleArithDefinable polarity n Z Q) :
    OracleArithDefinable polarity n Z (fun x ↦ P x ∧ Q x) := by
  obtain ⟨p₁, v₁, φ₁, hφ₁, heq₁⟩ := hP
  obtain ⟨p₂, v₂, φ₂, hφ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (p₁ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.castAdd p₂ i)) (Fin.natAdd (p₁ + p₂))
  let ρ₂ : Fin (p₂ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.natAdd p₁ i)) (Fin.natAdd (p₁ + p₂))
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isHier_and
    (hφ₁.substVars (fun j ↦ .var (ρ₁ j))) (hφ₂.substVars (fun j ↦ .var (ρ₂ j)))
  refine ⟨p₁ + p₂, Fin.append v₁ v₂, ψ, hψ, fun x ↦ ?_⟩
  have hx₁ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₁ = Fin.append v₁ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hx₂ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₂ = Fin.append v₂ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  have hψM := hψiff M (Fin.append (Fin.append v₁ v₂) x) ![Z]
  change ψ.Holds _ _ ↔ _
  rw [hψM]
  change (φ₁.renameVars ρ₁).Holds _ _ ∧ (φ₂.renameVars ρ₂).Holds _ _ ↔ _
  rw [L2Formula.holds_renameVars, L2Formula.holds_renameVars, hx₁, hx₂]
  exact and_congr (heq₁ x) (heq₂ x)

theorem or {polarity : Bool} {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : OracleArithDefinable polarity n Z P) (hQ : OracleArithDefinable polarity n Z Q) :
    OracleArithDefinable polarity n Z (fun x ↦ P x ∨ Q x) := by
  have h := (hP.not.and hQ.not).not.congr (fun _ ↦ not_and_or)
  simpa only [Bool.not_not, not_not] using h

end OracleArithDefinable

namespace OraclePiDefinable

theorem bounded_all {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OraclePiDefinable n Z P) (hb : TermDefinable b) :
    OraclePiDefinable n Z (fun x ↦ ∀ y < b x, P (Fin.snoc x y)) := by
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

end OraclePiDefinable

namespace OracleSigmaDefinable

theorem bounded_ex {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OracleSigmaDefinable n Z P) (hb : TermDefinable b) :
    OracleSigmaDefinable n Z (fun x ↦ ∃ y < b x, P (Fin.snoc x y)) :=
  (OraclePiDefinable.bounded_all hP.not hb).not.congr (fun _ ↦ by simp)

theorem bounded_exs {n q r : ℕ} {P : (Fin (q + r) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OracleSigmaDefinable n Z P) (hb : TermDefinable b) :
    OracleSigmaDefinable n Z (fun x : Fin q → M ↦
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

theorem comp {n q q' : ℕ} {P : (Fin q → M) → Prop} (hP : OracleSigmaDefinable n Z P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    OracleSigmaDefinable n Z (fun x ↦ P (fun i ↦ f i x)) := by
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
  have h := OracleSigmaDefinable.bounded_exs ((hP.reindex (Fin.natAdd q')).and_delta0
    (OracleDelta0Definable.of_delta0 (Delta0Definable.fin_all hgraphs))) hB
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

end OracleSigmaDefinable

namespace OraclePiDefinable

theorem bounded_alls {n q r : ℕ} {P : (Fin (q + r) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OraclePiDefinable n Z P) (hb : TermDefinable b) :
    OraclePiDefinable n Z (fun x : Fin q → M ↦
      ∀ w : Fin r → M, (∀ i, w i < b x) → P (Fin.append x w)) :=
  (OracleSigmaDefinable.bounded_exs hP.not hb).not.congr (fun _ ↦ by simp)

theorem comp {n q q' : ℕ} {P : (Fin q → M) → Prop} (hP : OraclePiDefinable n Z P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ i, Delta0Function (f i)) :
    OraclePiDefinable n Z (fun x ↦ P (fun i ↦ f i x)) :=
  (OracleSigmaDefinable.comp hP.not f hf).not.congr (fun _ ↦ by simp)

end OraclePiDefinable

end Pigeonhole_Principle
