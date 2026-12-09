module

public import Pigeonhole_Principle.ArithDefinability
public import Pigeonhole_Principle.PrenexClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace ArithDefinable

theorem and {polarity : Bool} {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : ArithDefinable polarity n P) (hQ : ArithDefinable polarity n Q) :
    ArithDefinable polarity n (fun x ↦ P x ∧ Q x) := by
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
  have hψM := hψiff M (Fin.append (Fin.append v₁ v₂) x) (emptySetAssignment M)
  change ψ.Holds _ _ ↔ _
  rw [hψM]
  change (φ₁.renameVars ρ₁).Holds _ _ ∧ (φ₂.renameVars ρ₂).Holds _ _ ↔ _
  rw [L2Formula.holds_renameVars, L2Formula.holds_renameVars, hx₁, hx₂]
  exact and_congr (heq₁ x) (heq₂ x)

theorem or {polarity : Bool} {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : ArithDefinable polarity n P) (hQ : ArithDefinable polarity n Q) :
    ArithDefinable polarity n (fun x ↦ P x ∨ Q x) := by
  have h := (hP.not.and hQ.not).not.congr (fun _ ↦ not_and_or)
  simpa only [Bool.not_not, not_not] using h

end ArithDefinable

namespace SigmaDefinable

theorem and {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : SigmaDefinable n P) (hQ : SigmaDefinable n Q) :
    SigmaDefinable n (fun x ↦ P x ∧ Q x) := ArithDefinable.and hP hQ

theorem or {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : SigmaDefinable n P) (hQ : SigmaDefinable n Q) :
    SigmaDefinable n (fun x ↦ P x ∨ Q x) := ArithDefinable.or hP hQ

theorem exists_pi_matrix {n q : ℕ} {P : (Fin q → M) → Prop}
    (hP : SigmaDefinable (n + 1) P) (hI0 : ModelsISigma 0 M ∅) :
    ∃ R : (Fin (q + 1) → M) → Prop, PiDefinable n R ∧
      ∀ x : Fin q → M, P x ↔ ∃ y : M, R (Fin.snoc x y) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_sigma_succ hI0 hφ
  let R : (Fin (q + 1) → M) → Prop := fun x ↦
    FOHolds θ (Fin.append (m := p) (n := q + 1) v x)
  refine ⟨R, PiDefinable.of_formula_params (q := q + 1) θ hθ v, fun x ↦ ?_⟩
  rw [← heq x]
  change φ.Holds _ _ ↔ _
  rw [hθiff]
  refine exists_congr fun y ↦ ?_
  simp only [R, FOHolds, Fin.append_snoc]

end SigmaDefinable

namespace PiDefinable

theorem and {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : PiDefinable n P) (hQ : PiDefinable n Q) :
    PiDefinable n (fun x ↦ P x ∧ Q x) := ArithDefinable.and hP hQ

theorem or {n q : ℕ} {P Q : (Fin q → M) → Prop}
    (hP : PiDefinable n P) (hQ : PiDefinable n Q) :
    PiDefinable n (fun x ↦ P x ∨ Q x) := ArithDefinable.or hP hQ

theorem exists_coded_witnesses {n q : ℕ} {R : (Fin (q + 2) → M) → Prop}
    (hR : PiDefinable n R) (hI : ModelsFirstOrderISigma (n + 1) M)
    (x : Fin q → M) (a : M)
    (htotal : ∀ t < a, ∃ y : M, R (Fin.snoc (Fin.snoc x t) y)) :
    ∃ K c : M, ∀ t < a,
      R (Fin.snoc (Fin.snoc x t) (seqAt K c t)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hR
  have hev (t y : M) :
      φ.Holds (Fin.snoc (Fin.snoc (Fin.append v x) t) y) (emptySetAssignment M) ↔
        R (Fin.snoc (Fin.snoc x t) y) := by
    simpa only [FOHolds, Fin.append_snoc] using heq (Fin.snoc (Fin.snoc x t) y)
  have hIS : ModelsISigma (n + 1) M ∅ := (modelsFirstOrderISigma_iff _ M).mp hI
  obtain ⟨K, c, A, _, hbit, hsat⟩ := exists_bitmask_and_witnesses_of_pi
    hIS φ hφ (Fin.append v x) (emptySetAssignment M) (fun j ↦ j.elim0) a
  refine ⟨K, c, fun t ht ↦ (hev t _).mp (hsat t ht ?_)⟩
  obtain ⟨y, hy⟩ := htotal t ht
  exact (hbit t ht).mpr ⟨y, (hev t y).mpr hy⟩

end PiDefinable

namespace SigmaDefinable

theorem bounded_all {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : SigmaDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (hb : TermDefinable b) :
    SigmaDefinable n (fun x ↦ ∀ t < b x, P (Fin.snoc x t)) := by
  cases n with
  | zero =>
    have hD : Delta0Definable P := by
      obtain ⟨p, v, φ, hφ, heq⟩ := hP
      exact ⟨p, v, φ, hφ, heq⟩
    exact (hD.bounded_all hb).sigma 0
  | succ n =>
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    obtain ⟨R, hR, hRiff⟩ := hP.exists_pi_matrix hI0
    let fs : Fin (q + 2) → (Fin (q + 3) → M) → M :=
      Fin.snoc (Fin.snoc (fun j : Fin q ↦ fun w ↦ w j.castSucc.castSucc.castSucc)
        (fun w ↦ w (Fin.last (q + 2))))
        (fun w ↦ seqAt (w (Fin.last q).castSucc.castSucc)
          (w (Fin.last (q + 1)).castSucc) (w (Fin.last (q + 2))))
    have hfs : ∀ j, Delta0Function (fs j) := by
      intro j
      cases j using Fin.lastCases with
      | last =>
        simpa only [fs, Fin.snoc_last] using Delta0Function.seqEntry hI0
          (.var (Fin.last q).castSucc.castSucc) (.var (Fin.last (q + 1)).castSucc)
          (.var (Fin.last (q + 2)))
      | cast j =>
        cases j using Fin.lastCases with
        | last => simpa only [fs, Fin.snoc_castSucc, Fin.snoc_last] using
            (Delta0Function.var (M := M) (Fin.last (q + 2)))
        | cast j => simpa only [fs, Fin.snoc_castSucc] using
            (Delta0Function.var (M := M) j.castSucc.castSucc.castSucc)
    have hbody := (hR.comp fs hfs).bounded_all (hb.reindex (Fin.castAdd 2))
    have hdef := hbody.sigma_succ.ex.ex
    refine hdef.congr fun x ↦ ?_
    have henv (K c : M) :
        Fin.snoc (Fin.snoc x K) c ∘ Fin.castAdd 2 = x := by
      funext j
      change (Fin.snoc (Fin.snoc x K) c : Fin (q + 2) → M) j.castSucc.castSucc = x j
      simp only [Fin.snoc_castSucc]
    have hfsenv (K c t : M) :
        (fun j ↦ fs j (Fin.snoc (Fin.snoc (Fin.snoc x K) c) t)) =
          Fin.snoc (Fin.snoc x t) (seqAt K c t) := by
      ext j
      cases j using Fin.lastCases with
      | last => simp only [fs, Fin.snoc_last, Fin.snoc_castSucc]
      | cast j => cases j using Fin.lastCases <;>
          simp only [fs, Fin.snoc_last, Fin.snoc_castSucc]
    change (∃ K c : M, ∀ t < b (Fin.snoc (Fin.snoc x K) c ∘ Fin.castAdd 2),
      R (fun j ↦ fs j (Fin.snoc (Fin.snoc (Fin.snoc x K) c) t))) ↔ _
    simp only [henv, hfsenv]
    constructor
    · rintro ⟨K, c, hc⟩ t ht
      exact (hRiff (Fin.snoc x t)).mpr ⟨seqAt K c t, hc t ht⟩
    · intro h
      exact hR.exists_coded_witnesses hI x (b x)
        (fun t ht ↦ (hRiff (Fin.snoc x t)).mp (h t ht))

end SigmaDefinable

namespace PiDefinable

theorem bounded_ex {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : PiDefinable n P)
    (hI : ModelsFirstOrderISigma n M) (hb : TermDefinable b) :
    PiDefinable n (fun x ↦ ∃ t < b x, P (Fin.snoc x t)) :=
  (hP.not.bounded_all hI hb).not.congr (fun _ ↦ by simp)

end PiDefinable

end Pigeonhole_Principle
