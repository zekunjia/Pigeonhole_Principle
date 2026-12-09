module

public import Pigeonhole_Principle.OracleHigherClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

namespace OracleSigmaDefinable

theorem exists_pi_matrix {n q : ℕ} {P : (Fin q → M) → Prop}
    (hP : OracleSigmaDefinable (n + 1) Z P) (hI0 : ModelsISigma 0 M ∅) :
    ∃ R : (Fin (q + 1) → M) → Prop, OraclePiDefinable n Z R ∧
      ∀ x : Fin q → M, P x ↔ ∃ y : M, R (Fin.snoc x y) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_sigma_succ hI0 hφ
  let R : (Fin (q + 1) → M) → Prop := fun x ↦
    OracleHolds θ (Fin.append (m := p) (n := q + 1) v x) Z
  refine ⟨R, OracleArithDefinable.of_formula_params (q := q + 1) θ hθ v, fun x ↦ ?_⟩
  rw [← heq x]
  change φ.Holds _ _ ↔ _
  rw [hθiff]
  refine exists_congr fun y ↦ ?_
  simp only [R, OracleHolds, Fin.append_snoc]

end OracleSigmaDefinable

namespace OraclePiDefinable

theorem exists_coded_witnesses {n q : ℕ} {R : (Fin (q + 2) → M) → Prop}
    (hR : OraclePiDefinable n Z R) (hI : ModelsOracleISigma (n + 1) M Z)
    (x : Fin q → M) (a : M)
    (htotal : ∀ t < a, ∃ y : M, R (Fin.snoc (Fin.snoc x t) y)) :
    ∃ K c : M, ∀ t < a,
      R (Fin.snoc (Fin.snoc x t) (seqAt K c t)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hR
  have hev (t y : M) :
      φ.Holds (Fin.snoc (Fin.snoc (Fin.append v x) t) y) ![Z] ↔
        R (Fin.snoc (Fin.snoc x t) y) := by
    simpa only [OracleHolds, Fin.append_snoc] using heq (Fin.snoc (Fin.snoc x t) y)
  have hIS : ModelsISigma (n + 1) M {Z} := hI
  obtain ⟨K, c, A, _, hbit, hsat⟩ := exists_bitmask_and_witnesses_of_pi
    hIS φ hφ (Fin.append v x) ![Z] (by intro j; fin_cases j; simp) a
  refine ⟨K, c, fun t ht ↦ (hev t _).mp (hsat t ht ?_)⟩
  obtain ⟨y, hy⟩ := htotal t ht
  exact (hbit t ht).mpr ⟨y, (hev t y).mpr hy⟩

end OraclePiDefinable

namespace OracleSigmaDefinable

theorem bounded_all {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OracleSigmaDefinable n Z P)
    (hI : ModelsOracleISigma n M Z) (hb : TermDefinable b) :
    OracleSigmaDefinable n Z (fun x ↦ ∀ t < b x, P (Fin.snoc x t)) := by
  cases n with
  | zero =>
    have hD : OracleDelta0Definable Z P := by
      obtain ⟨p, v, φ, hφ, heq⟩ := hP
      exact ⟨p, v, φ, hφ, heq⟩
    exact hD.bounded_all hb
  | succ n =>
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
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

end OracleSigmaDefinable

namespace OraclePiDefinable

theorem bounded_ex {n q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : OraclePiDefinable n Z P)
    (hI : ModelsOracleISigma n M Z) (hb : TermDefinable b) :
    OraclePiDefinable n Z (fun x ↦ ∃ t < b x, P (Fin.snoc x t)) :=
  (OracleSigmaDefinable.bounded_all hP.not hI hb).not.congr (fun _ ↦ by simp)

end OraclePiDefinable

end Pigeonhole_Principle
