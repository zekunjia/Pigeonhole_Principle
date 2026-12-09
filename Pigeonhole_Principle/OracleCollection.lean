module

public import Pigeonhole_Principle.OracleHierarchy
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem OracleSigmaDefinable.uniformBound {P : (Fin 2 → M) → Prop}
    (hP : OracleSigmaDefinable 1 Z P) (hI : ModelsOracleISigma 1 M Z)
    (a : M) (h : ∀ x < a, ∃ y : M, P ![x, y]) :
    ∃ b : M, ∀ x < a, ∃ y < b, P ![x, y] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  have hev (x y : M) : OracleHolds φ (Fin.snoc (Fin.snoc v x) y) Z ↔ P ![x, y] := by
    simpa only [append_two] using heq ![x, y]
  obtain ⟨b, hb⟩ := ModelsOracleISigma.uniformBound hI φ hφ v a (by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact ⟨y, (hev x y).mpr hy⟩)
  exact ⟨b, fun x hx ↦ by
    obtain ⟨y, hy, hP⟩ := hb x hx
    exact ⟨y, hy, (hev x y).mp hP⟩⟩

theorem OracleDelta0Definable.exists_seq_code {P : (Fin 2 → M) → Prop}
    (hP : OracleDelta0Definable Z P) (hI : ModelsOracleISigma 0 M Z)
    (K a : M) (h : ∀ x < a, ∃ y < exp2 K, P ![x, y]) :
    ∃ c < exp2 (K * a), ∀ x < a, P ![x, seqAt K c x] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  have hev (x y : M) : OracleHolds φ (Fin.snoc (Fin.snoc v x) y) Z ↔ P ![x, y] := by
    simpa only [append_two] using heq ![x, y]
  obtain ⟨c, hc, hs⟩ := exists_seq_code_of_isigma0 hI φ hφ v ![Z]
    (by intro j; fin_cases j; simp) K a (by
      intro x hx
      obtain ⟨y, hy, hP⟩ := h x hx
      exact ⟨y, hy, (hev x y).mpr hP⟩)
  exact ⟨c, hc, fun x hx ↦ (hev x _).mp (hs x hx)⟩

end Pigeonhole_Principle
