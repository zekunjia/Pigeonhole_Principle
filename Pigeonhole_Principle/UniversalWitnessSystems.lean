module

public import Pigeonhole_Principle.PreservationTheoremResults
public import Pigeonhole_Principle.BitmaskFunction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

def IsFullIntervalCode (b A : M) : Prop :=
  A < exp2 b ∧ ∀ x < b, bitM A x = 1

theorem exists_fullIntervalCode (hM0 : ModelsISigma 0 M ∅) (b : M) :
    ∃ A : M, IsFullIntervalCode b A := by
  obtain ⟨A, hA, _hcard, hfull⟩ := exists_full_mask hM0 b
  exact ⟨A, hA, hfull⟩

theorem IsFullIntervalCode.unique (hM0 : ModelsISigma 0 M ∅) {b A D : M}
    (hA : IsFullIntervalCode b A) (hD : IsFullIntervalCode b D) : A = D :=
  bitmask_ext hM0 hA.1 hD.1 (fun x hx ↦ (hA.2 x hx).trans (hD.2 x hx).symm)

def fullIntervalCodeFormula {m k : ℕ} (tb tA : L2Term m) : L2Formula m k :=
  .and (.lt tA (.exp2 tb))
    (.bdAllLt tb (bitMEqFormula tA.lift (.var (Fin.last m)) .one))

theorem isSigma0_fullIntervalCodeFormula {m k : ℕ} (tb tA : L2Term m) :
    (fullIntervalCodeFormula (k := k) tb tA).IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ (isSigma0_bitMEqFormula _ _ _))

theorem holds_fullIntervalCodeFormula_iff (hM0 : ModelsISigma 0 M ∅)
    {m k : ℕ} (v : Fin m → M) (S : Fin k → Set M) (tb tA : L2Term m) :
    (fullIntervalCodeFormula tb tA).Holds v S ↔ IsFullIntervalCode (tb.eval v) (tA.eval v) := by
  simp only [fullIntervalCodeFormula, IsFullIntervalCode, L2Formula.holds_and,
    L2Formula.holds_lt, L2Formula.holds_bdAllLt, holds_bitMEqFormula_iff hM0,
    L2Term.eval_exp2, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one, Fin.snoc_last]

theorem IsSigmaElementary.fullIntervalCode_iff {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (b A : M) : IsFullIntervalCode b A ↔ IsFullIntervalCode (e b) (e A) := by
  let φ : FOFormula 2 := fullIntervalCodeFormula (.var 0) (.var 1)
  have hm : FOHolds φ ![b, A] ↔ IsFullIntervalCode b A :=
    holds_fullIntervalCodeFormula_iff hM0 ![b, A] (emptySetAssignment M) _ _
  have hn : FOHolds φ (e ∘ ![b, A]) ↔ IsFullIntervalCode (e b) (e A) :=
    holds_fullIntervalCodeFormula_iff hN0 (e ∘ ![b, A]) (emptySetAssignment N) _ _
  exact hm.symm.trans ((he.delta0 (isSigma0_fullIntervalCodeFormula _ _) ![b, A]).trans hn)

variable {n p : ℕ}

def intervalSystem (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (v : Fin p → M) (b A : M) (hA : A < exp2 b) : WitnessSystem (n + 1) M :=
  ⟨p, ρ, hρ, v, b, A, hA⟩

theorem intervalSystem_mem_iff (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (v : Fin p → M) {b A : M} (hA : IsFullIntervalCode b A) (x : M) :
    (intervalSystem ρ hρ v b A hA.1).Mem x ↔ x < b :=
  ⟨And.left, fun hx ↦ ⟨hx, hA.2 x hx⟩⟩

theorem intervalSystem_map_mem_iff {e : M → N}
    (he : IsSigmaElementary (n + 2) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    {b A : M} (hA : IsFullIntervalCode b A) (x : N) :
    ((intervalSystem ρ hρ v b A hA.1).map he).Mem x ↔ x < e b := by
  have hAN := (he.fullIntervalCode_iff hM0 hN0 b A).mp hA
  exact ⟨And.left, fun hx ↦ ⟨hx, hAN.2 x hx⟩⟩

theorem intervalSystem_map_rel_iff {e : M → N}
    (he : IsSigmaElementary (n + 2) e)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    {b A : M} (hA : A < exp2 b) (x z : N) :
    ((intervalSystem ρ hρ v b A hA).map he).Rel x z ↔
      FOHolds ρ (Fin.snoc (Fin.snoc (e ∘ v) x) z) := Iff.rfl

def FormulaEveryInputHasWitness (ρ : FOFormula (p + 2)) (v : Fin p → M) : Prop :=
  ∀ x : M, ∃ z : M, FOHolds ρ (Fin.snoc (Fin.snoc v x) z)

def HalfConcentratedOnAllIntervals (ρ : FOFormula (p + 2))
    (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) : Prop :=
  ∀ b : M, 0 < b → ∀ A : M, ∀ hA : A < exp2 b,
    (∀ x < b, bitM A x = 1) → (intervalSystem ρ hρ v b A hA).HalfConcentrated

theorem halfConcentratedOnAllIntervals_iff_exists_codes
    (hM0 : ModelsISigma 0 M ∅) (ρ : FOFormula (p + 2))
    (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) :
    HalfConcentratedOnAllIntervals ρ hρ v ↔
      ∀ b : M, 0 < b → ∃ A : M, ∃ hA : IsFullIntervalCode b A,
        (intervalSystem ρ hρ v b A hA.1).HalfConcentrated := by
  constructor
  · intro h b hb
    obtain ⟨A, hA⟩ := exists_fullIntervalCode hM0 b
    exact ⟨A, hA, h b hb A hA.1 hA.2⟩
  · intro h b hb A hA hfull
    obtain ⟨D, hD, hhalf⟩ := h b hb
    have heq := IsFullIntervalCode.unique hM0 ⟨hA, hfull⟩ hD
    subst D
    exact hhalf

theorem HalfConcentratedOnAllIntervals.total
    (hM0 : ModelsISigma 0 M ∅) {ρ : FOFormula (p + 2)}
    {hρ : ρ.IsPi (n + 1)} {v : Fin p → M}
    (h : HalfConcentratedOnAllIntervals ρ hρ v) : FormulaEveryInputHasWitness ρ v := by
  intro x
  obtain ⟨A, hA⟩ := exists_fullIntervalCode hM0 (x + 1)
  have hp : 0 < x + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one x)
  have htotal := (h (x + 1) hp A hA.1 hA.2).total hM0
  exact htotal x ((intervalSystem_mem_iff ρ hρ v hA x).mpr (ExpArith.lt_add_one x))

end Pigeonhole_Principle
