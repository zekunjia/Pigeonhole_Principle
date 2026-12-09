module

public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.FunctionTabulation
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Pigeonhole_Principle

theorem ArithDefinable.exists_nat_formula {b : Bool} {n q : ℕ}
    {P : (Fin q → ℕ) → Prop} (hP : ArithDefinable b n P) :
    ∃ φ : FOFormula q, L2Formula.IsHier b n φ ∧
      ∀ v : Fin q → ℕ, FOHolds φ v ↔ P v := by
  obtain ⟨p, a, φ, hφ, hiff⟩ := hP
  let σ : Fin (p + q) → L2Term q :=
    Fin.addCases (fun i ↦ L2Term.natLit (a i)) L2Term.var
  refine ⟨φ.substVars σ, hφ.substVars σ, fun v ↦ ?_⟩
  change (φ.substVars σ).Holds v (emptySetAssignment ℕ) ↔ _
  rw [L2Formula.holds_substVars]
  have hv : (fun i ↦ (σ i).eval v) = Fin.append a v := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [σ]
  rw [hv]
  exact hiff v

namespace Delta0Function

theorem natPair {q : ℕ} {f g : (Fin q → ℕ) → ℕ}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ Nat.pair (f v) (g v)) := by
  exact (ite (hf.lt hg) ((hg.mul hg).add hf)
    (((hf.mul hf).add hf).add hg)).congr (fun _ ↦ rfl)

theorem natUnpair1 : Delta0Function (fun v : Fin 1 → ℕ ↦ (v 0).unpair.1) := by
  have hg : Delta0Definable (fun v : Fin 3 → ℕ ↦ Nat.pair (v 1) (v 2) = v 0) :=
    (natPair (var 1) (var 2)).eq (var 0)
  refine ⟨(hg.bounded_ex ((TermDefinable.var 0).add (.const 1))).congr ?_,
    (fun v ↦ v 0 + 1), (TermDefinable.var 0).add (.const 1),
    fun v ↦ Nat.lt_succ_of_le (Nat.unpair_left_le _)⟩
  intro v
  change (∃ z < v 0 + 1, Nat.pair (v 1) z = v 0) ↔ (v 0).unpair.1 = v 1
  constructor
  · rintro ⟨z, _, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro h
    exact ⟨(v 0).unpair.2, Nat.lt_succ_of_le (Nat.unpair_right_le _),
      h ▸ Nat.pair_unpair (v 0)⟩

theorem natUnpair2 : Delta0Function (fun v : Fin 1 → ℕ ↦ (v 0).unpair.2) := by
  have hg : Delta0Definable (fun v : Fin 3 → ℕ ↦ Nat.pair (v 2) (v 1) = v 0) :=
    (natPair (var 2) (var 1)).eq (var 0)
  refine ⟨(hg.bounded_ex ((TermDefinable.var 0).add (.const 1))).congr ?_,
    (fun v ↦ v 0 + 1), (TermDefinable.var 0).add (.const 1),
    fun v ↦ Nat.lt_succ_of_le (Nat.unpair_right_le _)⟩
  intro v
  change (∃ z < v 0 + 1, Nat.pair z (v 1) = v 0) ↔ (v 0).unpair.2 = v 1
  constructor
  · rintro ⟨z, _, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro h
    exact ⟨(v 0).unpair.1, Nat.lt_succ_of_le (Nat.unpair_left_le _),
      h ▸ Nat.pair_unpair (v 0)⟩

theorem natUnpairLeft {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : Delta0Function f) : Delta0Function (fun v ↦ (f v).unpair.1) :=
  (natUnpair1.comp ![f] (by intro i; fin_cases i; exact hf)).congr (fun _ ↦ rfl)

theorem natUnpairRight {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : Delta0Function f) : Delta0Function (fun v ↦ (f v).unpair.2) :=
  (natUnpair2.comp ![f] (by intro i; fin_cases i; exact hf)).congr (fun _ ↦ rfl)

end Delta0Function

end Pigeonhole_Principle
