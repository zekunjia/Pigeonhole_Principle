module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Pigeonhole_Principle.PrenexClosure
public import Pigeonhole_Principle.DefinablePairColoring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

def PairWitnessRelation {M : Type u} [ExpArith M] {p : ℕ}
    (ρ : FOFormula (p + 4)) (v : Fin p → M) (x y i : M) : Prop :=
  ∃ z : M, FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) z)

theorem exists_conflictingPairFormula {n p : ℕ}
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi (n + 1)) :
    ∃ ψ : FOFormula (p + 2), ψ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (B A : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v B) A) ↔
          ∃ x < B, ∃ y < B, x < y ∧ bitM A x = 1 ∧ bitM A y = 1 ∧
            PairWitnessRelation ρ v x y 0 ∧ PairWitnessRelation ρ v x y 1 := by
  let tx : L2Term (p + 6) := .var (Fin.last (p + 2)).castSucc.castSucc.castSucc
  let ty : L2Term (p + 6) := .var (Fin.last (p + 3)).castSucc.castSucc
  let tz : L2Term (p + 6) := .var (Fin.last (p + 4)).castSucc
  let tw : L2Term (p + 6) := .var (Fin.last (p + 5))
  let tB : L2Term (p + 6) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 6) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc
  let σ (ti tr : L2Term (p + 6)) : Fin (p + 4) → L2Term (p + 6) :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (fun j ↦ .var j.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) tx) ty) ti) tr
  let guard : FOFormula (p + 6) :=
    .and (.lt tx tB) (.and (.lt ty tB) (.and (.lt tx ty)
      (.and (bitMEqFormula tA tx .one) (bitMEqFormula tA ty .one))))
  have hg : guard.IsSigma0 := .and (.lt _ _) (.and (.lt _ _) (.and (.lt _ _)
    (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_bitMEqFormula _ _ _))))
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and.{u}
    (hρ.substVars (σ .zero tz)) (hρ.substVars (σ .one tw))
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u} hχ guard hg
  refine ⟨η.ex.ex.ex.ex, (L2Formula.IsSigma.of_isPi hη).ex.ex.ex.ex, ?_⟩
  intro M _ hI0 v B A
  have hvec (x y z w : M) (ti tr : L2Term (p + 6)) :
      (fun j ↦ (σ ti tr j).eval
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) x) y) z) w)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y)
        (ti.eval (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) x) y) z) w)))
        (tr.eval (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) x) y) z) w)) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases with
      | last => simp [σ]
      | cast j => cases j using Fin.lastCases with
        | last => simp [σ, ty]
        | cast j => cases j using Fin.lastCases <;> simp [σ, tx]
  change η.ex.ex.ex.ex.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex]
  simp_rw [hηiff M, hχiff M]
  simp only [L2Formula.holds_substVars, hvec, guard, tx, ty, tz, tw, tB, tA,
    L2Formula.holds_and, L2Formula.holds_lt, holds_bitMEqFormula_iff hI0,
    L2Term.eval_var, L2Term.eval_zero, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ x y z w : M,
    (FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) 0) z) ∧
      FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) 1) w)) ∧
      x < B ∧ y < B ∧ x < y ∧ bitM A x = 1 ∧ bitM A y = 1) ↔ _
  constructor
  · rintro ⟨x, y, z, w, ⟨hz, hw⟩, hx, hy, hxy, hAx, hAy⟩
    exact ⟨x, hx, y, hy, hxy, hAx, hAy, ⟨z, hz⟩, ⟨w, hw⟩⟩
  · rintro ⟨x, hx, y, hy, hxy, hAx, hAy, ⟨z, hz⟩, ⟨w, hw⟩⟩
    exact ⟨x, y, z, w, ⟨hz, hw⟩, hx, hy, hxy, hAx, hAy⟩

theorem pairWitness_no_conflict_map {n p : ℕ} {M N : Type u}
    [ExpArith M] [ExpArith N] {e : M → N}
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (he : IsSigmaElementary (n + 2) e)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi (n + 1))
    (v : Fin p → M) (B A : M)
    (hno : ∀ x < B, ∀ y < B, x < y → bitM A x = 1 → bitM A y = 1 →
      ¬ (PairWitnessRelation ρ v x y 0 ∧ PairWitnessRelation ρ v x y 1)) :
    ∀ x < e B, ∀ y < e B, x < y → bitM (e A) x = 1 → bitM (e A) y = 1 →
      ¬ (PairWitnessRelation ρ (e ∘ v) x y 0 ∧
        PairWitnessRelation ρ (e ∘ v) x y 1) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_conflictingPairFormula.{u} ρ hρ
  have hs : ¬ FOHolds ψ (Fin.snoc (Fin.snoc v B) A) := by
    intro h
    obtain ⟨x, hx, y, hy, hxy, hAx, hAy, h0, h1⟩ := (hψiff M hM0 v B A).mp h
    exact hno x hx y hy hxy hAx hAy ⟨h0, h1⟩
  intro x hx y hy hxy hAx hAy hboth
  apply hs
  apply (he.sigma hψ (Fin.snoc (Fin.snoc v B) A)).mpr
  rw [Fin.comp_snoc, Fin.comp_snoc]
  exact (hψiff N hN0 (e ∘ v) (e B) (e A)).mpr
    ⟨x, hx, y, hy, hxy, hAx, hAy, hboth⟩

theorem twoColor_unique_of_total_no_conflict {M : Type u} [ExpArith M]
    {P : M → Prop} (htotal : ∃ i < 2, P i) (hno : ¬ (P 0 ∧ P 1)) :
    ∃! i : M, i < 2 ∧ P i := by
  obtain ⟨i, hi, hPi⟩ := htotal
  refine ⟨i, ⟨hi, hPi⟩, ?_⟩
  intro j hj
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl <;>
    rcases eq_zero_or_one_of_lt_two hj.1 with rfl | rfl
  · rfl
  · exact (hno ⟨hPi, hj.2⟩).elim
  · exact (hno ⟨hj.2, hPi⟩).elim
  · rfl

end Pigeonhole_Principle
