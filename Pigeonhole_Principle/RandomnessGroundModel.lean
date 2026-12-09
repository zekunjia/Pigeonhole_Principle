module

public import Pigeonhole_Principle.GroundModelResults
public import Pigeonhole_Principle.RandomBlockPackages
public import Pigeonhole_Principle.RandomBlockSmallness

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_increasing_cofinal_sequence [Countable M] (b : M) :
    ∃ y : ℕ → M, StrictMono y ∧ (∀ j, b < y j) ∧
      ∀ x : M, ∃ j : ℕ, x < y j := by
  classical
  let : Encodable M := Encodable.ofCountable M
  let e : ℕ → M := fun n ↦ (Encodable.decode n).getD 0
  have he (x : M) : e (Encodable.encode x) = x := by
    simp [e, Encodable.encodek]
  let y : ℕ → M := Nat.rec (max b (e 0) + 1)
    (fun n a ↦ max a (e (n + 1)) + 1)
  have hy0 : y 0 = max b (e 0) + 1 := rfl
  have hys (n : ℕ) : y (n + 1) = max (y n) (e (n + 1)) + 1 := rfl
  have hs : StrictMono y := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hys]
    exact lt_of_le_of_lt (le_max_left _ _) (ExpArith.lt_add_one _)
  have hb (j : ℕ) : b < y j := by
    exact lt_of_lt_of_le
      (by rw [hy0]; exact lt_of_le_of_lt (le_max_left _ _) (ExpArith.lt_add_one _))
      (hs.monotone (Nat.zero_le j))
  have he' (j : ℕ) : e j < y j := by
    cases j with
    | zero =>
      rw [hy0]
      exact lt_of_le_of_lt (le_max_right _ _) (ExpArith.lt_add_one _)
    | succ j =>
      rw [hys]
      exact lt_of_le_of_lt (le_max_right _ _) (ExpArith.lt_add_one _)
  exact ⟨y, hs, hb, fun x ↦ ⟨Encodable.encode x, by simpa only [he] using he' (Encodable.encode x)⟩⟩

theorem exists_countable_universal_injection_ground :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma 1 M ∧
        ∃ p c : M, (∀ n : ℕ, (n : M) < c) ∧
          GroundInjection.IsInjectionInto
            (fun x a ↦ Randomness.UniversalGraph x a p) c := by
  obtain ⟨M, arith, hM⟩ := exists_countable_model_with_definable_bounded_injection 1 (by decide)
  let _ : ExpArith M := arith
  obtain ⟨hCount, hI, c, hc, γ, hγ, hG⟩ := hM
  have hγex : γ.ex.IsSigma 2 := (L2Formula.IsSigma.of_isPi hγ).ex
  obtain ⟨C, hC⟩ := Randomness.exists_universalGraph_compiler.{0} γ.ex hγex
  let p : M := C.eval ![c]
  have hgraph (x a : M) :
      GroundInjection.MatrixGraph γ c x a ↔ Randomness.UniversalGraph x a p := by
    have hv : Fin.snoc (Fin.snoc ![c] x) a = ![c, x, a] := by
      ext j
      fin_cases j <;> rfl
    have h := hC hI ![c] x a
    rw [hv, GroundInjection.holds_matrix_ex] at h
    exact h
  refine ⟨M, arith, hCount, hI, p, c, hc, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := hG.1 x
    exact ⟨a, (hgraph x a).mp ha⟩
  · intro x a ha
    exact hG.2.1 x a ((hgraph x a).mpr ha)
  · intro x a a' ha ha'
    exact hG.2.2.1 x a a' ((hgraph x a).mpr ha) ((hgraph x a').mpr ha')
  · intro x x' a ha ha'
    exact hG.2.2.2 x x' a ((hgraph x a).mpr ha) ((hgraph x' a).mpr ha')

theorem exists_randomness_ground_data :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma 1 M ∧
        ∃ p c : M, ∃ y L : ℕ → M,
          (∀ n : ℕ, (n : M) < c) ∧
          GroundInjection.IsInjectionInto
            (fun x a ↦ Randomness.UniversalGraph x a p) c ∧
          StrictMono y ∧ StrictMono L ∧
          (∀ j, c + 1 ≤ y j) ∧ (∀ j, 1 ≤ L j) ∧
          (∀ x : M, ∃ j : ℕ, x < y j) ∧
          (∀ x : M, ∃ j : ℕ, x < L j) ∧
          (∀ n : ℕ, (c + 1) ^ n < exp2 c) ∧
          (∀ r : M, ∃ a < c, ∃ w, GraphWitness p r a w) := by
  obtain ⟨M, arith, hM⟩ := exists_countable_universal_injection_ground
  let _ : ExpArith M := arith
  obtain ⟨hCount, hI, p, c, hc, hG⟩ := hM
  let : Countable M := hCount
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨y, hys, hyb, hyco⟩ := exists_increasing_cofinal_sequence (c + 1)
  refine ⟨M, arith, hCount, hI, p, c, y, y, hc, hG, hys, hys,
    (fun j ↦ (hyb j).le), (fun j ↦ le_trans le_add_self (hyb j).le),
    hyco, hyco, succ_pow_lt_exp2_of_nonstandard hI0 hc, ?_⟩
  intro r
  obtain ⟨a, ha⟩ := hG.1 r
  obtain ⟨w, hw⟩ := (exists_graphWitness_iff hI0 p r a).mpr ha
  exact ⟨a, hG.2.1 r a ha, w, hw⟩

end Pigeonhole_Principle.RandomBlock
