module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ArithmeticalComprehension.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: recursion and minimization trace proofs use `Nat.Partrec.Code`
in place of oracle codes; the coded trace uses `ExpArith.seqAt`.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.NaturalFormulaDefinability
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Pigeonhole_Principle.RecursiveEvaluation

open ExpArith Nat.Partrec

private theorem exists_nat_sequence_code_bound (K : ℕ) (f : ℕ → ℕ) :
    ∀ n, (∀ i < n, f i < exp2 K) →
      ∃ t < exp2 (K * n), ∀ i < n, seqAt K t i = f i := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨0, by rw [mul_zero, exp2_zero]; exact Nat.zero_lt_one,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro hf
    obtain ⟨t, ht, hti⟩ := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    obtain ⟨hb, hn, hp⟩ := seqAt_append (modelsISigma_nat 0 ∅) ht
      (hf n (Nat.lt_succ_self n))
    refine ⟨_, hb, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hp i hi, hti i hi]
    · exact hn

theorem exists_nat_sequence_code (n : ℕ) (f : ℕ → ℕ) :
    ∃ K t : ℕ, ∀ i < n, seqAt K t i = f i := by
  let K := (∑ i ∈ Finset.range n, f i) + 1
  have hb (i : ℕ) (hi : i < n) : f i < exp2 K := by
    have hle : f i ≤ ∑ j ∈ Finset.range n, f j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j)) (Finset.mem_range.mpr hi)
    exact lt_trans (Nat.lt_succ_of_le hle) (lt_exp2 K)
  obtain ⟨t, _, ht⟩ := exists_nat_sequence_code_bound K f n hb
  exact ⟨K, t, ht⟩

private theorem mem_prec_list (c₁ c₂ : Code) (a n y : ℕ) :
    y ∈ (Code.prec c₁ c₂).eval (Nat.pair a n) ↔
      ∃ σ : List ℕ, σ.length = n + 1 ∧
        σ.getD 0 0 ∈ c₁.eval a ∧
        (∀ k < n, σ.getD (k + 1) 0 ∈
          c₂.eval (Nat.pair a (Nat.pair k (σ.getD k 0)))) ∧
        σ.getD n 0 = y := by
  constructor
  · induction n generalizing y with
    | zero =>
      intro hy
      rw [Code.eval_prec_zero] at hy
      exact ⟨[y], rfl, by simpa using hy,
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, rfl⟩
    | succ n ih =>
      intro hy
      rw [Code.eval_prec_succ] at hy
      obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.1 hy
      obtain ⟨σ, hlen, h0, hstep, hn⟩ := ih z hz
      refine ⟨σ ++ [y], by simp [hlen], ?_, ?_, by simp [← hlen]⟩
      · rw [List.getD_append σ [y] 0 0 (by omega)]
        exact h0
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
        · rw [List.getD_append σ [y] 0 (k + 1) (by omega),
            List.getD_append σ [y] 0 k (by omega)]
          exact hstep k hlt
        · subst hkeq
          rw [List.getD_append σ [y] 0 k (by omega), hn, ← hlen]
          simpa using hy
  · rintro ⟨σ, _, h0, hstep, rfl⟩
    suffices ∀ j ≤ n, σ.getD j 0 ∈ (Code.prec c₁ c₂).eval (Nat.pair a j) from
      this n le_rfl
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hlt : j < n := Nat.lt_of_succ_le hj
      rw [Code.eval_prec_succ]
      exact Part.mem_bind_iff.2 ⟨σ.getD j 0, ih (Nat.le_of_lt hlt), hstep j hlt⟩

theorem mem_prec_iff_coded_trace (c₁ c₂ : Code) (a n y : ℕ) :
    y ∈ (Code.prec c₁ c₂).eval (Nat.pair a n) ↔
      ∃ K t : ℕ, seqAt K t 0 ∈ c₁.eval a ∧
        (∀ k < n, seqAt K t (k + 1) ∈
          c₂.eval (Nat.pair a (Nat.pair k (seqAt K t k)))) ∧
        seqAt K t n = y := by
  constructor
  · intro hy
    obtain ⟨σ, _, h0, hstep, hn⟩ := (mem_prec_list c₁ c₂ a n y).mp hy
    obtain ⟨K, t, ht⟩ := exists_nat_sequence_code (n + 1) (fun i ↦ σ.getD i 0)
    refine ⟨K, t, ?_, ?_, ?_⟩
    · rwa [ht 0 (Nat.zero_lt_succ n)]
    · intro k hk
      rw [ht (k + 1) (by omega), ht k (by omega)]
      exact hstep k hk
    · rwa [ht n (Nat.lt_succ_self n)]
  · rintro ⟨K, t, h0, hstep, rfl⟩
    suffices ∀ j ≤ n, seqAt K t j ∈ (Code.prec c₁ c₂).eval (Nat.pair a j) from
      this n le_rfl
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hlt : j < n := Nat.lt_of_succ_le hj
      rw [Code.eval_prec_succ]
      exact Part.mem_bind_iff.2 ⟨seqAt K t j, ih (Nat.le_of_lt hlt), hstep j hlt⟩

theorem mem_rfind_iff (c : Code) (a m y : ℕ) :
    y ∈ (Code.rfind' c).eval (Nat.pair a m) ↔
      ∃ d : ℕ, d + m = y ∧ 0 ∈ c.eval (Nat.pair a (d + m)) ∧
        ∀ i < d, ∃ w : ℕ, w ≠ 0 ∧ w ∈ c.eval (Nat.pair a (i + m)) := by
  rw [Code.eval, Nat.unpaired, Nat.unpair_pair]
  change y ∈ (Nat.rfind (fun n ↦ (fun v ↦ v = 0) <$>
    c.eval (Nat.pair a (n + m)))).map (· + m) ↔ _
  rw [Part.mem_map_iff]
  refine exists_congr fun d ↦ ?_
  rw [and_comm]
  refine and_congr_right fun _ ↦ Nat.mem_rfind.trans (and_congr ?_
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_))
  · exact (Part.mem_map_iff _).trans
      ⟨fun ⟨w, hw, h0⟩ ↦ of_decide_eq_true h0 ▸ hw, fun h0 ↦ ⟨0, h0, rfl⟩⟩
  · exact (Part.mem_map_iff _).trans
      ⟨fun ⟨w, hw, h0⟩ ↦ ⟨w, of_decide_eq_false h0, hw⟩,
        fun ⟨w, hne, hw⟩ ↦ ⟨w, hw, decide_eq_false hne⟩⟩

end Pigeonhole_Principle.RecursiveEvaluation
