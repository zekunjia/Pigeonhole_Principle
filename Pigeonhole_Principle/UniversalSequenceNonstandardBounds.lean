module

public import Pigeonhole_Principle.FullArithmeticRegularity

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith
universe u v
variable {M : Type u} {N : Type v} [ExpArith M] [ExpArith N]

theorem initial_of_definable_numeral_cuts (hPA : ModelsFirstOrderPA M) (e : M → N)
    (hz : e 0 = 0) (hs : ∀ a, e (a+1) = e a+1)
    (hcuts : ∀ b : N, FirstOrderDefinable (fun v : Fin 1 → M ↦ b < e (v 0))) :
    ∀ a b, b ≤ e a → ∃ x, e x = b := by
  intro a b hba
  obtain ⟨m,hm,hleast⟩ := (hcuts b).exists_least hPA
    (show ∃ m : M, b < e m from ⟨a+1,(hs a).symm ▸ lt_of_le_of_lt hba (ExpArith.lt_add_one _)⟩)
  change b < e m at hm
  have hpos : 0 < m := by
    by_contra hn
    have he : m = 0 := le_antisymm (not_lt.mp hn) zero_le
    rw [he,hz] at hm
    exact (not_lt_of_ge zero_le) hm
  have h1 : 1 ≤ m := by simpa using (add_one_le_iff.mpr hpos)
  let x := subM m 1
  have hsucc : x+1 = m := subM_add_cancel h1
  have hx : x < m := hsucc ▸ ExpArith.lt_add_one x
  have lo : e x ≤ b := not_lt.mp (hleast x hx)
  have hi : b ≤ e x := lt_add_one_iff.mp (by simpa only [← hsucc,hs] using hm)
  exact ⟨x,le_antisymm lo hi⟩

theorem uniform_overspill_below (hPA : ModelsFirstOrderPA M) {Q : M → Prop}
    (hQ : FirstOrderDefinable (fun v : Fin 1 → M ↦ Q (v 0)))
    (hstd : ∀ n : ℕ, Q (n : M)) (c : M) (hc : ∀ n : ℕ, (n : M) < c) :
    ∃ k < c, (∀ n : ℕ, (n : M) < k) ∧ ∀ a ≤ k, Q a := by
  let good := fun a ↦ a < c ∧ Q a
  have hdef : FirstOrderDefinable (fun v : Fin 1 → M ↦ good (v 0)) :=
    (FirstOrderDefinable.of_delta0 ((Delta0Function.var (0 : Fin 1)).lt (.const c))).and hQ
  have hbad : ∃ m : M, ¬ good m := ⟨c,fun h ↦ lt_irrefl _ h.1⟩
  obtain ⟨m,hng,hmin⟩ := hdef.not.exists_least hPA hbad
  have below (a : M) (h : a < m) : good a := not_not.mp (hmin a h)
  have after (n : ℕ) : (n : M) < m := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero]
      by_contra hn
      have hm : m = 0 := le_antisymm (not_lt.mp hn) zero_le
      exact hng (hm ▸ ⟨by simpa using hc 0,by simpa using hstd 0⟩)
    | succ n ih =>
      have hl : (n : M)+1 ≤ m := add_one_le_iff.mpr ih
      rw [Nat.cast_succ]
      exact lt_of_le_of_ne hl (fun he ↦ hng (he ▸ ⟨by simpa using hc (n+1),by simpa using hstd (n+1)⟩))
  have one_le : 1 ≤ m := by simpa using (after 1).le
  let k := subM m 1
  have hk : k+1 = m := subM_add_cancel one_le
  have hklt : k < m := hk ▸ ExpArith.lt_add_one k
  refine ⟨k,(below k hklt).1,?_,fun a ha ↦ (below a (lt_of_le_of_lt ha hklt)).2⟩
  intro n
  have h := after (n+1)
  rw [Nat.cast_succ,← hk] at h
  exact lt_of_add_lt_add_right h

end Pigeonhole_Principle.UniversalSequence
