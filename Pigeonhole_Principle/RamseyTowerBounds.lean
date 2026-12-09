module

public import Pigeonhole_Principle.InternalExponentialBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem nonstandard_of_le {x y : M} (hx : ∀ m : ℕ, (m : M) < x)
    (hxy : x ≤ y) : ∀ m : ℕ, (m : M) < y := fun m ↦ (hx m).trans_le hxy

theorem profileExponent_mul_le_twStep (hI0 : ModelsISigma 0 M ∅)
    {z Q k : M} (hz : ∀ m : ℕ, (m : M) < z)
    (hQ : Q ≤ z + 1) (hk : k ≤ z) (r : ℕ) (hr : r ≤ 3) :
    profileExponent r Q k * Q ≤ twStep z := by
  have hz1 : 1 ≤ z := by simpa only [Nat.cast_one] using (hz 1).le
  have hrM : (r : M) ≤ 3 := by
    simpa only [Nat.cast_ofNat] using (natCast_strictMono (M := M)).monotone hr
  have hQr : Q * (r : M) ≤ 3 * z + 3 := by
    calc
      Q * (r : M) ≤ (z + 1) * 3 := by gcongr
      _ = 3 * z + 3 := by ring
  have hE1 : 1 ≤ exp2 (3 * z + 3) := by
    simpa only [zero_add] using add_one_le_iff.mpr (exp2_pos (3 * z + 3))
  have hprofile : profileExponent r Q k ≤ (z + 1) * exp2 (3 * z + 3) := by
    calc
      k * exp2 (Q * (r : M)) + 1 ≤ z * exp2 (3 * z + 3) + exp2 (3 * z + 3) := by
        gcongr
        exact exp2_mono hQr
      _ = _ := by ring
  have hpoly : (z + 1) ^ 2 * 8 ≤ exp2 z := by
    have hs : (z + 1) ^ 2 ≤ 4 * z ^ 2 := by
      calc
        (z + 1) ^ 2 ≤ (z + z) ^ 2 := pow_le_pow_left' (add_le_add le_rfl hz1) 2
        _ = 4 * z ^ 2 := by ring
    calc
      (z + 1) ^ 2 * 8 ≤ (4 * z ^ 2) * 8 := mul_le_mul_of_nonneg_right hs zero_le
      _ = 32 * z ^ 2 := by ring
      _ ≤ exp2 z := by
        simpa only [Nat.cast_ofNat] using
          nat_mul_pow_le_exp2_of_nonstandard hI0 hz 32 2
  calc
    profileExponent r Q k * Q ≤ ((z + 1) * exp2 (3 * z + 3)) * (z + 1) := by gcongr
    _ = ((z + 1) ^ 2 * 8) * exp2 (3 * z) := by
      rw [exp2_add]
      have h3 : exp2 (3 : M) = 8 := by
        simpa using exp2_natCast (M := M) 3
      rw [h3]
      ring
    _ ≤ exp2 z * exp2 (3 * z) := mul_le_mul_of_nonneg_right hpoly zero_le
    _ = twStep z := by rw [← exp2_add, twStep]; congr 1; ring

theorem ramseyBound_step_le_twStep_twStep (hI0 : ModelsISigma 0 M ∅)
    {z a k : M} (hz : ∀ m : ℕ, (m : M) < z) (hk : k ≤ z)
    (r : ℕ) (hr : r ≤ 2) (hb : ramseyBound (r + 1) a k ≤ z) :
    ramseyBound (r + 2) a k ≤ twStep (twStep z) := by
  change exp2 (profileExponent (r + 1) (ramseyBound (r + 1) a k + 1) k *
    (ramseyBound (r + 1) a k + 1)) ≤ exp2 (4 * twStep z)
  apply exp2_mono
  exact (profileExponent_mul_le_twStep hI0 hz (add_le_add hb le_rfl) hk
    (r + 1) (by omega)).trans (by
      calc twStep z = 1 * twStep z := (one_mul _).symm
           _ ≤ 4 * twStep z := by gcongr; norm_num)

theorem ramseyBound_one_le_twStep_twStep (hI0 : ModelsISigma 0 M ∅)
    {u k : M} (hu : ∀ m : ℕ, (m : M) < u) (hk : k ≤ exp2 (u ^ 3)) :
    ramseyBound 1 u k ≤ twStep (twStep u) := by
  have hE1 : 1 ≤ exp2 (u ^ 3) := by
    simpa only [zero_add] using add_one_le_iff.mpr (exp2_pos (u ^ 3))
  have hu1 : u + 1 ≤ exp2 u := add_one_le_iff.mpr (lt_exp2 u)
  have hup : u ^ 3 ≤ exp2 u := pow_le_exp2_of_nonstandard hI0 hu 3
  have hu4 : u ≤ 4 * u := by
    calc u = 1 * u := (one_mul _).symm
         _ ≤ 4 * u := by gcongr; norm_num
  calc
    ramseyBound 1 u k = k * u + 1 := rfl
    _ ≤ exp2 (u ^ 3) * u + exp2 (u ^ 3) := by gcongr
    _ = exp2 (u ^ 3) * (u + 1) := by ring
    _ ≤ exp2 (u ^ 3) * exp2 u := mul_le_mul_of_nonneg_left hu1 zero_le
    _ = exp2 (u ^ 3 + u) := (exp2_add _ _).symm
    _ ≤ exp2 (4 * exp2 (4 * u)) := by
      apply exp2_mono
      calc
        u ^ 3 + u ≤ exp2 u + exp2 u := add_le_add hup (lt_exp2 u).le
        _ ≤ exp2 (4 * u) + exp2 (4 * u) := add_le_add (exp2_mono hu4) (exp2_mono hu4)
        _ = 2 * exp2 (4 * u) := (two_mul _).symm
        _ ≤ 4 * exp2 (4 * u) := by gcongr; norm_num
    _ = twStep (twStep u) := rfl

theorem ramseyBound_le_tower (hI1 : ModelsFirstOrderISigma 1 M)
    {u k : M} (hu : ∀ m : ℕ, (m : M) < u) (hk : k ≤ exp2 (u ^ 3))
    (r : ℕ) (hr : r ≤ 3) :
    ramseyBound (r + 1) u k ≤ towerM hI1 ((2 * (r + 1) : ℕ) : M) u := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  have hu1 : 1 ≤ u := by simpa only [Nat.cast_one] using (hu 1).le
  have hkbase : k ≤ ramseyBound 1 u k := by
    calc k = k * 1 := (mul_one k).symm
         _ ≤ k * u := mul_le_mul_of_nonneg_left hu1 zero_le
         _ ≤ k * u + 1 := le_self_add
  have hbase : ramseyBound 1 u k ≤ towerM hI1 (2 : M) u := by
    rw [show (2 : M) = (0 + 1) + 1 by norm_num, towerM_succ, towerM_succ, towerM_zero]
    exact ramseyBound_one_le_twStep_twStep hI0 hu hk
  induction r with
  | zero => simpa only [Nat.zero_add, mul_one, Nat.cast_ofNat] using hbase
  | succ r ih =>
    have hi := ih (by omega)
    let z := towerM hI1 ((2 * (r + 1) : ℕ) : M) u
    have hz : ∀ m : ℕ, (m : M) < z := nonstandard_of_le hu (le_towerM hI1 _ _)
    have hkz : k ≤ z := hkbase.trans (hbase.trans
      (towerM_mono_height hI1 (by
        simpa only [Nat.cast_ofNat] using
          (natCast_strictMono (M := M)).monotone (show 2 ≤ 2 * (r + 1) by omega)) u))
    have hs := ramseyBound_step_le_twStep_twStep hI0 hz hkz r (by omega) hi
    have he : ((2 * (r + 1 + 1) : ℕ) : M) = ((2 * (r + 1) : ℕ) : M) + 1 + 1 := by
      rw [show 2 * (r + 1 + 1) = 2 * (r + 1) + 1 + 1 by omega]
      simp only [Nat.cast_add, Nat.cast_one]
    simpa only [he, towerM_succ] using hs

theorem ramseyBound_four_le_tower_eight (hI1 : ModelsFirstOrderISigma 1 M)
    {u k : M} (hu : ∀ m : ℕ, (m : M) < u) (hk : k ≤ exp2 (u ^ 3)) :
    ramseyBound 4 u k ≤ towerM hI1 8 u := by
  simpa using ramseyBound_le_tower hI1 hu hk 3 (by omega)

theorem ramseyBound_pairs_le_tower_three (hI1 : ModelsFirstOrderISigma 1 M)
    {x a k : M} (hx : ∀ m : ℕ, (m : M) < x) (ha : a ≤ x) (hk : k ≤ x) :
    ramseyBound 2 a k ≤ towerM hI1 3 x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  have hx1 : 1 ≤ x := by simpa only [Nat.cast_one] using (hx 1).le
  have hE1 : 1 ≤ exp2 x := by
    simpa only [zero_add] using add_one_le_iff.mpr (exp2_pos x)
  have hbase : ramseyBound 1 a k ≤ twStep x := by
    calc
      k * a + 1 ≤ x * x + 1 := by gcongr
      _ = x ^ 2 + 1 := by ring
      _ ≤ exp2 x + exp2 x := add_le_add (pow_le_exp2_of_nonstandard hI0 hx 2) hE1
      _ = exp2 (x + 1) := (exp2_succ x).symm
      _ ≤ exp2 (4 * x) := by
        apply exp2_mono
        calc
          x + 1 ≤ x + x := add_le_add le_rfl hx1
          _ = 2 * x := (two_mul x).symm
          _ ≤ 4 * x := by gcongr; norm_num
  have hstep := ramseyBound_step_le_twStep_twStep hI0
    (nonstandard_of_le hx (lt_twStep x).le) (hk.trans (lt_twStep x).le) 0 (by omega) hbase
  rw [show (3 : M) = (0 + 1) + 1 + 1 by norm_num,
    towerM_succ, towerM_succ, towerM_succ, towerM_zero]
  exact hstep

end Pigeonhole_Principle
