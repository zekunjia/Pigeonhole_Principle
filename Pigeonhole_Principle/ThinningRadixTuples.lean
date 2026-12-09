module

public import Pigeonhole_Principle.ThinningTransferDefinability
public import Pigeonhole_Principle.WeightAveragingDivision
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

def radixCode (b : M) : {r : ℕ} → (Fin r → M) → M
  | 0, _ => 0
  | r + 1, v => v 0 + b * radixCode b (fun i : Fin r ↦ v i.succ)

noncomputable def radixDecode (b z : M) : {r : ℕ} → Fin r → M
  | 0 => Fin.elim0
  | r + 1 => Fin.cases (modM z b) (radixDecode b (divM z b) (r := r))

theorem radixCode_lt (b : M) (hb : 0 < b) {r : ℕ} (v : Fin r → M)
    (hv : ∀ i, v i < b) : radixCode b v < b ^ r := by
  induction r with
  | zero => simp only [radixCode, pow_zero]; exact zero_lt_one
  | succ r ih =>
    have ht := ih (fun i ↦ v i.succ) (fun i ↦ hv i.succ)
    calc
      radixCode b v = b * radixCode b (fun i : Fin r ↦ v i.succ) + v 0 := by
        rw [radixCode, add_comm]
      _ < b * radixCode b (fun i : Fin r ↦ v i.succ) + b := add_lt_add_right (hv 0) _
      _ = b * (radixCode b (fun i : Fin r ↦ v i.succ) + 1) := by ring
      _ ≤ b * b ^ r := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr ht) hb.le
      _ = b ^ (r + 1) := by rw [pow_succ]; exact mul_comm _ _

theorem radixDecode_code (_hI0 : ModelsISigma 0 M ∅) (b : M) (_hb : 0 < b)
    {r : ℕ} (v : Fin r → M) (hv : ∀ i, v i < b) :
    radixDecode b (radixCode b v) = v := by
  induction r with
  | zero => funext i; exact i.elim0
  | succ r ih =>
    have he : radixCode b v = b * radixCode b (fun i : Fin r ↦ v i.succ) + v 0 := by
      rw [radixCode, add_comm]
    have hdm := divM_eq_and_modM_eq he (hv 0)
    funext i
    cases i using Fin.cases with
    | zero => simpa only [radixDecode, Fin.cases_zero] using hdm.2
    | succ i =>
      simp only [radixDecode, Fin.cases_succ, hdm.1]
      exact congrFun (ih (fun i ↦ v i.succ) (fun i ↦ hv i.succ)) i

theorem radixDecode_lt (hI0 : ModelsISigma 0 M ∅) (b z : M) (hb : 0 < b)
    {r : ℕ} (i : Fin r) : radixDecode b z i < b := by
  induction r generalizing z with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact modM_lt hI0 hb
    | succ i => exact ih _ i

theorem radixCode_decode (hI0 : ModelsISigma 0 M ∅) (b z : M) (hb : 0 < b)
    {r : ℕ} (hz : z < b ^ r) : radixCode b (radixDecode b z (r := r)) = z := by
  induction r generalizing z with
  | zero =>
    have hz1 : z < 0 + 1 := by simpa only [pow_zero, zero_add] using hz
    have hz0 : z = 0 := le_antisymm (lt_add_one_iff.mp hz1) zero_le
    exact hz0.symm
  | succ r ih =>
    have hd : divM z b < b ^ r := by
      by_contra hn
      have hle := mul_le_mul_of_nonneg_left (not_lt.mp hn) hb.le
      have hq : b * divM z b ≤ z := by
        calc b * divM z b ≤ b * divM z b + modM z b := le_self_add
             _ = z := mul_divM_add_modM hI0 hb
      have hz' : z < b * b ^ r := by simpa only [pow_succ, mul_comm] using hz
      exact not_lt_of_ge (hle.trans hq) hz'
    change modM z b + b * radixCode b (radixDecode b (divM z b) (r := r)) = z
    rw [ih _ hd, add_comm]
    exact mul_divM_add_modM hI0 hb

theorem radixCode_injective (hI0 : ModelsISigma 0 M ∅) (b : M) (hb : 0 < b)
    {r : ℕ} {v w : Fin r → M} (hv : ∀ i, v i < b) (hw : ∀ i, w i < b)
    (he : radixCode b v = radixCode b w) : v = w := by
  rw [← radixDecode_code hI0 b hb v hv, he, radixDecode_code hI0 b hb w hw]

theorem delta0_radixCode {n r : ℕ} {b : (Fin n → M) → M}
    {v : Fin r → (Fin n → M) → M} (hb : Delta0Function b)
    (hv : ∀ i, Delta0Function (v i)) :
    Delta0Function (fun w ↦ radixCode (b w) (fun i ↦ v i w)) := by
  induction r with
  | zero => exact .const 0
  | succ r ih => exact (hv 0).add (hb.mul (ih (fun i ↦ hv i.succ)))

theorem remainder_eq_subM_quotient (hI0 : ModelsISigma 0 M ∅) (a b : M) :
    modM a b = subM a (b * divM a b) := by
  classical
  by_cases hb : b = 0
  · subst b
    have hn : ¬ ∃ q r : M, a = 0 * q + r ∧ r < 0 := by
      rintro ⟨_q, r, _he, hr⟩
      exact not_lt_of_ge zero_le hr
    rw [modM_def, dite_eq_right hn]
    simp only [zero_mul, subM_zero]
  · have hb' : 0 < b := lt_of_le_of_ne zero_le (Ne.symm hb)
    have he := mul_divM_add_modM hI0 (a := a) hb'
    have hle : b * divM a b ≤ a := le_self_add.trans he.le
    exact ((subM_eq_iff hle).mpr he).symm

theorem delta0_remainder (hI0 : ModelsISigma 0 M ∅) {n : ℕ}
    {a b : (Fin n → M) → M} (ha : Delta0Function a) (hb : Delta0Function b) :
    Delta0Function (fun v ↦ modM (a v) (b v)) :=
  (ha.subM (hb.mul (Delta0Function.quotient hI0 ha hb))).congr
    (fun v ↦ (remainder_eq_subM_quotient hI0 (a v) (b v)).symm)

theorem delta0_radixDecode (hI0 : ModelsISigma 0 M ∅) {n r : ℕ}
    {b z : (Fin n → M) → M} (hb : Delta0Function b) (hz : Delta0Function z) (i : Fin r) :
    Delta0Function (fun v ↦ radixDecode (b v) (z v) i) := by
  induction r generalizing z with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact delta0_remainder hI0 hz hb
    | succ i => exact ih (Delta0Function.quotient hI0 hz hb) i

end Pigeonhole_Principle.Thinning
