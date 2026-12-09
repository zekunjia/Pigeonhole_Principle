module

public import Pigeonhole_Principle.UniformInjectionSystems
public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.ThinningRadixTuples
public import Pigeonhole_Principle.BinaryStringPrefixes

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith

variable {M : Type*} [ExpArith M]

private theorem dyadic_between (hI0 : ModelsISigma 0 M ∅) {b : M} (hb : 0 < b) :
    ∃ k : M, b ≤ exp2 k ∧ exp2 k ≤ 2*b := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ b ≤ exp2 (v 0)) :=
    (Delta0Function.const b).le (Delta0Function.var 0).exp2
  obtain ⟨k,ok,least⟩ := hd.exists_least hI0 ⟨b,(lt_exp2 b).le⟩
  refine ⟨k,ok,?_⟩
  by_cases z : k = 0
  · rw [z,exp2_zero]
    exact (by simpa using add_one_le_iff.mpr hb : 1 ≤ b).trans (by rw [two_mul]; exact le_self_add)
  · have hp : subM k 1+1 = k := subM_add_cancel (by simpa using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm z)))
    have hlt : subM k 1 < k := (ExpArith.lt_add_one _).trans_eq hp
    have hsm : exp2 (subM k 1) < b := lt_of_not_ge (least _ hlt)
    rw [← hp,exp2_add,exp2_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hsm.le zero_le

theorem exists_dyadic_injection (hI0 : ModelsISigma 0 M ∅) {p : ℕ}
    (φ : FOFormula (p+2)) (hs : φ.IsSigma 2) (v : Fin p → M) {c : M}
    (hc : 0 < c) (hinj : FormulaInjection φ v (2*c) c) :
    ∃ (k b : M) (q : ℕ) (θ : FOFormula (q+2)) (u : Fin q → M),
      θ.IsSigma 2 ∧ 2*b ≤ exp2 k ∧ FormulaInjection θ u (exp2 k) b := by
  let a := 2*c
  have ha : 0 < a := mul_pos (by norm_num) hc
  obtain ⟨k,hlo,hhi⟩ := dyadic_between hI0 (mul_pos (by norm_num : 0 < (2:M)) (mul_pos hc hc))
  have bound : exp2 k ≤ a*a := hhi.trans_eq (by dsimp [a]; ring)
  let G := fun x y : M ↦ FOHolds φ (Fin.snoc (Fin.snoc v x) y)
  have defG : SigmaDefinable 2 (fun w : Fin 2 → M ↦ G (w 0) (w 1)) :=
    (SigmaDefinable.of_formula_params (q := 2) φ hs v).congr (fun w ↦ by
      have hw : w = ![w 0,w 1] := by ext i; fin_cases i <;> rfl
      rw [hw,append_two]; rfl)
  let quot : Fin 2 → (Fin 2 → M) → M := ![fun w ↦ divM (w 0) a,fun w ↦ divM (w 1) c]
  let remn : Fin 2 → (Fin 2 → M) → M := ![fun w ↦ modM (w 0) a,fun w ↦ modM (w 1) c]
  have hq (i : Fin 2) : Delta0Function (quot i) := by
    fin_cases i
    · exact .quotient hI0 (.var 0) (.const a)
    · exact .quotient hI0 (.var 1) (.const c)
  have hr (i : Fin 2) : Delta0Function (remn i) := by
    fin_cases i
    · exact Thinning.delta0_remainder hI0 (.var 0) (.const a)
    · exact Thinning.delta0_remainder hI0 (.var 1) (.const c)
  obtain ⟨q,u,θ,hθ,he⟩ := (defG.comp quot hq).and (defG.comp remn hr)
  have graph (x y : M) : FOHolds θ (Fin.snoc (Fin.snoc u x) y) ↔
      G (divM x a) (divM y c) ∧ G (modM x a) (modM y c) := by
    simpa only [append_two,quot,remn,Matrix.cons_val_zero,Matrix.cons_val_one] using he ![x,y]
  refine ⟨k,c*c,q,θ,u,hθ,hlo,?_,?_⟩
  · intro x hx
    obtain ⟨s,hs',hg⟩ := hinj.1 _ (BinaryString.divM_lt_of_lt_mul hI0 ha (hx.trans_le bound))
    obtain ⟨t,ht,hg'⟩ := hinj.1 _ (modM_lt hI0 (a := x) ha)
    have hsuc : c*s+t < c*c := calc
      _ < c*s+c := add_lt_add_right ht _
      _ = c*(s+1) := by ring
      _ ≤ c*c := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hs') zero_le
    have pair := divM_eq_and_modM_eq (a := c*s+t) (b := c) rfl ht
    exact ⟨_,hsuc,(graph ..).mpr (by rw [pair.1,pair.2]; exact ⟨hg,hg'⟩)⟩
  · intro x hx x' hx' y hy y' hy' h h'
    obtain ⟨hqg,hrg⟩ := (graph ..).mp h
    obtain ⟨hqg',hrg'⟩ := (graph ..).mp h'
    have qi := hinj.2 _ (BinaryString.divM_lt_of_lt_mul hI0 ha (hx.trans_le bound))
      _ (BinaryString.divM_lt_of_lt_mul hI0 ha (hx'.trans_le bound))
      _ (BinaryString.divM_lt_of_lt_mul hI0 hc hy) _ (BinaryString.divM_lt_of_lt_mul hI0 hc hy') hqg hqg'
    have ri := hinj.2 _ (modM_lt hI0 ha) _ (modM_lt hI0 ha) _ (modM_lt hI0 hc) _ (modM_lt hI0 hc) hrg hrg'
    constructor
    · rintro rfl
      calc y = c * divM y c + modM y c := (mul_divM_add_modM hI0 hc).symm
           _ = c * divM y' c + modM y' c := by rw [qi.mp rfl,ri.mp rfl]
           _ = y' := mul_divM_add_modM hI0 hc
    · rintro rfl
      calc x = a * divM x a + modM x a := (mul_divM_add_modM hI0 ha).symm
           _ = a * divM x' a + modM x' a := by rw [qi.mpr rfl,ri.mpr rfl]
           _ = x' := mul_divM_add_modM hI0 ha

end Pigeonhole_Principle.HalfMeasureTrees
