module

public import Pigeonhole_Principle.ErdosRadoSubsets
public import Pigeonhole_Principle.Prehomogeneous
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.ErdosRado

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_subset_profile_refinement (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {F : (Fin ((r + 1) + 1) → M) → M} (hF : Delta0Function F)
    (B s α p A a k : M) (hk : 0 < k) (hcolor : ∀ v, F v < k)
    (hA : A < exp2 B) (hsize : powerM k (binomialM s (r : M)) * a ≤ cardMask B A) :
    ∃ H < exp2 B, cardMask B H = a ∧ MaskSubset B H A ∧
      ∀ v : Fin r → M, StrictMono v → (∀ j, v j < s) →
        ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 →
          F (Fin.snoc (Fin.snoc (fun j ↦ seqAt B α (v j)) p) x) =
            F (Fin.snoc (Fin.snoc (fun j ↦ seqAt B α (v j)) p) y) := by
  obtain ⟨T, _hT, _hrows, hcover⟩ := exists_subset_tuple_rows hI0 s r
  let fs : Fin (r + 1) → (Fin 2 → M) → M :=
    Fin.snoc (fun j w ↦ seqAt B α (seqAt s (seqAt (s * (r : M)) T (w 0)) (j.val : M)))
      (fun _ ↦ p)
  have hfs : ∀ j, Delta0Function (fs j) := by
    intro j
    cases j using Fin.lastCases with
    | last =>
      simp only [fs, Fin.snoc_last]
      exact .const p
    | cast j =>
      simp only [fs, Fin.snoc_castSucc]
      exact .seq hI0 (.const B) (.const α)
        (.seq hI0 (.const s)
          (.seq hI0 (.const (s * (r : M))) (.const T) (.var 0)) (.const (j.val : M)))
  let f : (Fin 2 → M) → M := fun w ↦ F (Fin.snoc (fun j ↦ fs j w) (w 1))
  have hf : Delta0Function f := hF.snoc_comp fs hfs (.var 1)
  obtain ⟨H, hH, hHc, hHA, hstable⟩ := exists_exact_profile_refinement hI0
    B A a k (binomialM s (r : M)) hf hk (fun _ ↦ hcolor _) hA hsize
  refine ⟨H, hH, hHc, hHA, ?_⟩
  intro v hv hvs x hx y hy hHx hHy
  obtain ⟨j, hj, hjv⟩ := hcover v hv hvs
  have he (z : M) : f ![j, z] =
      F (Fin.snoc (Fin.snoc (fun i ↦ seqAt B α (v i)) p) z) := by
    apply congrArg F
    ext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Matrix.cons_val_one, Matrix.cons_val_zero]
    | cast i =>
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_castSucc, fs, Fin.snoc_last]
      | cast i =>
        simpa only [Fin.snoc_castSucc, fs, Matrix.cons_val_zero] using
          congrArg (seqAt B α) (congrFun hjv i)
  exact (he x).symm.trans ((hstable j hj x hx y hy hHx hHy).trans (he y))

theorem append_after_subset_refinement {r : ℕ}
    {F : (Fin ((r + 1) + 1) → M) → M} {B α s A β D p : M}
    (hzero : ∀ v, ¬ StrictMono (fun j : Fin (r + 1) ↦ v j.castSucc) → F v = 0)
    (hgood : GoodStem (r + 1) F B α s A)
    (hp : p < B) (hpA : bitM A p = 1)
    (hnew : seqAt B β s = p) (hold : ∀ j < s, seqAt B β j = seqAt B α j)
    (hβinc : ∀ j l : M, j < l → l < s + 1 → seqAt B β j < seqAt B β l)
    (hsub : MaskSubset B D A) (hgreater : ∀ x < B, bitM D x = 1 → p < x)
    (hprofile : ∀ v : Fin r → M, StrictMono v → (∀ j, v j < s) →
      ∀ x < B, ∀ y < B, bitM D x = 1 → bitM D y = 1 →
        F (Fin.snoc (Fin.snoc (fun j ↦ seqAt B α (v j)) p) x) =
          F (Fin.snoc (Fin.snoc (fun j ↦ seqAt B α (v j)) p) y)) :
    GoodStem (r + 1) F B β (s + 1) D := by
  apply hgood.append_after_refinement hp hpA hnew hold hsub hgreater
  intro v hv x hx y hy hDx hDy
  by_cases hvOld : ∀ j, v j < s
  · have he : (fun j ↦ seqAt B β (v j)) = (fun j ↦ seqAt B α (v j)) :=
      funext (fun j ↦ hold (v j) (hvOld j))
    rw [he]
    exact hgood.2.2.2 v hvOld x hx y hy (Or.inr (hsub x hx hDx)) (Or.inr (hsub y hy hDy))
  by_cases hmono : StrictMono (fun j ↦ seqAt B β (v j))
  · have hvMono : StrictMono v := by
      intro i j hij
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with hji | hji
      · exact lt_asymm (hmono hij) (hβinc _ _ hji (hv i))
      · exact (ne_of_lt (hmono hij)) (congrArg (seqAt B β) hji.symm)
    have hlast : v (Fin.last r) = s := by
      apply le_antisymm (lt_add_one_iff.mp (hv (Fin.last r)))
      by_contra hn
      apply hvOld
      intro j
      exact lt_of_le_of_lt (hvMono.monotone (Fin.le_last j)) (not_le.mp hn)
    let w : Fin r → M := fun j ↦ v j.castSucc
    have hwMono : StrictMono w := fun i j hij ↦ hvMono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hws : ∀ j, w j < s := by
      intro j
      exact (hvMono j.castSucc_lt_last).trans_le hlast.le
    have he : (fun j ↦ seqAt B β (v j)) = Fin.snoc (fun j ↦ seqAt B α (w j)) p := by
      ext j
      cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, hlast, hnew]
      | cast j => simpa only [Fin.snoc_castSucc] using hold (w j) (hws j)
    rw [he]
    exact hprofile w hwMono hws x hx y hy hDx hDy
  · have hx0 : F (Fin.snoc (fun j ↦ seqAt B β (v j)) x) = 0 := by
      apply hzero
      simpa only [Fin.snoc_castSucc] using hmono
    have hy0 : F (Fin.snoc (fun j ↦ seqAt B β (v j)) y) = 0 := by
      apply hzero
      simpa only [Fin.snoc_castSucc] using hmono
    exact hx0.trans hy0.symm

theorem delta0_strictMono {n r : ℕ} {f : Fin r → (Fin n → M) → M}
    (hf : ∀ j, Delta0Function (f j)) :
    Delta0Definable (fun w ↦ StrictMono (fun j ↦ f j w)) := by
  have hp : Delta0Definable (fun w : Fin n → M ↦
      ∀ i j : Fin r, (i.val : M) < (j.val : M) → f i w < f j w) :=
    Delta0Definable.fin_all (fun i ↦ Delta0Definable.fin_all (fun j ↦
      ((Delta0Function.const (i.val : M)).lt (.const (j.val : M))).imp
        ((hf i).lt (hf j))))
  exact hp.congr (fun _ ↦ by simp only [StrictMono, natCast_strictMono.lt_iff_lt, Fin.lt_def])

end Pigeonhole_Principle.ErdosRado
