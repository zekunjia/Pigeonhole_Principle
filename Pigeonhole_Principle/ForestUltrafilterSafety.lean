module

public import Pigeonhole_Principle.ForestUltrafilters

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith CodedUltrapower CodedUltrapower.InverseThreads

variable {M : Type*} [ExpArith M]

theorem captured_of_down (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    {i k : ℕ} (h : i ≤ k) (e c Q : M) (Z : Set M)
    (x : ForestIndex hI0 scale K L k)
    (hc : Certificate.Captured e Z c Q (blockLength L i)
      (randomValue hI0 scale K L i (forestDown hI0 scale K L h x).val)) :
    Certificate.Captured e Z c Q (blockLength L k) (randomValue hI0 scale K L k x.val) := by
  induction h with
  | refl =>
    simpa only [forestDown,down,Nat.leRecOn_self,id_eq] using hc
  | @step t h ih =>
    apply capture_forget hI0 scale K L t e c Q Z x.val x.property
    apply ih ((forestProjection hI0 scale K L t).index x)
    simpa only [forestDown,down,Nat.leRecOn_succ h,Function.comp_apply] using hc

theorem not_eventually_captured (hI : ModelsFirstOrderISigma 1 M) (hI0 : ModelsISigma 0 M ∅)
    (c : M) (hc : ∀ n : ℕ, (n : M) < c) (K L : ℕ → M)
    (U : ∀ t, Ultrafilter (ForestIndex hI0 (c+1) K L t))
    (hm : ∀ t a, (forest hI0 (c+1) K L t).members a ∈ U t → ∃ k, ∃ h : t ≤ k, ∃ b,
      (forest hI0 (c+1) K L k).Pos ((forest hI0 (c+1) K L k).maskSet b) ∧
      (forest hI0 (c+1) K L k).members b ⊆ forestDown hI0 (c+1) K L h ⁻¹'
        (forest hI0 (c+1) K L t).members a) (t : ℕ) (Q : M) :
    ¬ ∀ᶠ x in (U t).toFilter, Certificate.Captured
      (Certificate.universalIndex.eval Fin.elim0) ∅ c Q (blockLength L t)
        (randomValue hI0 (c+1) K L t x.val) := by
  intro he
  obtain ⟨a,_,hbits⟩ := exists_forest_capture_mask hI hI0 (c+1) c K L t Q
  obtain ⟨k,h,b,hp,hsub⟩ := hm t a (Filter.mem_of_superset he (fun x hx ↦ (hbits x.val x.property).mpr hx))
  apply not_positive_captured hI hI0 c hc K L k Q
  apply hp.mono
  intro z hz
  let x : ForestIndex hI0 (c+1) K L k := ⟨z,hz.1⟩
  apply captured_of_down hI0 (c+1) K L h _ c Q ∅ x
  exact (hbits _ (forestDown hI0 (c+1) K L h x).property).mp
    (hsub (show x ∈ (forest hI0 (c+1) K L k).members b from hz.2))

theorem exists_safe_forest_ultrafilters [Countable M] (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (c : M) (hc : ∀ n : ℕ, (n : M) < c)
    (K L : ℕ → M) (mono : Monotone K) (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j)) :
    let T := forest hI0 (c+1) K L
    let P := forestProjection hI0 (c+1) K L
    ∃ U : ∀ t, Ultrafilter (ForestIndex hI0 (c+1) K L t),
      (∀ t, (P t).sourceUltrafilter (U (t+1)) = U t) ∧
      (∀ t Q, ¬ ∀ᶠ x in (U t).toFilter, Certificate.Captured
        (Certificate.universalIndex.eval Fin.elim0) ∅ c Q (blockLength L t)
        (randomValue hI0 (c+1) K L t x.val)) ∧
      ∀ t j, j < t → ∀ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) →
        (∀ x < (T t).size, f x < exp2 (K j)) → ∃ k, ∃ h : t ≤ k, ∃ r < (exp2 (K j))^4,
          {x | seqAt (K j) (forestTable hI0 (c+1) K L k j x.val) r =
            f (forestDown hI0 (c+1) K L h x).val} ∈ U k := by
  have h2 : (2 : M) ≤ c := by simpa using (hc 2).le
  obtain ⟨U,hcompat,hpos,hrows⟩ := exists_forest_ultrafilters hI0 (c+1) (h2.trans le_self_add) K L mono hy
  exact ⟨U,hcompat,not_eventually_captured hI hI0 c hc K L U hpos,hrows⟩

end Pigeonhole_Principle.RandomBlock.PackedShape
