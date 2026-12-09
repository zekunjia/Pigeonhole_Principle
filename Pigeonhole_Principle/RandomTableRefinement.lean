module

public import Pigeonhole_Principle.RandomLastTableRefinement
public import Pigeonhole_Principle.RandomTreeComposition

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_positive_table_matching (hI0 : ModelsISigma 0 M ∅)
    {d k : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {J A T : Fin k → M} {H V : Fin k → M → M} {m : Fin k → ℕ}
    {root B : M} {X Y : Set M} (hB : 0 < B) (hS : ∀ j, 2 ≤ S j)
    (h : PositiveTree d I N S E root X) (hX : ∀ x ∈ X, x < B)
    (K : M) (n : ℕ) (F : M → M) (G π : M → M)
    (hy : ∀ a : ℕ, (a : M) < exp2 K)
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGb : ∀ z, G z < exp2 K) (hT : ∀ j, exp2 K ≤ T j)
    (hV : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0)))
    (hmass : ∀ x ∈ X, exp2 (K * (exp2 K) ^ 4) ≤
      ((exp2 K) ^ 4) ^ n * cardMask (exp2 (K * (exp2 K) ^ 4)) (F x))
    (htail : ∀ x ∈ X, ∀ g < exp2 (K * (exp2 K) ^ 4), bitM (F x) g = 1 →
      MassTree k J A T H V m (x + B * g) Y)
    (hπ : ∀ z < B * exp2 (K * (exp2 K) ^ 4), π z = z)
    (hH : ∀ j x z, z < J j → bitM (H j x) z = 1 → π z = π x) :
    let C := exp2 (K * (exp2 K) ^ 4)
    ∃ r < (exp2 K) ^ 4,
      PositiveTree (k + (d + 1)) (appendLevels (Fin.snoc I (B * C)) J)
        (appendLevels (Fin.snoc N C) A)
        (appendLevels (Fin.snoc S ((exp2 K) ^ 4)) T)
        (appendLevels (Fin.snoc E (radixFibers hI0 B C hB).mask) H) root
        {z | z ∈ Y ∧ seqAt K (divM (π z) B) r = G z} := by
  let C := exp2 (K * (exp2 K) ^ 4)
  obtain ⟨f, W, hf, hW, hp⟩ := exists_color_pruned_tree_family hI0 k J V hV
    (exp2 K) (exp2_pos K) G hG hGb
  have hfc : Delta0Function (fun v : Fin 2 → M ↦ f (v 0 + B * v 1)) := by
    exact (hf.comp ![fun v : Fin 2 → M ↦ v 0 + B * v 1]
      (by
        intro j
        fin_cases j
        exact (Delta0Function.var 0).add
          ((Delta0Function.const B).mul (Delta0Function.var 1))))
  obtain ⟨r, hr, hpre⟩ := exists_positive_last_table_matching hI0 hB hS h hX K n F
    (fun v ↦ f (v 0 + B * v 1)) hy hF hfc (fun x g _ _ ↦ (hp (x + B * g)).1) hmass
  refine ⟨r, hr, hpre.append hW (m := fun j ↦ m j + 1) ?_⟩
  intro z hz
  have hx : modM z B ∈ X := hz.2.1
  have hg : divM z B < C := BinaryString.divM_lt_of_lt_mul hI0 hB hz.1
  have he : modM z B + B * divM z B = z := by
    rw [add_comm]
    exact mul_divM_add_modM hI0 hB
  have ht : MassTree k J A T H V m z Y := by
    simpa only [he] using htail (modM z B) hx (divM z B) hg hz.2.2.1
  have hmatch : seqAt K (divM z B) r = f z := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, he] using hz.2.2.2
  have hc := (ht.color_prune hT (hp z).2).keep_projection π hH
  apply hc.mono
  intro u hu
  have hπu : π u = z := hu.2.trans (hπ z hz.1)
  exact ⟨hu.1.1, by rw [hπu]; exact hmatch.trans hu.1.2.symm⟩

end Pigeonhole_Principle.RandomBlock
