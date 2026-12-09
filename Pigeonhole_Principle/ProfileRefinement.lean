module

public import Pigeonhole_Principle.Hypergraph
public import Pigeonhole_Principle.TupleCoding
public import Pigeonhole_Principle.FunctionTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_profile_refinement (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F)
    {k : M} (hcolor : ∀ v, F v < k)
    (B Q α s A a : M) (_hk : 0 < k) (hs : s ≤ Q)
    (hsize : profileBound r Q k * a ≤ cardMask B A) :
    ∃ H < exp2 B, cardMask B H = a ∧ MaskSubset B H A ∧
      ∀ v : Fin r → M, (∀ j, v j < s) →
        ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 →
          F (Fin.snoc (fun j ↦ seqAt B α (v j)) x) =
            F (Fin.snoc (fun j ↦ seqAt B α (v j)) y) := by
  let L := profileLength r Q
  let W := k * L
  let f : (Fin 2 → M) → M := fun w ↦
    F (Fin.snoc (fun j : Fin r ↦ seqAt B α (seqAt Q (w 1) (j.val : M))) (w 0))
  have hf : Delta0Function f := by
    apply hF.snoc_comp
    · intro j
      exact Delta0Function.seq hI0 (.const B) (.const α)
        (Delta0Function.seq hI0 (.const Q) (.var 1) (.const (j.val : M)))
    · exact .var 0
  obtain ⟨g, hg, hgb, hge⟩ := hf.exists_tabulation hI0 k L
    (fun _ _ _ ↦ lt_trans (hcolor _) (lt_exp2 k))
  obtain ⟨c, _hc, hce⟩ := hg.exists_seq_code hI0 W B
    (fun x _ ↦ hgb ![x])
  have hcc : ∀ x < B, bitM A x = 1 → seqAt W c x < profileBound r Q k := by
    intro x hx _
    rw [hce x hx]
    exact hgb ![x]
  obtain ⟨i, _hi, H, hH, hcard, hfiber⟩ :=
    exists_monochromatic_subset_of_mul_le hI0 B A W c (profileBound r Q k) a
      (exp2_pos W) hsize hcc
  refine ⟨H, hH, hcard, (fun x hx hHx ↦ (hfiber x hx hHx).1), ?_⟩
  intro v hv x hx y hy hHx hHy
  obtain ⟨t, ht, htv⟩ := exists_tuple_code hI0 Q v
    (fun j ↦ lt_of_lt_of_le (hv j) hs)
  have hgxy : g ![x] = g ![y] := by
    rw [← hce x hx, ← hce y hy]
    exact (hfiber x hx hHx).2.trans (hfiber y hy hHy).2.symm
  have hex := hge ![x] t ht
  have hey := hge ![y] t ht
  change seqAt k (g ![x]) t =
    F (Fin.snoc (fun j : Fin r ↦ seqAt B α (seqAt Q t (j.val : M))) x) at hex
  change seqAt k (g ![y]) t =
    F (Fin.snoc (fun j : Fin r ↦ seqAt B α (seqAt Q t (j.val : M))) y) at hey
  simp only [htv] at hex hey
  exact hex.symm.trans ((congrArg (fun z ↦ seqAt k z t) hgxy).trans hey)

end Pigeonhole_Principle
