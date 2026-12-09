module

public import Pigeonhole_Principle.EndExtensionInduction
public import Pigeonhole_Principle.UniformWitnessMatrix
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

private theorem bounded_witness_row_isPi {r p : ℕ}
    (hN : ModelsFirstOrderISigma r N) (θ : FOFormula (p + 3))
    (hθ : θ.IsPi r) (v : Fin p → N) (a : N) :
    PiDefinable r (fun w : Fin 1 → N ↦ ∀ x < a,
      ∃ y < w 0, ∃ z < w 0,
        FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z)) := by
  have hd : PiDefinable r (fun w : Fin 3 → N ↦
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    apply (PiDefinable.of_formula_params θ hθ v).congr
    intro w
    have hw : w = Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (w 0)) (w 1)) (w 2) := by
      ext j
      fin_cases j <;> simp [Fin.snoc]
    have hv : Fin.append v w =
        Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2) := by
      conv_lhs => rw [hw]
      simp only [Fin.append_snoc, Fin.append_elim0]
      congr 3
    rw [hv]
  have hd4 : PiDefinable r (fun w : Fin 4 → N ↦
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v (w 1)) (w 2)) (w 3))) :=
    (hd.reindex ![1, 2, 3]).congr (fun _ ↦ Iff.rfl)
  have hz := hd4.bounded_ex hN (TermDefinable.var (0 : Fin 3))
  have hy := hz.bounded_ex hN (TermDefinable.var (0 : Fin 2))
  have hx := hy.bounded_all (TermDefinable.const a)
  simpa [Fin.snoc] using hx

theorem modelsFirstOrderBSigma_of_proper_initial_elementary {r : ℕ}
    (hN : ModelsFirstOrderISigma r N) {e : M → N}
    (he : IsSigmaElementary r e)
    (hinit : ∀ (x : M) (y : N), y ≤ e x → ∃ z : M, e z = y)
    (c : N) (hc : ∀ x : M, e x < c) :
    ModelsFirstOrderBSigma (r + 1) M := by
  have hM : ModelsFirstOrderISigma r M :=
    modelsFirstOrderISigma_of_initial_elementary hN he hinit
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  intro p φ hφ v a htotal
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  have hrow (d : N) (hd : ∀ t : M, e t < d) :
      ∀ x < e a, ∃ y < d, ∃ z < d,
        FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc (e ∘ v) x) y) z) := by
    intro x hx
    obtain ⟨x', hx'⟩ := hinit a x hx.le
    have hxa : x' < a := (he.lt_iff x' a).mpr (hx' ▸ hx)
    obtain ⟨y, hy⟩ := htotal x' hxa
    obtain ⟨z, hz⟩ := (hθiff M hM0 (Fin.snoc (Fin.snoc v x') y)
      (emptySetAssignment M)).mp hy
    refine ⟨e y, hd y, e z, hd z, ?_⟩
    have ht := (he.pi hθ (Fin.snoc (Fin.snoc (Fin.snoc v x') y) z)).mp hz
    simpa only [Fin.comp_snoc, hx'] using ht
  have hP := bounded_witness_row_isPi hN θ hθ (e ∘ v) (e a)
  obtain ⟨b, hb, hleast⟩ := hP.exists_least hN ⟨c, hrow c hc⟩
  have hbin : ∃ b' : M, e b' = b := by
    by_contra hout
    have hlarge : ∀ t : M, e t < b := by
      intro t
      exact lt_of_not_ge (fun hle ↦ hout (hinit t b hle))
    have hpos : 0 < b := by simpa only [he.map_zero] using hlarge 0
    obtain ⟨q, hq⟩ := exists_add_of_le (show (1 : N) ≤ b by
      simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hpos)
    have hbq : b = q + 1 := hq.trans (add_comm 1 q)
    have hqout : ¬ ∃ q' : M, e q' = q := by
      rintro ⟨q', hq'⟩
      apply hout
      refine ⟨q' + 1, ?_⟩
      rw [he.map_add, he.map_one, hq', hbq]
    have hqlarge : ∀ t : M, e t < q := by
      intro t
      exact lt_of_not_ge (fun hle ↦ hqout (hinit t q hle))
    exact hleast q (hbq ▸ ExpArith.lt_add_one q) (hrow q hqlarge)
  obtain ⟨b', hb'⟩ := hbin
  refine ⟨b', fun x hx ↦ ?_⟩
  obtain ⟨y, hy, z, hz, hθN⟩ := hb (e x) ((he.lt_iff x a).mp hx)
  have hyb : y < e b' := by simpa only [hb', Matrix.cons_val_zero] using hy
  have hzb : z < e b' := by simpa only [hb', Matrix.cons_val_zero] using hz
  obtain ⟨y', hy'⟩ := hinit b' y hyb.le
  obtain ⟨z', hz'⟩ := hinit b' z hzb.le
  refine ⟨y', (he.lt_iff y' b').mpr (hy' ▸ hyb), ?_⟩
  apply (hθiff M hM0 (Fin.snoc (Fin.snoc v x) y') (emptySetAssignment M)).mpr
  refine ⟨z', (he.pi hθ (Fin.snoc (Fin.snoc (Fin.snoc v x) y') z')).mpr ?_⟩
  simpa only [Fin.comp_snoc, hy', hz'] using hθN

end Pigeonhole_Principle
