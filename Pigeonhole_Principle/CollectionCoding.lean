module

public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem ModelsFirstOrderBSigma.codedChoice {n p : ℕ}
    (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hI : ModelsFirstOrderISigma n M)
    (φ : FOFormula (p + 2)) (hφ : φ.IsSigma (n + 1))
    (v : Fin p → M) (a : M)
    (htotal : ∀ x < a, ∃ y : M, FOHolds φ (Fin.snoc (Fin.snoc v x) y)) :
    ∃ K c : M, c < exp2 (K * a) ∧
      ∀ x < a, FOHolds φ (Fin.snoc (Fin.snoc v x) (seqAt K c x)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairFold.{u} θ hθ
  have hpairTotal : ∀ x < a, ∃ q : M, FOHolds ψ (Fin.snoc (Fin.snoc v x) q) := by
    intro x hx
    obtain ⟨y, hy⟩ := htotal x hx
    obtain ⟨z, hz⟩ := (hθiff M hI0 (Fin.snoc (Fin.snoc v x) y)
      (emptySetAssignment M)).mp hy
    refine ⟨mPair y z, (hψiff M hI0 (Fin.snoc v x) (mPair y z)).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hz
  obtain ⟨D, hD⟩ := hB ψ (L2Formula.IsSigma.of_isPi hψ) v a hpairTotal
  have hR := PiDefinable.of_formula_params (p := p) (q := 2) ψ hψ v
  obtain ⟨t, _ht, htable⟩ := hR.exists_seq_code hI D a (fun x hx ↦ by
    obtain ⟨q, hq, hψq⟩ := hD x hx
    exact ⟨q, lt_trans hq (lt_exp2 D), by simpa only [append_two] using hψq⟩)
  have hf : Delta0Function (fun w : Fin 1 → M ↦ mUnpair1 (seqAt D t (w 0))) :=
    Delta0Function.unpairLeft hI0 (.seqEntry hI0 (.const D) (.const t) (.var 0))
  obtain ⟨c, hc, hentry⟩ := hf.exists_seq_code hI0 D a (fun x _hx ↦
    lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 D t x))
  refine ⟨D, c, hc, fun x hx ↦ ?_⟩
  rw [hentry x hx]
  apply (hθiff M hI0 _ (emptySetAssignment M)).mpr
  refine ⟨mUnpair2 (seqAt D t x), ?_⟩
  apply (hψiff M hI0 (Fin.snoc v x) (seqAt D t x)).mp
  simpa only [append_two] using htable x hx

theorem ModelsFirstOrderBSigma.codedMap {n p : ℕ}
    (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hI : ModelsFirstOrderISigma n M)
    (φ : FOFormula (p + 2)) (hφ : φ.IsSigma (n + 1))
    (v : Fin p → M) (a : M)
    (htotal : ∀ x < a, ∃! y : M, FOHolds φ (Fin.snoc (Fin.snoc v x) y)) :
    ∃ K c : M, c < exp2 (K * a) ∧ ∀ x < a, ∀ y : M,
      FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ seqAt K c x = y := by
  obtain ⟨K, c, hc, hrow⟩ := hB.codedChoice hI φ hφ v a
    (fun x hx ↦ (htotal x hx).exists)
  refine ⟨K, c, hc, fun x hx y ↦ ?_⟩
  constructor
  · intro hy
    exact (htotal x hx).unique (hrow x hx) hy
  · intro hy
    rw [← hy]
    exact hrow x hx

namespace SigmaDefinable

theorem codedChoice_of_collection {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : SigmaDefinable (n + 1) R)
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (a : M) (htotal : ∀ x < a, ∃ y : M, R ![x, y]) :
    ∃ K c : M, c < exp2 (K * a) ∧ ∀ x < a, R ![x, seqAt K c x] := by
  obtain ⟨p, v, φ, hφ, hsem⟩ := hR
  have hev (x y : M) : FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ R ![x, y] := by
    simpa only [append_two] using hsem ![x, y]
  obtain ⟨K, c, hc, hrow⟩ := hB.codedChoice hI φ hφ v a (fun x hx ↦ by
    obtain ⟨y, hy⟩ := htotal x hx
    exact ⟨y, (hev x y).mpr hy⟩)
  exact ⟨K, c, hc, fun x hx ↦ (hev x _).mp (hrow x hx)⟩

end SigmaDefinable

end Pigeonhole_Principle
