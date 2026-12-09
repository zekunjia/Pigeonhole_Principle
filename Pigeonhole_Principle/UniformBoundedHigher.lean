module

public import Pigeonhole_Principle.UniformBoundedPredicates
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_uniform_pi_boundedAlls {n m r : ℕ}
    (B : L2Term m) (φ : FOFormula (m + r)) (hφ : φ.IsPi n) :
    ∃ ψ : FOFormula m, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M),
        FOHolds ψ v ↔ ∀ w : Fin r → M,
          (∀ i, w i < B.eval v) → FOHolds φ (Fin.append v w) := by
  induction r with
  | zero =>
    refine ⟨φ, hφ, fun M _ v ↦ ?_⟩
    have henv (w : Fin 0 → M) : Fin.append v w = v := by ext i; exact Fin.append_left v w i
    exact ⟨fun h w _ ↦ by rwa [henv], fun h ↦ by
      simpa only [henv] using h Fin.elim0 (fun i ↦ i.elim0)⟩
  | succ r ih =>
    obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_isPi_boundedAll_lt.{u}
      (B.rename (Fin.castAdd r)) hφ
    obtain ⟨ψ, hψ, hψiff⟩ := ih χ hχ
    refine ⟨ψ, hψ, fun M _ v ↦ ?_⟩
    rw [hψiff M v]
    have hv (w : Fin r → M) : Fin.append v w ∘ Fin.castAdd r = v := by ext i; simp
    have hc (w : Fin r → M) : FOHolds χ (Fin.append v w) ↔
        ∀ x < B.eval v, FOHolds φ (Fin.snoc (Fin.append v w) x) := by
      simpa only [FOHolds, L2Term.eval_rename, hv] using
        hχiff M (Fin.append v w) (emptySetAssignment M)
    simp_rw [hc]
    constructor
    · intro h w hw
      have hh := h (Fin.init w) (fun i ↦ hw i.castSucc) (w (Fin.last r)) (hw _)
      simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hh
    · intro h w hw x hx
      have hbound : ∀ i : Fin (r + 1), (Fin.snoc w x : Fin (r + 1) → M) i < B.eval v := by
        intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hx
        · exact hw _
      simpa only [Fin.append_snoc] using h (Fin.snoc w x) hbound

theorem exists_uniform_pi_function_comp {n r p : ℕ}
    (φ : FOFormula r) (hφ : φ.IsPi n)
    (F : Fin r → UniformBoundedFunction.{u} p) :
    ∃ ψ : FOFormula p, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin p → M),
        FOHolds ψ v ↔ FOHolds φ (fun i ↦ (F i).eval v) := by
  let B : L2Term p := UniformBounded.termSum (fun i ↦ (F i).bound)
  let ρ (i : Fin r) : Fin (p + 1) → Fin (p + r) :=
    Fin.snoc (fun j ↦ Fin.castAdd r j) (Fin.natAdd p i)
  let guard : FOFormula (p + r) :=
    UniformBounded.conjoin (fun i ↦ (F i).graph.renameVars (ρ i))
  have hguard : guard.IsSigma0 := UniformBounded.conjoin_isSigma0 _
    (fun i ↦ (F i).graph_delta0.renameVars _)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0.{u}
    (hφ.renameVars (Fin.natAdd p)) guard hguard
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_pi_boundedAlls.{u} B χ hχ
  refine ⟨ψ, hψ, fun M _ hI0 v ↦ ?_⟩
  rw [hψiff M v]
  have henv (w : Fin r → M) (i : Fin r) :
      Fin.append v w ∘ ρ i = Fin.snoc v (w i) := by
    ext j
    cases j using Fin.lastCases <;> simp [ρ]
  have hguardiff (w : Fin r → M) : FOHolds guard (Fin.append v w) ↔
      ∀ i, (F i).eval v = w i := by
    change FOHolds (UniformBounded.conjoin _) _ ↔ _
    rw [UniformBounded.holds_conjoin]
    refine forall_congr' fun i ↦ ?_
    simp only [FOHolds, L2Formula.holds_renameVars, henv]
    exact (F i).graph_iff hI0 v (w i)
  have hφenv (w : Fin r → M) : Fin.append v w ∘ Fin.natAdd p = w := by ext i; simp
  have hc (w : Fin r → M) : FOHolds χ (Fin.append v w) ↔
      (∀ i, (F i).eval v = w i) → FOHolds φ w := by
    have hh := hχiff M (Fin.append v w) (emptySetAssignment M)
    change FOHolds χ _ ↔ FOHolds guard _ → FOHolds (φ.renameVars (Fin.natAdd p)) _ at hh
    rw [hguardiff] at hh
    simpa only [FOHolds, L2Formula.holds_renameVars, hφenv] using hh
  simp_rw [hc]
  have hbound : ∀ i, (F i).eval v < B.eval v := by
    intro i
    change (F i).eval v < (UniformBounded.termSum (fun j ↦ (F j).bound)).eval v
    rw [UniformBounded.eval_termSum]
    exact lt_of_lt_of_le ((F i).lt_bound hI0 v)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ (F j).bound.eval v))
        (Finset.mem_univ i))
  constructor
  · exact fun h ↦ h (fun i ↦ (F i).eval v) hbound (fun _ ↦ rfl)
  · intro h w _hw hgraph
    have heq : (fun i ↦ (F i).eval v) = w := funext hgraph
    rwa [← heq]

end Pigeonhole_Principle
