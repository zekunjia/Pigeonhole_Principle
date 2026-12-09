module

public import Pigeonhole_Principle.UniformRankGraph
public import Pigeonhole_Principle.UniformSigmaSubstitution
public import Pigeonhole_Principle.UniformBoundedVectors
public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

private theorem exists_copy_witness_formula {p n : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (q z : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v q) z) ↔
          FOHolds ρ (Fin.snoc (Fin.snoc v (mUnpair1 q)) z) := by
  let F : Fin (p + 2) → UniformBoundedFunction.{u} (p + 2) :=
    Fin.snoc (Fin.snoc (fun j : Fin p ↦ UniformBoundedFunction.var j.castSucc.castSucc)
      (.unpairLeft (.var (Fin.last p).castSucc))) (.var (Fin.last (p + 1)))
  obtain ⟨ψ, hψ, correct⟩ := exists_uniform_pi_function_comp.{u} ρ hρ F
  refine ⟨ψ, hψ, fun M _ hI0 v q z ↦ ?_⟩
  simpa only [F, UniformBoundedFunction.eval_snoc, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_var, Fin.snoc_last, Fin.snoc_castSucc] using
    correct M hI0 (Fin.snoc (Fin.snoc v q) z)

private theorem exists_enumerated_rank_formula {p n : ℕ}
    (rank : FOFormula ((p + 2) + 2)) (hrank : rank.IsSigma n) :
    ∃ θ : FOFormula ((p + 3) + 2), θ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (B A e i y : M),
        FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) e) i) y) ↔
          FOHolds rank (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) (seqAt B e i)) y) := by
  let F : Fin ((p + 2) + 2) → UniformBoundedFunction.{u} ((p + 3) + 2) :=
    Fin.snoc (Fin.snoc
      (fun j : Fin (p + 2) ↦ UniformBoundedFunction.var j.castSucc.castSucc.castSucc)
      (.seq (.var (Fin.last p).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last (p + 2)).castSucc.castSucc) (.var (Fin.last (p + 3)).castSucc)))
      (.var (Fin.last (p + 4)))
  obtain ⟨θ, hθ, correct⟩ := exists_uniform_sigma_function_comp.{u} rank hrank F
  refine ⟨θ, hθ, fun M _ hI0 v B A e i y ↦ ?_⟩
  simpa only [F, UniformBoundedFunction.eval_snoc, UniformBoundedFunction.eval_seq,
    UniformBoundedFunction.eval_var, Fin.snoc_castSucc, Fin.snoc_last] using
    correct M hI0 (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) e) i) y)

theorem exists_uniform_weight_injection {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ θ : FOFormula ((p + 3) + 2), θ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (B A : M) (hA : A < exp2 B),
        let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, B, A, hA⟩
        S.Total → ∀ μ : CodedWeight B A, 0 < μ.norm →
          (∀ W E : M, S.IsWeightedRemaining μ W E →
            μ.norm ≤ 2 * cardMask μ.copyBound E) →
          let h := divM μ.norm 2
          0 < h ∧ ∃ params : Fin (p + 3) → M, FormulaInjection θ params (2 * h) h := by
  obtain ⟨ψ, hψ, copyRel⟩ := exists_copy_witness_formula.{u} ρ hρ
  obtain ⟨rank, hrank, rankSpec⟩ := exists_uniform_rank_graph.{u} ψ hψ
  obtain ⟨θ, hθ, indexSpec⟩ := exists_enumerated_rank_formula.{u} rank hrank
  refine ⟨θ, hθ, ?_⟩
  intro M _ hI v B A hA S hTotal μ hpos hfail
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let T : WitnessSystem (n + 1) M := ⟨p, ψ, hψ, v, μ.copyBound, μ.copies, μ.copies_lt⟩
  have rel (q z : M) : T.Rel q z ↔ S.Rel (mUnpair1 q) z := copyRel M hI0 v q z
  have total : ∀ q < T.bound, bitM T.code q = 1 → ∃ z, T.Rel q z := by
    intro q hq hbit
    obtain ⟨z, hz⟩ := hTotal _ (μ.mem_owner hq hbit)
    exact ⟨z, (rel q z).mpr hz⟩
  have notHalf : ¬ T.UnitHalf := by
    rintro ⟨W, E, hE, small⟩
    have rem : S.IsWeightedRemaining μ W E := by
      refine ⟨hE.1, fun q hq ↦ ?_⟩
      simpa only [rel] using hE.2 q hq
    exact not_lt_of_ge (hfail W E rem) small
  let h := divM μ.norm 2
  have stages (W : M) : ∃ D : M, (∀ q < T.bound, bitM D q = 1 ↔
      bitM T.code q = 1 ∧ ∃ z < W, T.Rel q z) ∧ cardMask T.bound D ≤ h := by
    obtain ⟨D, hD⟩ := T.stage_exists hI W
    obtain ⟨E, hE⟩ := T.remaining_exists hI W
    exact ⟨D, hD.2, T.stage_bound_of_not_unitHalf hI0 notHalf hD hE⟩
  refine ⟨stage_bound_pos_of_nonempty hI T.pi_relation total stages hpos, ?_⟩
  obtain ⟨e, _, entry, _⟩ := exists_coded_enumeration hI0 T.bound T.code (2 * h)
    (two_mul_divM_two_le hI0 μ.norm)
  let params : Fin (p + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v T.bound) T.code) e
  let f (i : M) := witnessRank hI T.pi_relation T.bound T.code total (seqAt T.bound e i)
  have graph (i y : M) (hi : i < 2 * h) :
      FOHolds θ (Fin.snoc (Fin.snoc params i) y) ↔ y = f i := by
    apply (indexSpec M hI0 v T.bound T.code e i y).trans
    apply (rankSpec M hI v T.bound T.code (seqAt T.bound e i) y T.code_lt total).trans
    change WitnessRankRelation T.Rel T.bound T.code (seqAt T.bound e i) y ↔ y = f i
    rw [witnessRankRelation_iff hI T.pi_relation total]
    exact ⟨fun hh ↦ hh.2.2, fun hy ↦ ⟨(entry i hi).1, (entry i hi).2.1, hy⟩⟩
  refine ⟨params, ?_, ?_⟩
  · intro i hi
    exact ⟨f i, witnessRank_lt_of_stage_bound hI T.pi_relation total stages
      (entry i hi).1 (entry i hi).2.1, (graph i _ hi).mpr rfl⟩
  · intro i hi j hj y _ y' _ hiy hjy
    have hiy' := (graph i y hi).mp hiy
    have hjy' := (graph j y' hj).mp hjy
    constructor
    · rintro rfl
      exact hiy'.trans hjy'.symm
    · intro heq
      have same := witnessRank_injective hI T.pi_relation total
        ⟨(entry i hi).1, (entry i hi).2.1⟩ ⟨(entry j hj).1, (entry j hj).2.1⟩
        (hiy'.symm.trans (heq.trans hjy'))
      calc
        i = cardMask (seqAt T.bound e i) T.code := (entry i hi).2.2.symm
        _ = cardMask (seqAt T.bound e j) T.code := congrArg (fun t ↦ cardMask t T.code) same
        _ = j := (entry j hj).2.2

/-- Fix a Πₙ witness formula at a positive induction level n. If every bound leaves at least
half the positive weight V unwitnessed in a total system, then h = ⌊V/2⌋ ≥ 1 and one Σₙ₊₁
formula depending only on the witness formula defines an injection [0, 2h) → [0, h) with
suitable parameters. -/
theorem exists_uniform_injection_of_half_concentration_failure {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ θ : FOFormula ((p + 3) + 2), θ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (B A : M) (hA : A < exp2 B),
        let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, B, A, hA⟩
        S.Total → ∀ K c : M, c < exp2 (K * B) →
          ∀ L d : M, CodedRowSum B A K c L d → 0 < seqAt L d B →
          (∀ W H J e : M, S.IsRemaining W H → CodedRowSum B H K c J e →
            seqAt L d B ≤ 2 * seqAt J e B) →
          let h := divM (seqAt L d B) 2
          0 < h ∧ ∃ params : Fin (p + 3) → M, FormulaInjection θ params (2 * h) h := by
  obtain ⟨θ, hθ, works⟩ := exists_uniform_weight_injection.{u} ρ hρ
  refine ⟨θ, hθ, ?_⟩
  intro M _ hI v B A hA S hTotal K c hc L d hd hpos failed
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let μ := CodedWeight.ofRow hI0 B A K c hc
  have norm := μ.sum_trace_endpoint hI0 (show μ.IsSumTrace L d from hd)
  rw [norm] at hpos ⊢
  apply works M hI v B A hA hTotal μ hpos
  intro W E hE
  obtain ⟨H, J, e, hH, hsum, endpoint⟩ := S.exists_remaining_sum_trace hI μ hE
  have bound := failed W H J e hH hsum
  rwa [norm, endpoint] at bound

end Pigeonhole_Principle
