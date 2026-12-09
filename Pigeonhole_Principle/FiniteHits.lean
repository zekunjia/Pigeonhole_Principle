module

public import Pigeonhole_Principle.RandomnessTestAvoidanceTree
public import Pigeonhole_Principle.PackedCounterexamples

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness

universe u
variable {M : Type u} [ExpArith M] {Z : Set M}

private theorem decision_at_good {p : ℕ} {θ : OracleFormula (p+2)}
    (h0 : ModelsISigma 0 M ∅) (hθ : θ.IsSigma0) (v : Fin p → M)
    {Y : Set M} (am : Amenable Y) {i e ρ : M} (hp : PrefixSet ρ Y)
    (good : GoodLevel (OpenApproxTree hθ v Z e) (i+e+2) (length ρ))
    (avoid : ∀ σ w : M, PrefixSet σ Y → ¬ TreeEscapeRequest (OpenApproxTree hθ v Z) i σ w) :
    BoundedOracleOpenApprox hθ v Z e ρ ↔
      ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc v e) w) (OracleSetJoin Z Y) := by
  refine ⟨fun h ↦ h.sound h0 hp,fun h ↦ ?_⟩
  obtain ⟨σ,hσ,d⟩ := boundedOracleOpenApprox_complete h0 hθ v Z Y am e h
  rcases hσ.comparable h0 hp with lt | gt
  · exact d.mono h0 lt
  by_contra hn
  apply avoid σ (mPair e (length ρ)) hσ
  simp only [TreeEscapeRequest,mUnpair1_mPair h0,mUnpair2_mPair h0]
  refine ⟨⟨hσ.1,gt.2.2.1,?_,fun ht ↦ ht.2 d⟩,good⟩
  rw [((prefix_iff_restrict h0).mp gt).2.2]
  exact ⟨hp.1,hn⟩

private def hit {p : ℕ} {θ : OracleFormula (p+2)} (hθ : θ.IsSigma0) (v : Fin p → M)
    (Z : Set M) (i σ x : M) : Prop :=
  ∃ t u ρ : M, t < length σ ∧ u < length σ ∧ Prefix ρ σ ∧
    GoodLevel (OpenApproxTree hθ v Z (tripleKey x t u)) (i+tripleKey x t u+2) (length ρ) ∧
    ¬ BoundedOracleOpenApprox hθ v Z (tripleKey x t u) ρ

private theorem hit_pi {p : ℕ} {θ : OracleFormula (p+2)} (hθ : θ.IsSigma0) (v : Fin p → M)
    (hi : ModelsOracleISigma 1 M Z) (i : M) :
    OraclePiDefinable 1 Z (fun w : Fin 2 → M ↦ hit hθ v Z i (w 0) (w 1)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  let e : (Fin 5 → M) → M := fun w ↦ tripleKey (w 1) (w 2) (w 3)
  have de : Delta0Function e := .pair h0 (.pair h0 (.var 1) (.var 2)) (.var 3)
  have gl := goodLevel_pi1 h0 (openApproxTree_definable h0 hθ v Z)
  have dg : OraclePiDefinable 1 Z (fun w : Fin 5 → M ↦
      GoodLevel (OpenApproxTree hθ v Z (e w)) (i+e w+2) (length (w 4))) :=
    gl.comp ![e,fun w ↦ i+e w+2, fun w ↦ length (w 4)] (by
      intro j; fin_cases j
      · exact de
      · exact ((Delta0Function.const i).add de).add (.const 2)
      · exact .unpairLeft h0 (.var 4))
  have op : OracleDelta0Definable Z (fun w : Fin 5 → M ↦ BoundedOracleOpenApprox hθ v Z (e w) (w 4)) :=
    (boundedOracleOpenApprox_definable h0 hθ v Z).comp ![e,fun w ↦ w 4] (by
      intro j; fin_cases j
      · exact de
      · exact .var 4)
  have dpre : Delta0Definable (fun w : Fin 5 → M ↦ Prefix (w 4) (w 0)) :=
    (prefix_definable h0).reindex ![4,0]
  have lens : Delta0Function (fun w : Fin 5 → M ↦ length (w 0)) := .unpairLeft h0 (.var 0)
  have dt := (Delta0Function.var 2).lt lens
  have du := (Delta0Function.var 3).lt lens
  have chk := (dg.and_delta0 op.not).and_delta0 (.of_delta0 (dt.and (du.and dpre)))
  have d := OraclePiDefinable.bounded_ex (OraclePiDefinable.bounded_ex
    (OraclePiDefinable.bounded_ex chk hi ((TermDefinable.var 0).add (.const 1)))
    hi ((TermDefinable.var 0).add (.const 1))) hi ((TermDefinable.var 0).add (.const 1))
  apply d.congr
  intro w
  change (∃ t < w 0+1, ∃ u < w 0+1, ∃ ρ < w 0+1,
    (_ ∧ _) ∧ t < length (w 0) ∧ u < length (w 0) ∧ Prefix ρ (w 0)) ↔ _
  constructor
  · rintro ⟨t,_,u,_,ρ,_,⟨good,opn⟩,ht,hu,pr⟩
    exact ⟨t,u,ρ,ht,hu,pr,good,opn⟩
  · rintro ⟨t,u,ρ,ht,hu,pr,good,opn⟩
    have ub := (mUnpair1_le h0 (w 0)).trans_lt (ExpArith.lt_add_one _)
    exact ⟨t,ht.trans ub,u,hu.trans ub,ρ,(pr.code_le h0).trans_lt (ExpArith.lt_add_one _),
      ⟨good,opn⟩,ht,hu,pr⟩

theorem exists_finite_hits (hi : ModelsOracleISigma 1 M Z) (k : M) {p : ℕ}
    (φ : OracleFormula (p+2)) (hφ : φ.IsSigma 2) (v : Fin p → M) :
    ∃ H : M → M → Prop,
      OraclePiDefinable 1 Z (fun w : Fin 2 → M ↦ H (w 0) (w 1)) ∧
      (∀ {s t x}, Prefix s t → H s x → H t x) ∧
      ∀ {Y : Set M}, Amenable Y → ¬ Component (Certificate.universalIndex.eval Fin.elim0) Z k Y →
        ∀ x : M, (∀ s : M, PrefixSet s Y → H s x → ∃ t < length s,
          OracleHolds φ (Fin.snoc (Fin.snoc v x) t) (OracleSetJoin Z Y)) ∧
        ((∃ t : M, OracleHolds φ (Fin.snoc (Fin.snoc v x) t) (OracleSetJoin Z Y)) →
          ∃ s : M, PrefixSet s Y ∧ H s x) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  obtain ⟨θ,hθ,ht⟩ := exists_packed_counterexample h0 φ hφ
  obtain ⟨q,hq,hcert⟩ := exists_treeEscapeTest hi (openApproxTree_definable h0 hθ v Z)
    (openApproxTree_isTree h0 hθ v Z)
  let i := k+q+2
  refine ⟨hit hθ v Z i,hit_pi hθ v hi i,?_,?_⟩
  · rintro s t x pr ⟨y,u,ρ,hy,hu,hp,hg,hn⟩
    exact ⟨y,u,ρ,hy.trans_le pr.2.2.1,hu.trans_le pr.2.2.1,hp.trans pr,hg,hn⟩
  intro Y am hY x
  have avoid (σ w : M) (hp : PrefixSet σ Y) (r : TreeEscapeRequest (OpenApproxTree hθ v Z) i σ w) :
      False := hY (Certificate.Test.component_subset_universal Z hi hq _ ⟨σ,w,hp,(hcert _ _ _).mpr r⟩)
  constructor
  · rintro s hs ⟨y,u,ρ,hy,_,hp,hg,hn⟩
    exact ⟨y,hy,(ht _ _ _ _).mpr ⟨u,fun hw ↦ hn ((decision_at_good h0 hθ v am
      (hs.of_prefix hp) hg avoid).mpr hw)⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨u,hn⟩ := (ht _ _ _ _).mp hy
    let e := tripleKey x y u
    obtain ⟨L,hL⟩ := exists_common_good_levels hi (openApproxTree_definable h0 hθ v Z)
      (openApproxTree_isTree h0 hθ v Z) i (e+1)
    obtain ⟨ρ,hρ,pr⟩ := am L
    obtain ⟨s,hlen,ps⟩ := am (max L (max y u)+1)
    have larger : L < length s := hlen ▸ (le_max_left ..).trans_lt (ExpArith.lt_add_one _)
    have hp := (pr.comparable h0 ps).resolve_right (fun h ↦ (not_le_of_gt larger) (hρ ▸ h.2.2.1))
    have big : max y u < length s := hlen ▸ (le_max_right ..).trans_lt (ExpArith.lt_add_one _)
    exact ⟨s,ps,y,u,ρ,(le_max_left ..).trans_lt big,(le_max_right ..).trans_lt big,hp,
      hρ ▸ hL e (ExpArith.lt_add_one _),fun c ↦ hn (c.sound h0 pr)⟩

end Pigeonhole_Principle.HalfMeasureTrees
