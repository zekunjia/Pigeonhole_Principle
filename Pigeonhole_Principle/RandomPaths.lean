module

public import Pigeonhole_Principle.DensePaths
public import Pigeonhole_Principle.UniversalCapturedPrefixes
public import Pigeonhole_Principle.OneRandomExpansion
public import Pigeonhole_Principle.RandomnessTestEquivalence

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M]

def captured (Z : Set M) (s : M) : Prop := ∃ σ w : M, Prefix σ s ∧ w < length s ∧
  Cert (Certificate.universalIndex.eval Fin.elim0) Z 1 σ w

def safeTree (Z : Set M) (s : M) : Prop := Valid s ∧ ¬ captured Z s

theorem safe_tree (Z : Set M) : IsTree (safeTree Z) := by
  intro s h
  refine ⟨h.1,fun t p ↦ ⟨p.1,?_⟩⟩
  rintro ⟨σ,w,hp,hw,hc⟩
  exact h.2 ⟨σ,w,hp.trans p,hw.trans_le p.2.2.1,hc⟩

theorem safe_sigma (Z : Set M) (hi : ModelsOracleISigma 1 M Z) :
    OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ safeTree Z (v 0)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  let e : M := Certificate.universalIndex.eval Fin.elim0
  let f : Fin 4 → (Fin 3 → M) → M := ![fun _ ↦ e, fun _ ↦ 1, fun v ↦ v 1, fun v ↦ v 2]
  have hf (j : Fin 4) : Delta0Function (f j) := by
    fin_cases j
    · exact .const e
    · exact .const 1
    · exact .var 1
    · exact .var 2
  have pref : Delta0Definable (fun v : Fin 3 → M ↦ Prefix (v 1) (v 0)) :=
    (prefix_definable h0).reindex ![1,0]
  have limit : Delta0Definable (fun v : Fin 3 → M ↦ v 2 < length (v 0)) :=
    (Delta0Function.var 2).lt (.unpairLeft h0 (.var 0))
  have test := ((cert_pi1 h0 Z).comp f hf).and_delta0 (.of_delta0 (pref.and limit))
  have cut := OraclePiDefinable.bounded_ex (OraclePiDefinable.bounded_ex test hi ((TermDefinable.var 0).add (.const 1))) hi
    ((TermDefinable.var 0).add (.const 1))
  have cap : OraclePiDefinable 1 Z (fun v : Fin 1 → M ↦ captured Z (v 0)) := by
    apply cut.congr
    intro v
    constructor
    · rintro ⟨σ,_,w,_,hc,hp,hw⟩
      exact ⟨σ,w,hp,hw,hc⟩
    · rintro ⟨σ,w,hp,hw,hc⟩
      exact ⟨σ,(hp.code_le h0).trans_lt (ExpArith.lt_add_one _),w,
        (hw.trans_le (mUnpair1_le h0 _)).trans (ExpArith.lt_add_one _),hc,hp,hw⟩
  exact (cap.not.and_delta0 (.of_delta0 (valid_definable h0))).congr (fun _ ↦ and_comm)

theorem safe_level {Z : Set M} (hi : ModelsOracleISigma 1 M Z) (l : M) :
    ∃ A, IsLevelMask (safeTree Z) l A ∧ exp2 l ≤ 2*cardMask (exp2 l) A := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  obtain ⟨C,_,hc,bound⟩ := Certificate.exists_universalCaptureMask_and_bound hi 1 l l
  obtain ⟨F,_,hf,full⟩ := exists_full_mask h0 (exp2 l)
  obtain ⟨A,ha⟩ := exists_maskDifference h0 (exp2 l) F C
  have part := ha.card h0 (fun i hi _ ↦ full i hi)
  rw [hf] at part
  refine ⟨A,⟨ha.1,?_⟩,?_⟩
  · intro i hi'
    rw [ha.2 i hi', and_iff_right (full i hi')]
    change (bitM C i ≠ 1) ↔ Valid (mk l i) ∧ ¬ captured Z (mk l i)
    rw [and_iff_right (valid_mk h0 hi')]
    exact not_congr ((hc i hi').trans (by simp [captured,Certificate.Captured,length_mk h0]))
  · have two : exp2 (1:M) = 2 := by simp
    rw [two,two_mul] at bound
    have le := le_of_add_le_add_left (bound.trans_eq part.symm)
    exact part.symm.trans_le (by simpa [two_mul] using add_le_add_left le (cardMask (exp2 l) A))

theorem random_of_path {Z Y : Set M} (hi : ModelsOracleISigma 1 M Z) (p : IsPath (safeTree Z) Y) :
    Rand Y Z := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  apply (rand_iff_avoidUniversal Z hi Y).mpr
  refine ⟨1,?_⟩
  rintro ⟨σ,w,hσ,hcert⟩
  obtain ⟨s,hs,hmem⟩ := p.1 (max (length σ) w + 1)
  have hl : length σ < length s := hs ▸ (le_max_left ..).trans_lt (ExpArith.lt_add_one _)
  have hw : w < length s := hs ▸ (le_max_right ..).trans_lt (ExpArith.lt_add_one _)
  apply (p.2 s hmem).2
  refine ⟨σ,w,?_,hw,hcert⟩
  exact (hσ.comparable h0 hmem).resolve_right (fun h ↦ (not_le_of_gt hl h.2.2.1))

/-- Every relatively Δ⁰₂ binary tree with a coded subset covering at least half of each level
has a path in the model. -/
def ModelsHalfWWKL (M : Type u) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ Z ∈ S, ∀ T : M → Prop,
    OracleSigmaDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)) →
    OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)) → IsTree T →
    (∀ l, ∃ A < exp2 (exp2 l), (∀ i < exp2 l, bitM A i = 1 → T (mk l i)) ∧
      exp2 l ≤ 2*cardMask (exp2 l) A) → ∃ Y ∈ S, IsPath T Y

theorem halfWWKL_implies_RAN {S : Set (Set M)} (rca : ModelsRCA0 M S)
    (wwkl : ModelsHalfWWKL M S) : ModelsRAN M S := by
  apply (modelsRAN_iff_certificateRAN rca).mpr
  intro Z hZ
  have hi : ModelsOracleISigma 1 M Z := oracleISigma_of_rca0 rca hZ
  obtain ⟨p,v,φ,hφ,he⟩ := safe_sigma Z hi
  have hs : OracleSigmaDefinable 2 Z (fun v : Fin 1 → M ↦ safeTree Z (v 0)) :=
    ⟨p,v,φ,isSigma_mono (by decide : 1 ≤ 2) hφ,he⟩
  have hp : OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ safeTree Z (v 0)) :=
    ⟨p,v,φ,L2Formula.IsPi.of_isSigma hφ,he⟩
  obtain ⟨Y,hY,path⟩ := wwkl Z hZ _ hs hp (safe_tree Z) (fun l ↦ by
    obtain ⟨A,ha,h⟩ := safe_level hi l
    exact ⟨A,ha.1,fun i h ↦ (ha.2 i h).mp,h⟩)
  exact ⟨Y,hY,random_of_path hi path⟩

end Pigeonhole_Principle.HalfMeasureTrees
