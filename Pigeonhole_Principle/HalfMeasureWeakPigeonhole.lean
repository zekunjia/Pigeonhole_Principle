module

public import Pigeonhole_Principle.DyadicInjection
public import Pigeonhole_Principle.RandomPaths
public import Pigeonhole_Principle.BinaryCylinderLifts

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
universe u
variable {M : Type u} [ExpArith M]

private def waiting (S : WitnessSystem 1 M) (k s : M) : Prop :=
  Valid s ∧ (k ≤ length s → ¬ ∃ z < length s, S.Rel (value (restrict s k)) z)

private theorem waiting_tree (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem 1 M) (k : M) :
    IsTree (waiting S k) := by
  intro t ht
  refine ⟨ht.1,fun s p ↦ ⟨p.1,?_⟩⟩
  rintro hk ⟨z,hz,hr⟩
  have hk' := hk.trans p.2.2.1
  have p' := (restrict_prefix hI0 p.1 hk).trans p
  have eq := (prefix_iff_restrict hI0).mp p'
  rw [length_restrict hI0] at eq
  exact ht.2 hk' ⟨z,hz.trans_le p.2.2.1,by rwa [eq.2.2]⟩

private theorem waiting_sigma (hI : ModelsFirstOrderISigma 1 M) (S : WitnessSystem 1 M) (k : M) :
    SigmaDefinable 1 (fun v : Fin 1 → M ↦ waiting S k (v 0)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let f : Fin 2 → (Fin 2 → M) → M := ![fun w ↦ value (restrict (w 0) k),fun w ↦ w 1]
  have df (i : Fin 2) : Delta0Function (f i) := by
    fin_cases i
    · have d := Delta0Function.quotient hI0 (Delta0Function.unpairRight hI0 (.var (0 : Fin 2)))
        (((Delta0Function.unpairLeft hI0 (.var 0)).subM (.const k)).exp2)
      exact d.congr (fun w ↦ (value_mk hI0 _ _).symm)
    · exact .var 1
  have guard : Delta0Definable (fun v : Fin 2 → M ↦ v 1 < length (v 0) ∧ k ≤ length (v 0)) :=
    ((Delta0Function.var 1).lt (.unpairLeft hI0 (.var 0))).and
      ((Delta0Function.const k).le (.unpairLeft hI0 (.var 0)))
  have bounded := PiDefinable.bounded_ex ((S.pi_relation.comp f df).and_delta0 guard) hI
    ((TermDefinable.var 0).add (.const 1))
  refine (bounded.not.and_delta0 (valid_definable hI0)).congr (fun w ↦ ?_)
  change ((¬ ∃ z < w 0+1, S.Rel (value (restrict (w 0) k)) z ∧ z < length (w 0) ∧ k ≤ length (w 0)) ∧ Valid (w 0)) ↔ _
  constructor
  · rintro ⟨no,ok⟩
    refine ⟨ok,fun hk ⟨z,hz,hr⟩ ↦ no ⟨z,?_,hr,hz,hk⟩⟩
    exact (hz.trans_le (mUnpair1_le hI0 _)).trans (ExpArith.lt_add_one _)
  · rintro ⟨ok,no⟩
    exact ⟨fun ⟨z,_,hr,hz,hk⟩ ↦ no hk ⟨z,hz,hr⟩,ok⟩

private theorem waiting_level (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem 1 M) (k l : M)
    (levels : ∀ W, ∃ E, S.IsRemaining W E ∧ exp2 k ≤ 2*cardMask (exp2 k) E)
    (bound : S.bound = exp2 k) :
    ∃ A < exp2 (exp2 l), (∀ i < exp2 l, bitM A i = 1 → waiting S k (mk l i)) ∧
      exp2 l ≤ 2*cardMask (exp2 l) A := by
  by_cases hl : k ≤ l
  · obtain ⟨E,hE,many⟩ := levels l
    obtain ⟨A,ha⟩ := exists_levelLiftMask hI0 k E l
    refine ⟨A,ha.1,?_,?_⟩
    · intro i hi hit
      obtain ⟨v,hv,he,p⟩ := (ha.2 i hi).mp hit
      refine ⟨valid_mk hI0 hi,fun _ ↦ ?_⟩
      have eq := (prefix_iff_restrict hI0).mp p
      rw [length_mk hI0] at eq
      rw [eq.2.2,value_mk hI0,length_mk hI0]
      exact ((hE.2 v (bound.symm ▸ hv)).mp he).2
    · rw [levelLift_card hI0 hl ha]
      calc exp2 l = exp2 (subM l k) * exp2 k := by rw [← exp2_add,subM_add_cancel hl]
           _ ≤ exp2 (subM l k) * (2 * cardMask (exp2 k) E) := mul_le_mul_of_nonneg_left many zero_le
           _ = _ := by ring
  · obtain ⟨F,hF,card,_⟩ := exists_full_mask hI0 (exp2 l)
    refine ⟨F,hF,fun i hi _ ↦ ⟨valid_mk hI0 hi,?_⟩,?_⟩
    · rw [length_mk hI0]
      exact fun contra ↦ (hl contra).elim
    · rw [card,two_mul]; exact le_self_add

private theorem waiting_no_path (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem 1 M) (k : M)
    (total : ∀ i < exp2 k, ∃ z, S.Rel i z) (Y : Set M) : ¬ IsPath (waiting S k) Y := by
  intro path
  obtain ⟨s,hs,sy⟩ := path.1 k
  obtain ⟨z,hz⟩ := total (value s) (hs ▸ sy.1)
  obtain ⟨t,ht,ty'⟩ := path.1 (max k z + 1)
  have hk : k < length t := ht ▸ (le_max_left ..).trans_lt (ExpArith.lt_add_one _)
  have hzt : z < length t := ht ▸ (le_max_right ..).trans_lt (ExpArith.lt_add_one _)
  have p := (sy.comparable hI0 ty').resolve_right (fun h ↦ (not_le_of_gt hk) (h.2.2.1.trans_eq hs))
  have eq := (prefix_iff_restrict hI0).mp p
  rw [hs] at eq
  exact (path.2 t ty').2 hk.le ⟨z,hzt,by rwa [eq.2.2]⟩

theorem halfWWKL_implies_WPHP {𝒮 : Set (Set M)} (rca : ModelsRCA0 M 𝒮)
    (wwkl : ModelsHalfWWKL M 𝒮) : ModelsWPHP 2 M := by
  have hempty : (∅ : Set M) ∈ 𝒮 := ModelsDelta1CA.empty_mem rca.1.2
  have hI : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder (oracleISigma_of_rca0 rca hempty)
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro p φ hφ v c hc hinj
  obtain ⟨k,b,q,θ,u,hθ,slack,inj⟩ := exists_dyadic_injection hI0 φ hφ v hc hinj
  let S := UniformInjection.system θ hθ hI0 u (exp2 k) b
  have full : cardMask S.bound S.code = exp2 k := (exists_full_mask hI0 _).choose_spec.2.1
  have levels (W : M) : ∃ E, S.IsRemaining W E ∧ exp2 k ≤ 2*cardMask (exp2 k) E := by
    obtain ⟨D,hD⟩ := S.stage_exists hI W
    obtain ⟨E,hE⟩ := S.remaining_exists hI W
    have small := UniformInjection.stage_card_le θ hθ hI hI0 u _ b inj hD
    have partition := (S.stage_remaining_card hI0 hD hE).trans full
    change cardMask (exp2 k) D + cardMask (exp2 k) E = exp2 k at partition
    have dsmall : 2*cardMask (exp2 k) D ≤ exp2 k := (mul_le_mul_of_nonneg_left small zero_le).trans slack
    rw [two_mul] at dsmall
    have dif := le_of_add_le_add_left (dsmall.trans_eq partition.symm)
    exact ⟨E,hE,partition.symm.le.trans ((add_le_add_left dif _).trans_eq (two_mul _).symm)⟩
  obtain ⟨q',u',ψ,hψ,he⟩ := OracleArithDefinable.of_arith (Z := (∅ : Set M)) (waiting_sigma hI S k)
  obtain ⟨Y,_,path⟩ := wwkl ∅ hempty (waiting S k)
    ⟨q',u',ψ,isSigma_mono (by decide : 1 ≤ 2) hψ,he⟩ ⟨q',u',ψ,L2Formula.IsPi.of_isSigma hψ,he⟩
    (waiting_tree hI0 S k) (fun l ↦ waiting_level hI0 S k l levels rfl)
  exact waiting_no_path hI0 S k (fun i hi ↦ UniformInjection.system_total θ hθ hI0 u _ _ inj i
    ((UniformInjection.system_mem_iff ..).mpr hi)) Y path

end Pigeonhole_Principle.HalfMeasureTrees
