module

public import Pigeonhole_Principle.RandomPaths

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M]

theorem safe_sigma_empty (hI : ModelsFirstOrderISigma 1 M) :
    SigmaDefinable 1 (fun v : Fin 1 → M ↦ safeTree ∅ (v 0)) := by
  obtain ⟨p,a,φ,hφ,he⟩ := safe_sigma ∅ (oracleISigma_empty_of_firstOrder hI)
  refine ⟨p,a,φ.eraseSets,hφ.eraseSets,fun v ↦ ?_⟩
  rw [L2Formula.holds_eraseSets]
  have sets : (fun _ : Fin 1 => (∅ : Set M)) = ![∅] := by ext i; fin_cases i; rfl
  rw [sets]
  exact he v

theorem sigma_tree_levels (hI : ModelsFirstOrderISigma 1 M) {T : M → Prop}
    (ht : SigmaDefinable 1 (fun v : Fin 1 → M ↦ T (v 0))) :
    SigmaDefinable 2 (fun v : Fin 2 → M ↦ IsLevelMask T (v 0) (v 1)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have mem : SigmaDefinable 1 (fun v : Fin 3 → M ↦ T (mk (v 0) (v 2))) :=
    ht.comp ![fun v ↦ mk (v 0) (v 2)] (by intro i; fin_cases i; exact .pair h0 (.var 0) (.var 2))
  have bit : Delta0Definable (fun v : Fin 3 → M ↦ bitM (v 1) (v 2) = 1) :=
    (Delta0Function.bit h0 (.var 1) (.var 2)).eq (.const 1)
  have len : TermDefinable (fun v : Fin 2 → M ↦ exp2 (v 0)) := (TermDefinable.var 0).exp2
  have bound : Delta0Definable (fun v : Fin 2 → M ↦ v 1 < exp2 (exp2 (v 0))) :=
    (Delta0Function.var 1).lt (Delta0Function.var 0).exp2.exp2
  have fwd := SigmaDefinable.bounded_all (mem.or_delta0 bit.not) hI len
  have bwd := PiDefinable.bounded_all (mem.not.or_delta0 bit) len
  apply ((fwd.mono (by decide : 1 ≤ 2)).and bwd.sigma_succ).and_delta0 bound |>.congr
  intro v
  simp only [Fin.snoc] at *
  change ((∀ z < exp2 (v 0), T (mk (v 0) z) ∨ ¬ bitM (v 1) z = 1) ∧
    (∀ z < exp2 (v 0), ¬ T (mk (v 0) z) ∨ bitM (v 1) z = 1)) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨p,q⟩,hb⟩
    exact ⟨hb,fun z hz ↦ ⟨fun h ↦ (p z hz).resolve_right (by simpa using h),
      fun h ↦ (q z hz).resolve_left (by simpa using h)⟩⟩
  · rintro ⟨hb,he⟩
    classical
    exact ⟨⟨fun z hz ↦ or_iff_not_imp_right.mpr (by simpa using (he z hz).mp),
      fun z hz ↦ or_iff_not_imp_left.mpr (by simpa using (he z hz).mpr)⟩,hb⟩

theorem wphp_random_expansion [Countable M] (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsRAN M S := by
  have hi : ModelsOracleISigma 1 M ∅ := oracleISigma_empty_of_firstOrder hI
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨Y,path⟩ := exists_path hI hw (safe_tree ∅) (fun L ↦ by
    obtain ⟨A,hA,_⟩ := safe_level hi L
    exact ⟨A,hA⟩) (sigma_tree_levels hI (safe_sigma_empty hI)) (d := 2) (fun L A hA ↦ by
      obtain ⟨B,hB,h⟩ := safe_level hi L
      have same := cardMask_congr_of_one_iff h0 (exp2 L) A B (fun j hj ↦ (hA.2 j hj).trans (hB.2 j hj).symm)
      simpa [same] using h)
  exact exists_countable_randomness_expansion_of_amenable_random hI path.1 (random_of_path hi path)

end Pigeonhole_Principle.HalfMeasureTrees
