module

public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.GraphSystemStage

@[expose] public section

namespace Pigeonhole_Principle.UniformInjection

open ExpArith

universe u

theorem exists_formula {n p : ℕ} (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1)) :
    ∃ ρ : FOFormula (p + 3), ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (b : M),
        (∀ x z, FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc v b) x) z) →
          mUnpair1 z < b ∧ FOHolds θ (Fin.snoc (Fin.snoc v x) (mUnpair1 z))) ∧
        (∀ x y, y < b → FOHolds θ (Fin.snoc (Fin.snoc v x) y) →
          ∃ w, FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc v b) x) (mPair y w))) := by
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hθ
  let σ : Fin (p + 3) → Fin (p + 4) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 1)).castSucc.castSucc)
        (Fin.last (p + 2)).castSucc) (Fin.last (p + 3))
  let guard : FOFormula (p + 4) :=
    .lt (.var (Fin.last (p + 2)).castSucc) (.var (Fin.last p).castSucc.castSucc.castSucc)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and_sigma0.{u}
    (hη.renameVars σ) guard (L2Formula.IsSigma0.lt _ _)
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 2) χ hχ
  refine ⟨ρ, hρ, fun M _ hI0 v b ↦ ?_⟩
  have hrel (x z : M) : FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc v b) x) z) ↔
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) (mUnpair2 z)) ∧
        mUnpair1 z < b := by
    rw [hρiff M hI0]
    have hv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v b) x)
        (mUnpair1 z)) (mUnpair2 z) ∘ σ =
        Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) (mUnpair2 z) := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [σ]
      | cast j => cases j using Fin.lastCases with
        | last => simp [σ]
        | cast j => cases j using Fin.lastCases <;> simp [σ]
    change χ.Holds _ (emptySetAssignment M) ↔ _
    rw [hχiff M, L2Formula.holds_renameVars, hv]
    simp only [guard, L2Formula.holds_lt, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc, FOHolds]
  constructor
  · intro x z hr
    obtain ⟨hr, hb⟩ := (hrel x z).mp hr
    exact ⟨hb, (hηiff M hI0 _ (emptySetAssignment M)).mpr ⟨mUnpair2 z, hr⟩⟩
  · intro x y hy ht
    obtain ⟨w, hw⟩ := (hηiff M hI0 _ (emptySetAssignment M)).mp ht
    refine ⟨w, (hrel x (mPair y w)).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hw hy

noncomputable def formula {n p : ℕ} (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) : FOFormula (p + 3) :=
  Classical.choose (exists_formula.{u} θ hθ)

theorem formula_isPi {n p : ℕ} (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1)) :
    (formula.{u} θ hθ).IsPi n := (Classical.choose_spec (exists_formula.{u} θ hθ)).1

variable {n p : ℕ} {M : Type u} [ExpArith M]

noncomputable def system (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (a b : M) : WitnessSystem n M where
  parameters := p + 1
  formula := formula.{u} θ hθ
  isPi := formula_isPi θ hθ
  values := Fin.snoc v b
  bound := a
  code := (exists_full_mask hI0 a).choose
  code_lt := (exists_full_mask hI0 a).choose_spec.1

theorem system_mem_iff (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (a b x : M) :
    (system θ hθ hI0 v a b).Mem x ↔ x < a := by
  constructor
  · exact And.left
  · exact fun hx ↦ ⟨hx, (exists_full_mask hI0 a).choose_spec.2.2 x hx⟩

theorem system_rel_sound (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (a b x z : M)
    (hz : (system θ hθ hI0 v a b).Rel x z) :
    mUnpair1 z < b ∧ FOHolds θ (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) :=
  ((Classical.choose_spec (exists_formula.{u} θ hθ)).2 M hI0 v b).1 x z hz

theorem system_total (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (a b : M)
    (hF : FormulaInjection θ v a b) : (system θ hθ hI0 v a b).Total := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hF.1 x ((system_mem_iff θ hθ hI0 v a b x).mp hx)
  obtain ⟨w, hw⟩ := ((Classical.choose_spec (exists_formula.{u} θ hθ)).2 M hI0 v b).2
    x y hy hxy
  exact ⟨mPair y w, hw⟩

theorem stage_card_le (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (v : Fin p → M) (a b : M) (hF : FormulaInjection θ v a b)
    {W D : M} (hD : (system θ hθ hI0 v a b).IsStage W D) : cardMask a D ≤ b := by
  apply stage_card_le_of_witness_injection hI (system θ hθ hI0 v a b)
    mUnpair1 (Delta0Function.unpair1 hI0) b _ _ hD
  · exact fun x _ z hz ↦ (system_rel_sound θ hθ hI0 v a b x z hz).1
  · intro x hx x' hx' z z' hz hz' heq
    have hr := system_rel_sound θ hθ hI0 v a b x z hz
    have hr' := system_rel_sound θ hθ hI0 v a b x' z' hz'
    exact (hF.2 x hx.1 x' hx'.1 _ hr.1 _ hr'.1 hr.2 hr'.2).mpr heq

end Pigeonhole_Principle.UniformInjection
