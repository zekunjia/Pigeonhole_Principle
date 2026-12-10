module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: quantifier contraction, the bitmask/witness construction,
and `ModelsISigma.exists_bitmask_iff_of_isSigma2` are generalized to arbitrary
levels of the arithmetic hierarchy.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.BoundedComprehension
public import Pigeonhole_Principle.Hierarchy

@[expose] public section

namespace Pigeonhole_Principle

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

theorem exists_isPi_boundedAll_le {n m k : ℕ}
    (b : L2Term m) {φ : L2Formula (m + 1) k} (hφ : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∀ x ≤ b.eval v, φ.Holds (Fin.snoc v x) S := by
  cases n with
  | zero =>
    exact ⟨.bdAllLe b φ, L2Formula.IsSigma0.bdAllLe b hφ,
      fun v S ↦ L2Formula.holds_bdAllLe v S b φ⟩
  | succ n =>
    let α : L2Formula (m + 1) k := .le (.var (Fin.last m)) b.lift
    obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0 hφ α (.le _ _)
    refine ⟨χ.all, hχ.all, fun v S ↦ ?_⟩
    rw [L2Formula.holds_all]
    refine forall_congr' fun x ↦ ?_
    rw [hχiff M]
    simp [α]

theorem exists_isPi_boundedAll_lt {n m k : ℕ}
    (b : L2Term m) {φ : L2Formula (m + 1) k} (hφ : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∀ x < b.eval v, φ.Holds (Fin.snoc v x) S := by
  cases n with
  | zero =>
    exact ⟨.bdAllLt b φ, L2Formula.IsSigma0.bdAllLt b hφ,
      fun v S ↦ L2Formula.holds_bdAllLt v S b φ⟩
  | succ n =>
    let α : L2Formula (m + 1) k := .lt (.var (Fin.last m)) b.lift
    obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0 hφ α (.lt _ _)
    refine ⟨χ.all, hχ.all, fun v S ↦ ?_⟩
    rw [L2Formula.holds_all]
    refine forall_congr' fun x ↦ ?_
    rw [hχiff M]
    simp [α]

theorem exists_single_ex_of_sigma_succ (hI0 : ModelsISigma 0 M 𝒮) {n : ℕ} :
    ∀ {m k : ℕ} {φ : L2Formula m k}, φ.IsSigma (n + 1) →
      ∃ θ : L2Formula (m + 1) k, θ.IsPi n ∧
        ∀ (v : Fin m → M) (S : Fin k → Set M),
          φ.Holds v S ↔ ∃ p : M, θ.Holds (Fin.snoc v p) S := by
  intro m k φ hφ
  induction hφ with
  | @base m k φ hφ =>
    exact ⟨φ.liftVar, L2Formula.IsPi.liftVar hφ, fun v S ↦ by
      simp only [L2Formula.holds_liftVar]
      exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩
  | @ex m k φ _ ih =>
    obtain ⟨θ, hθ, hθiff⟩ := ih
    let ρ : Fin (m + 2) → Fin (m + 3) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
    let pairGuard : L2Formula (m + 3) k :=
      ExpArith.mPairEqFormula (.var (Fin.last (m + 1)).castSucc)
        (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc)
    obtain ⟨ψ₀, hψ₀, hψ₀iff⟩ := exists_isPi_imp_sigma0 (hθ.renameVars ρ)
      pairGuard (ExpArith.isSigma0_mPairEqFormula _ _ _)
    have hψ₀M (w : Fin (m + 3) → M) (T : Fin k → Set M) :
        ψ₀.Holds w T ↔ (pairGuard.Holds w T → (θ.renameVars ρ).Holds w T) :=
      hψ₀iff M w T
    obtain ⟨ψ₁, hψ₁, hψ₁iff⟩ := exists_isPi_boundedAll_le (M := M)
      (.var (Fin.last m).castSucc) hψ₀
    obtain ⟨ψ₂, hψ₂, hψ₂iff⟩ := exists_isPi_boundedAll_le (M := M)
      (.var (Fin.last m)) hψ₁
    refine ⟨ψ₂, hψ₂, fun v S ↦ ?_⟩
    rw [L2Formula.holds_ex]
    simp_rw [hθiff, hψ₂iff, hψ₁iff]
    simp_rw [hψ₀M]
    simp only [pairGuard,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars,
      L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ p x y : M,
        (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y ∘ ρ) =
          Fin.snoc (Fin.snoc v x) y := fun p x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    simp only [hvec]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨ExpArith.mPair x y, fun x' _ y' _ heq ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 heq
      exact hxy
    · rintro ⟨p, hp⟩
      obtain ⟨x, y, hx, hy, hpair⟩ := ExpArith.exists_mPair_eq hI0 p
      exact ⟨x, y, hp x hx y hy hpair⟩

theorem exists_bitmask_and_witnesses_of_pi {n : ℕ}
    (hI : ModelsISigma (n + 1) M 𝒮) {m k : ℕ}
    (θ : L2Formula (m + 2) k) (hθ : θ.IsPi n)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ K c A : M, A < ExpArith.exp2 a ∧
      (∀ x < a, ExpArith.bitM A x = 1 ↔
        ∃ y : M, θ.Holds (Fin.snoc (Fin.snoc v x) y) S) ∧
      (∀ x < a, ExpArith.bitM A x = 1 →
        θ.Holds (Fin.snoc (Fin.snoc v x) (ExpArith.seqAt K c x)) S) := by
  have hI0 : ModelsISigma 0 M 𝒮 := modelsISigma_zero_of hI
  let ρ : Fin (m + 2) → Fin (m + 7) :=
    Fin.snoc (Fin.snoc (fun i ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 5)).castSucc) (Fin.last (m + 6))
  let lookup : L2Formula (m + 7) k :=
    ExpArith.seqAtEqFormula
      (.var (Fin.last (m + 2)).castSucc.castSucc.castSucc.castSucc)
      (.var (Fin.last (m + 3)).castSucc.castSucc.castSucc)
      (.var (Fin.last (m + 5)).castSucc) (.var (Fin.last (m + 6)))
  obtain ⟨ψ₀, hψ₀, hψ₀iff⟩ := exists_isPi_imp_sigma0 (hθ.renameVars ρ)
    lookup (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
  have hψ₀M (w : Fin (m + 7) → M) (T : Fin k → Set M) :
      ψ₀.Holds w T ↔ (lookup.Holds w T → (θ.renameVars ρ).Holds w T) :=
    hψ₀iff M w T
  obtain ⟨ψ₁, hψ₁, hψ₁iff⟩ := exists_isPi_boundedAll_lt (M := M)
    (.exp2 (.var (Fin.last (m + 2)).castSucc.castSucc.castSucc)) hψ₀
  let bitGuard : L2Formula (m + 6) k :=
    ExpArith.bitMEqFormula (.var (Fin.last (m + 4)).castSucc)
      (.var (Fin.last (m + 5))) .one
  obtain ⟨ψ₂, hψ₂, hψ₂iff⟩ := exists_isPi_imp_sigma0 hψ₁
    bitGuard (ExpArith.isSigma0_bitMEqFormula _ _ _)
  have hψ₂M (w : Fin (m + 6) → M) (T : Fin k → Set M) :
      ψ₂.Holds w T ↔ (bitGuard.Holds w T → ψ₁.Holds w T) :=
    hψ₂iff M w T
  obtain ⟨ψ₃, hψ₃, hψ₃iff⟩ := exists_isPi_boundedAll_lt (M := M)
    (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc) hψ₂
  let bounds : L2Formula (m + 5) k :=
    .and (.lt (.var (Fin.last (m + 3)).castSucc)
      (.exp2 (.mul (.var (Fin.last (m + 2)).castSucc.castSucc)
        (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc))))
      (.and (.lt (.var (Fin.last (m + 4)))
        (.exp2 (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc)))
        (ExpArith.cardMaskEqFormula
          (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc)
          (.var (Fin.last (m + 4)))
          (.var (Fin.last (m + 1)).castSucc.castSucc.castSucc)))
  have hbounds : bounds.IsSigma0 :=
    .and (.lt _ _) (.and (.lt _ _) (ExpArith.isSigma0_cardMaskEqFormula _ _ _))
  obtain ⟨body, hbody, hbodyiff⟩ := exists_isPi_and_sigma0 hψ₃ bounds hbounds
  have hbodyM (w : Fin (m + 5) → M) (T : Fin k → Set M) :
      body.Holds w T ↔ (ψ₃.Holds w T ∧ bounds.Holds w T) :=
    hbodyiff M w T
  let P : L2Formula (m + 2) k := body.ex.ex.ex
  have hP : P.IsSigma (n + 1) := (L2Formula.IsSigma.of_isPi hbody).ex.ex.ex
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hev : ∀ t : M, P.Holds (Fin.snoc v0 t) S ↔
      ∃ K c A : M, c < ExpArith.exp2 (K * a) ∧ A < ExpArith.exp2 a ∧
        ExpArith.cardMask a A = t ∧
        ∀ x < a, ExpArith.bitM A x = 1 →
          θ.Holds (Fin.snoc (Fin.snoc v x) (ExpArith.seqAt K c x)) S := by
    intro t
    simp only [P, L2Formula.holds_ex]
    simp_rw [hbodyM, hψ₃iff, hψ₂M, hψ₁iff, hψ₀M]
    simp only [bitGuard, lookup, bounds,
      L2Formula.holds_and, L2Formula.holds_lt,
      ExpArith.holds_cardMaskEqFormula_iff hI0,
      ExpArith.holds_bitMEqFormula_iff hI0,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_renameVars,
      L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_one,
      v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun K ↦ exists_congr fun c ↦ exists_congr fun A ↦ ?_
    have hvec : ∀ x y : M,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t)
          K) c) A) x) y ∘ ρ) = Fin.snoc (Fin.snoc v x) y := fun x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    simp only [hvec]
    constructor
    · rintro ⟨hsat, hc, hA, hcard⟩
      exact ⟨hc, hA, hcard, fun x hx h1 ↦
        hsat x hx h1 (ExpArith.seqAt K c x) (ExpArith.seqAt_lt hI0 K c x) rfl⟩
    · rintro ⟨hc, hA, hcard, hsat⟩
      refine ⟨?_, hc, hA, hcard⟩
      intro x hx h1 y _ heq
      rw [← heq]
      exact hsat x hx h1
  have hbase : P.Holds (Fin.snoc v0 0) S := (hev 0).mpr
    ⟨0, 0, 0, ExpArith.exp2_pos _, ExpArith.exp2_pos a, ExpArith.cardMask_zero hI0 a,
      fun _ _ h1 ↦ by rw [ExpArith.bitM_zero] at h1; exact absurd h1 zero_ne_one⟩
  have hnot : ¬ P.Holds (Fin.snoc v0 (a + 1)) S := fun h ↦ by
    obtain ⟨_, _, A, _, _, hcard, _⟩ := (hev (a + 1)).mp h
    exact not_lt_of_ge (hcard ▸ ExpArith.cardMask_le hI0 a A) (ExpArith.lt_add_one a)
  have hmax : ∃ t : M, P.Holds (Fin.snoc v0 t) S ∧
      ¬ P.Holds (Fin.snoc v0 (t + 1)) S := by
    by_contra hno
    push Not at hno
    exact hnot (hI P hP v0 S hS hbase hno (a + 1))
  obtain ⟨t, ht, ht1⟩ := hmax
  obtain ⟨K, c, A, _, hA, hcard, hsat⟩ := (hev t).mp ht
  refine ⟨K, c, A, hA,
    fun x hxa ↦ ⟨fun h1 ↦ ⟨ExpArith.seqAt K c x, hsat x hxa h1⟩, ?_⟩, hsat⟩
  rintro ⟨y₀, hy₀⟩
  rcases ExpArith.bitM_eq_zero_or_one hI0 A x with hbit0 | hbit1
  · exfalso
    apply ht1
    rw [hev]
    obtain ⟨hA', _, hother⟩ := ExpArith.bitM_add_exp2 hI0 hxa hA hbit0
    let K' := K + y₀ + 1
    have hK' : K ≤ K' := le_trans le_self_add le_self_add
    have hy₀' : y₀ < ExpArith.exp2 K' :=
      lt_of_le_of_lt (le_trans le_add_self le_self_add) (ExpArith.lt_exp2 K')
    obtain ⟨c', hc', hupd⟩ := exists_coded_sequence_update hI0
      (c := c) (a := a) (x₀ := x) hK' hy₀'
    refine ⟨K', c', A + ExpArith.exp2 x, hc', hA',
      by rw [ExpArith.cardMask_add_exp2 hI0 hxa hA hbit0, hcard], fun x' hx' h1 ↦ ?_⟩
    by_cases hxx' : x' = x
    · subst hxx'
      rw [(hupd x' hx').1 rfl]
      exact hy₀
    · rw [hother x' hxx'] at h1
      rw [(hupd x' hx').2 hxx']
      exact hsat x' hx' h1
  · exact hbit1

theorem exists_bitmask_of_sigma_succ {n : ℕ}
    (hI : ModelsISigma (n + 1) M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma (n + 1))
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_sigma_succ (modelsISigma_zero_of hI) hφ
  obtain ⟨_, _, A, hA, hbit, _⟩ := exists_bitmask_and_witnesses_of_pi hI θ hθ v S hS a
  exact ⟨A, hA, fun x hx ↦ (hbit x hx).trans (hθiff (Fin.snoc v x) S).symm⟩

theorem exists_bitmask_of_sigma {n : ℕ}
    (hI : ModelsISigma n M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma n)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  cases n with
  | zero => exact exists_bitmask_of_sigma0 hI φ hφ v S hS a
  | succ n => exact exists_bitmask_of_sigma_succ hI φ hφ v S hS a

theorem exists_bitmask_of_pi {n : ℕ}
    (hI : ModelsISigma n M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsPi n)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  have hI0 : ModelsISigma 0 M 𝒮 := modelsISigma_zero_of hI
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi hφ
  obtain ⟨A, _, hA⟩ := exists_bitmask_of_sigma hI ψ hψ v S hS a
  let χ : L2Formula 2 0 :=
    (ExpArith.bitMEqFormula (.var (Fin.last 0).castSucc) (.var (Fin.last 1)) .one).not
  have hχ : χ.IsSigma0 := (ExpArith.isSigma0_bitMEqFormula _ _ _).not
  let w : Fin 1 → M := fun _ ↦ A
  obtain ⟨B, hB, hBiff⟩ := exists_bitmask_of_sigma0 hI0 χ hχ w Fin.elim0
    (fun j ↦ Fin.elim0 j) a
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  have hb : ExpArith.bitM B x = 1 ↔ ¬ ExpArith.bitM A x = 1 := by
    have hlast : (Fin.snoc (fun _ : Fin 1 ↦ A) x : Fin 2 → M) 1 = x := by
      rfl
    simpa [χ, w, ExpArith.holds_bitMEqFormula_iff hI0, hlast] using hBiff x hx
  have ha : ExpArith.bitM A x = 1 ↔ ¬ φ.Holds (Fin.snoc v x) S :=
    (hA x hx).trans (hψiff M (Fin.snoc v x) S)
  simpa only [not_not] using hb.trans (not_congr ha)

theorem strongCollection_pi_of_sigma_induction {n : ℕ}
    (hI : ModelsISigma (n + 1) M 𝒮) : ModelsSPi n M 𝒮 := by
  intro m k φ hφ v S hS a
  obtain ⟨K, c, A, _, hbit, hsat⟩ := exists_bitmask_and_witnesses_of_pi hI φ hφ v S hS a
  refine ⟨ExpArith.exp2 K, fun x hx hex ↦ ?_⟩
  exact ⟨ExpArith.seqAt K c x,
    ExpArith.seqAt_lt (modelsISigma_zero_of hI) K c x,
    hsat x hx ((hbit x hx).mpr hex)⟩

theorem ModelsFirstOrderISigma.boundedComprehension {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) {m : ℕ}
    (φ : FOFormula (m + 1)) (hφ : φ.IsSigma n)
    (v : Fin m → M) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ FOHolds φ (Fin.snoc v x) := by
  exact exists_bitmask_of_sigma ((modelsFirstOrderISigma_iff n M).mp hI) φ hφ
    v (emptySetAssignment M) (fun j ↦ Fin.elim0 j) a

theorem ModelsFirstOrderISigma.boundedComprehensionPi {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) {m : ℕ}
    (φ : FOFormula (m + 1)) (hφ : φ.IsPi n)
    (v : Fin m → M) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ FOHolds φ (Fin.snoc v x) := by
  exact exists_bitmask_of_pi ((modelsFirstOrderISigma_iff n M).mp hI) φ hφ
    v (emptySetAssignment M) (fun j ↦ Fin.elim0 j) a

end Pigeonhole_Principle
