module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptation: the private `exists_seq_update` is renamed
`exists_coded_sequence_update` and exposed in this project's namespace.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import PaperLib.Logic.ReverseMathematics.WeakArithmetic

@[expose] public section

namespace Pigeonhole_Principle

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

theorem modelsISigma_zero_of {n : ℕ} (hI : ModelsISigma n M 𝒮) :
    ModelsISigma 0 M 𝒮 := by
  intro m k φ hφ v S hS h0 hstep
  exact hI φ (.of_isSigma0 hφ) v S hS h0 hstep

theorem exists_bitmask_of_sigma0 (hI0 : ModelsISigma 0 M 𝒮)
    {m k : ℕ} (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  classical
  let χ : L2Formula (m + 2) k :=
    (L2Formula.eq (.var (Fin.last (m + 1))) .one).iff φ.liftVar
  have hχ : χ.IsSigma0 := (L2Formula.IsSigma0.eq _ _).iff hφ.liftVar
  have hχiff : ∀ x y : M,
      χ.Holds (Fin.snoc (Fin.snoc v x) y) S ↔
        (y = 1 ↔ φ.Holds (Fin.snoc v x) S) := by
    intro x y
    simp [χ]
  obtain ⟨A, hA, hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 χ hχ v S hS 1 a
    (by
      intro x _
      by_cases hx : φ.Holds (Fin.snoc v x) S
      · exact ⟨1, by rw [ExpArith.exp2_one]; exact one_lt_two,
          (hχiff x 1).mpr (by simp [hx])⟩
      · exact ⟨0, ExpArith.exp2_pos _, (hχiff x 0).mpr (by simp [hx])⟩)
  refine ⟨A, by simpa only [one_mul] using hA, fun x hxa ↦ ?_⟩
  rw [ExpArith.bitM_eq_seqAt_one]
  exact (hχiff x _).mp (hsat x hxa)

theorem exists_bitmask_of_sigma1 (hI1 : ModelsISigma 1 M 𝒮)
    {m k : ℕ} (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma 1)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  have hI0 : ModelsISigma 0 M 𝒮 := modelsISigma_zero_of hI1
  obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_isSigma1 hI0 hφ
  have hStrong : ModelsSPi 0 M 𝒮 := (modelsISigma_one_iff_modelsSPi_zero hI0).mp hI1
  obtain ⟨d, hd⟩ := hStrong θ hθ v S hS a
  let ρ : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
  let ψ : L2Formula (m + 2) k :=
    .bdExLt (.var (Fin.last m).castSucc) (θ.renameVars ρ)
  have hψ : ψ.IsSigma0 := .bdExLt _ (hθ.renameVars ρ)
  have hψiff : ∀ x : M,
      ψ.Holds (Fin.snoc (Fin.snoc v d) x) S ↔
        ∃ y < d, θ.Holds (Fin.snoc (Fin.snoc v x) y) S := by
    intro x
    simp only [ψ, L2Formula.holds_bdExLt, L2Formula.holds_renameVars,
      L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc v d) x) y ∘ ρ) =
        Fin.snoc (Fin.snoc v x) y := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  obtain ⟨A, hA, hAiff⟩ := exists_bitmask_of_sigma0 hI0 ψ hψ (Fin.snoc v d) S hS a
  refine ⟨A, hA, fun x hxa ↦ (hAiff x hxa).trans ((hψiff x).trans ?_)⟩
  rw [hθiff]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, hd x hxa⟩

theorem exists_bitmask_of_sigma2 (hI2 : ModelsISigma 2 M 𝒮)
    {m k : ℕ} (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma 2)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a,
      ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S :=
  ModelsISigma.exists_bitmask_iff_of_isSigma2 (modelsISigma_zero_of hI2) hI2
    φ hφ v S hS a

theorem exists_coded_sequence_update (hI0 : ModelsISigma 0 M 𝒮) {K c a x₀ y₀ K' : M}
    (hK : K ≤ K') (hy₀ : y₀ < ExpArith.exp2 K') :
    ∃ c' < ExpArith.exp2 (K' * a),
      ∀ x < a, (x = x₀ → ExpArith.seqAt K' c' x = y₀) ∧
        (x ≠ x₀ → ExpArith.seqAt K' c' x = ExpArith.seqAt K c x) := by
  let φ : L2Formula 6 0 :=
    (L2Formula.and (.eq (.var (Fin.last 4).castSucc) (.var (Fin.last 2).castSucc.castSucc.castSucc))
      (.eq (.var (Fin.last 5)) (.var (Fin.last 3).castSucc.castSucc))).or
    (L2Formula.and (.not (.eq (.var (Fin.last 4).castSucc)
        (.var (Fin.last 2).castSucc.castSucc.castSucc)))
      (ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 1).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 4).castSucc) (.var (Fin.last 5))))
  have hφ : φ.IsSigma0 :=
    (L2Formula.IsSigma0.and (.eq _ _) (.eq _ _)).or
      (L2Formula.IsSigma0.and (L2Formula.IsSigma0.eq _ _).not
        (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))
  let v : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) c) x₀) y₀
  have hev : ∀ x val : M, φ.Holds (Fin.snoc (Fin.snoc v x) val) Fin.elim0 ↔
      (x = x₀ ∧ val = y₀) ∨ (x ≠ x₀ ∧ ExpArith.seqAt K c x = val) := fun x val ↦ by
    simp only [φ, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq, L2Formula.holds_not,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, v, Fin.snoc_last, Fin.snoc_castSucc]
  obtain ⟨c', hc', hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ Fin.elim0 j) K' a fun x _ ↦ by
      by_cases hx : x = x₀
      · exact ⟨y₀, hy₀, (hev x y₀).mpr (Or.inl ⟨hx, rfl⟩)⟩
      · exact ⟨ExpArith.seqAt K c x, lt_of_lt_of_le (ExpArith.seqAt_lt hI0 K c x)
          (ExpArith.exp2_mono hK), (hev x _).mpr (Or.inr ⟨hx, rfl⟩)⟩
  refine ⟨c', hc', fun x hxa ↦ ?_⟩
  rcases (hev x _).mp (hsat x hxa) with ⟨hx, hval⟩ | ⟨hne, hval⟩
  · exact ⟨fun _ ↦ hval, fun hne ↦ absurd hx hne⟩
  · exact ⟨fun hx ↦ absurd hx hne, fun _ ↦ hval.symm⟩

end Pigeonhole_Principle
