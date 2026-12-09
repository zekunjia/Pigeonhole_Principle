module

public import Pigeonhole_Principle.OracleArithmetic
public import Pigeonhole_Principle.CodedUltrapowerRows
public import Pigeonhole_Principle.BitmaskFunction

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def length (σ : M) : M := mUnpair1 σ
noncomputable def value (σ : M) : M := mUnpair2 σ
def Valid (σ : M) : Prop := value σ < exp2 (length σ)
noncomputable def mk (n u : M) : M := mPair n u
noncomputable def empty : M := mk 0 0
noncomputable def reverseIndex (n x : M) : M := subM n (x + 1)
noncomputable def bit (σ x : M) : M := bitM (value σ) (reverseIndex (length σ) x)

def Prefix (σ τ : M) : Prop :=
  Valid σ ∧ Valid τ ∧ length σ ≤ length τ ∧
    ∀ x < length σ, bit σ x = bit τ x

def PrefixSet (σ : M) (Y : Set M) : Prop :=
  Valid σ ∧ ∀ x < length σ, bit σ x = 1 ↔ x ∈ Y

/-- Every bounded initial segment of the set is coded in the model. -/
def Amenable (Y : Set M) : Prop :=
  ∀ n : M, ∃ σ : M, length σ = n ∧ PrefixSet σ Y

def Cylinder (σ : M) : Set (Set M) := {Y | PrefixSet σ Y}

theorem length_mk (hI0 : ModelsISigma 0 M ∅) (n u : M) : length (mk n u) = n :=
  mUnpair1_mPair hI0 n u

theorem value_mk (hI0 : ModelsISigma 0 M ∅) (n u : M) : value (mk n u) = u :=
  mUnpair2_mPair hI0 n u

theorem mk_length_value (hI0 : ModelsISigma 0 M ∅) (σ : M) :
    mk (length σ) (value σ) = σ := mPair_mUnpair hI0 σ

theorem valid_mk (hI0 : ModelsISigma 0 M ∅) {n u : M} (hu : u < exp2 n) :
    Valid (mk n u) := by
  simpa only [Valid, value_mk hI0, length_mk hI0] using hu

theorem valid_empty (hI0 : ModelsISigma 0 M ∅) : Valid (empty : M) :=
  valid_mk hI0 (exp2_pos 0)

theorem reverseIndex_add {n x : M} (hx : x < n) : reverseIndex n x + (x + 1) = n :=
  subM_add_cancel (add_one_le_iff.mpr hx)

theorem reverseIndex_lt {n x : M} (hx : x < n) : reverseIndex n x < n := by
  calc reverseIndex n x < reverseIndex n x + (x + 1) :=
      lt_add_of_pos_right _ (lt_of_le_of_lt zero_le (ExpArith.lt_add_one x))
    _ = n := reverseIndex_add hx

theorem reverseIndex_invol {n x : M} (hx : x < n) :
    reverseIndex n (reverseIndex n x) = x := by
  apply (subM_eq_iff (add_one_le_iff.mpr (reverseIndex_lt hx))).mpr
  simpa only [add_assoc, add_comm, add_left_comm] using reverseIndex_add hx

theorem ext (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (hσ : Valid σ) (hτ : Valid τ) (hlen : length σ = length τ)
    (hbit : ∀ x < length σ, bit σ x = bit τ x) : σ = τ := by
  have hval : value σ = value τ := by
    apply bitmask_ext hI0 hσ (by simpa only [Valid, hlen] using hτ)
    intro j hj
    have h := hbit (reverseIndex (length σ) j) (reverseIndex_lt hj)
    simpa only [bit, ← hlen, reverseIndex_invol hj] using h
  rw [← mk_length_value hI0 σ, ← mk_length_value hI0 τ, hlen, hval]

theorem prefix_refl {σ : M} (hσ : Valid σ) : Prefix σ σ :=
  ⟨hσ, hσ, le_rfl, fun _ _ ↦ rfl⟩

theorem Prefix.trans {σ τ υ : M} (hστ : Prefix σ τ) (hτυ : Prefix τ υ) : Prefix σ υ :=
  ⟨hστ.1, hτυ.2.1, hστ.2.2.1.trans hτυ.2.2.1, fun x hx ↦
    (hστ.2.2.2 x hx).trans (hτυ.2.2.2 x (lt_of_lt_of_le hx hστ.2.2.1))⟩

theorem Prefix.antisymm (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (hστ : Prefix σ τ) (hτσ : Prefix τ σ) : σ = τ :=
  ext hI0 hστ.1 hστ.2.1 (le_antisymm hστ.2.2.1 hτσ.2.2.1) hστ.2.2.2

theorem PrefixSet.of_prefix {σ τ : M} {Y : Set M}
    (hτ : PrefixSet τ Y) (hστ : Prefix σ τ) : PrefixSet σ Y :=
  ⟨hστ.1, fun x hx ↦ (congrArg (· = 1) (hστ.2.2.2 x hx)).to_iff.trans
    (hτ.2 x (lt_of_lt_of_le hx hστ.2.2.1))⟩

theorem PrefixSet.unique (hI0 : ModelsISigma 0 M ∅) {σ τ : M} {Y : Set M}
    (hσ : PrefixSet σ Y) (hτ : PrefixSet τ Y) (hlen : length σ = length τ) : σ = τ := by
  apply ext hI0 hσ.1 hτ.1 hlen
  intro x hx
  change bitM (value σ) (reverseIndex (length σ) x) =
    bitM (value τ) (reverseIndex (length τ) x)
  rw [← hlen]
  apply bitM_eq_of_one_iff hI0
  simpa only [bit, ← hlen] using (hσ.2 x hx).trans (hτ.2 x (hlen ▸ hx)).symm

theorem prefix_empty (hI0 : ModelsISigma 0 M ∅) {σ : M} (hσ : Valid σ) :
    Prefix empty σ := by
  refine ⟨valid_empty hI0, hσ, ?_, ?_⟩
  · simpa only [empty, length_mk hI0] using (zero_le : (0 : M) ≤ length σ)
  · intro x hx
    simp only [empty, length_mk hI0] at hx
    exact (not_lt_of_ge zero_le hx).elim

theorem empty_prefixSet (hI0 : ModelsISigma 0 M ∅) (Y : Set M) :
    PrefixSet empty Y := by
  refine ⟨valid_empty hI0, fun x hx ↦ ?_⟩
  simp only [empty, length_mk hI0] at hx
  exact (not_lt_of_ge zero_le hx).elim

theorem amenable_of_oracleInduction {Y : Set M} (hI : ModelsOracleISigma 0 M Y) :
    Amenable Y := by
  intro n
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder hI)
  let φ : OracleFormula 2 := .bdExLt (.var 0)
    (.and (.eq (.add (.add (.var 1) (.var 2)) .one) (.var 0)) (.mem 0 (.var 2)))
  have hφ : φ.IsSigma0 := .bdExLt _ (.and (.eq _ _) (.mem _ _))
  obtain ⟨u, hu, hus⟩ := hI.boundedComprehension φ hφ ![n] n
  have hbits (j : M) (hj : j < n) : bitM u j = 1 ↔
      ∃ x < n, j + x + 1 = n ∧ x ∈ Y := by
    rw [hus j hj]
    simp only [OracleHolds, φ, L2Formula.holds_bdExLt, L2Formula.holds_and,
      L2Formula.holds_eq, L2Formula.holds_mem, L2Term.eval_add, L2Term.eval_var,
      L2Term.eval_one]
    rfl
  refine ⟨mk n u, length_mk hI0 n u, valid_mk hI0 hu, fun x hx ↦ ?_⟩
  simp only [length_mk hI0] at hx
  simp only [bit, length_mk hI0, value_mk hI0]
  rw [hbits _ (reverseIndex_lt hx)]
  have hrev : reverseIndex n x + x + 1 = n := by
    simpa only [add_assoc] using reverseIndex_add hx
  constructor
  · rintro ⟨y, _, heq, hy⟩
    have hyx : y = x := add_left_cancel (add_right_cancel (heq.trans hrev.symm))
    exact hyx ▸ hy
  · exact fun hxY ↦ ⟨x, hx, hrev, hxY⟩

theorem amenable_of_rca0 {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    {Y : Set M} (hY : Y ∈ 𝒮) : Amenable Y :=
  amenable_of_oracleInduction (ModelsOracleISigma.zero (oracleISigma_of_rca0 hR hY))

end Pigeonhole_Principle.BinaryString
