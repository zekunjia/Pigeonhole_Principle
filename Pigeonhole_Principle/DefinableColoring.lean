module

public import Pigeonhole_Principle.DefinablePairColoring
public import Pigeonhole_Principle.GeneralRamseyScheme
public import Pigeonhole_Principle.TupleCoding
public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_isSigma_boundedEx_lt {n m k : ℕ}
    (b : L2Term m) {φ : L2Formula (m + 1) k} (hφ : φ.IsSigma (n + 1)) :
    ∃ ψ : L2Formula m k, ψ.IsSigma (n + 1) ∧
      ∀ (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∃ x < b.eval v, φ.Holds (Fin.snoc v x) S := by
  let guard : L2Formula (m + 1) k := .lt (.var (Fin.last m)) b.lift
  obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_and_sigma0 hφ guard (.lt _ _)
  refine ⟨χ.ex, hχ.ex, fun v S ↦ ?_⟩
  rw [L2Formula.holds_ex]
  refine exists_congr fun x ↦ ?_
  rw [hχiff M]
  simp [guard, and_comm]

theorem exists_isSigma_bounded_exs {n m k r : ℕ}
    (b : L2Term m) {φ : L2Formula (m + r) k} (hφ : φ.IsSigma (n + 1)) :
    ∃ ψ : L2Formula m k, ψ.IsSigma (n + 1) ∧
      ∀ (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∃ w : Fin r → M,
          (∀ i, w i < b.eval v) ∧ φ.Holds (Fin.append v w) S := by
  induction r with
  | zero =>
    refine ⟨φ, hφ, fun v S ↦ ?_⟩
    constructor
    · intro h
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h⟩
    · rintro ⟨w, _, h⟩
      have hw : w = Fin.elim0 := funext fun i ↦ i.elim0
      simpa [hw] using h
  | succ r ih =>
    obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_boundedEx_lt
      (M := M) (b.rename (Fin.castAdd r)) hφ
    obtain ⟨ψ, hψ, hψiff⟩ := ih hχ
    refine ⟨ψ, hψ, fun v S ↦ ?_⟩
    rw [hψiff]
    have hb (w : Fin r → M) :
        (b.rename (Fin.castAdd r)).eval (Fin.append v w) = b.eval v := by
      rw [L2Term.eval_rename]
      congr 1
      funext i
      exact Fin.append_left v w i
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨x, hx, hφx⟩ := (hχiff (Fin.append v w) S).mp h
      rw [hb] at hx
      refine ⟨Fin.snoc w x, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hx
        · exact hw _
      · simpa only [Fin.append_snoc] using hφx
    · rintro ⟨w, hw, h⟩
      refine ⟨Fin.init w, fun i ↦ hw i.castSucc, ?_⟩
      apply (hχiff (Fin.append v (Fin.init w)) S).mpr
      refine ⟨w (Fin.last r), ?_, ?_⟩
      · rw [hb]
        exact hw _
      · simpa only [← Fin.append_snoc, Fin.snoc_init_self] using h

theorem exists_colorGraphFormula {n r p : ℕ}
    (hI0 : ModelsISigma 0 M ∅)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma (n + 1)) :
    ∃ ψ : FOFormula (p + 2), ψ.IsSigma (n + 1) ∧
      ∀ (v : Fin p → M) (b : M) (x : Fin r → M), (∀ t, x t < b) → ∀ i : M,
        FOHolds ψ (Fin.snoc (Fin.snoc v b) (mPair (tupleCode b x) i)) ↔
          FOHolds θ (Fin.snoc (Fin.append v x) i) := by
  let ρ : Fin (p + r + 1) → Fin (p + 2 + r + 1) :=
    Fin.snoc (Fin.addCases
      (fun j : Fin p ↦ ((Fin.castAdd 2 j).castAdd r).castSucc)
      (fun j : Fin r ↦ (Fin.natAdd (p + 2) j).castSucc)) (Fin.last (p + 2 + r))
  let bt : L2Term (p + 2 + r + 1) :=
    .var (((Fin.last p).castSucc).castAdd r).castSucc
  let xt : Fin r → L2Term (p + 2 + r + 1) :=
    fun j ↦ .var (Fin.natAdd (p + 2) j).castSucc
  let guard : FOFormula (p + 2 + r + 1) :=
    mPairEqFormula (tupleCodeTerm bt xt) (.var (Fin.last (p + 2 + r)))
      (.var ((Fin.last (p + 1)).castAdd r).castSucc)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_and_sigma0 (hθ.renameVars ρ)
    guard (isSigma0_mPairEqFormula _ _ _)
  have hχM (w : Fin (p + 2 + r + 1) → M) :
      FOHolds χ w ↔ FOHolds (θ.renameVars ρ) w ∧ FOHolds guard w :=
    hχiff M w (emptySetAssignment M)
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isSigma_bounded_exs
    (M := M) (.var (Fin.last p).castSucc) hχ.ex
  have hvec (v : Fin p → M) (b u : M) (x : Fin r → M) (i : M) :
      (Fin.snoc (Fin.append (Fin.snoc (Fin.snoc v b) u) x) i ∘ ρ) =
        Fin.snoc (Fin.append v x) i := by
    ext j
    cases j using Fin.lastCases with
    | last => simp only [Function.comp_apply, ρ, Fin.snoc_last]
    | cast j =>
      simp only [Function.comp_apply, ρ, Fin.snoc_castSucc]
      refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j
      · simp only [Fin.addCases_left, Fin.snoc_castSucc, Fin.append_left]
        change (Fin.snoc (Fin.snoc v b) u : Fin (p + 2) → M) t.castSucc.castSucc = v t
        simp only [Fin.snoc_castSucc]
      · simp only [Fin.addCases_right, Fin.snoc_castSucc, Fin.append_right]
  refine ⟨ψ, hψ, fun v b x hx i ↦ ?_⟩
  change ψ.Holds _ (emptySetAssignment M) ↔ _
  rw [hψiff]
  simp only [L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last, L2Formula.holds_ex]
  change (∃ y : Fin r → M, (∀ t, y t < b) ∧ ∃ j : M,
    FOHolds χ (Fin.snoc (Fin.append (Fin.snoc (Fin.snoc v b)
      (mPair (tupleCode b x) i)) y) j)) ↔ _
  simp_rw [hχM]
  simp only [FOHolds, L2Formula.holds_renameVars, hvec, guard,
    holds_mPairEqFormula_iff hI0, eval_tupleCodeTerm, bt, xt,
    L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨y, hy, j, hθy, hpair⟩
    obtain ⟨hcode, rfl⟩ := mPair_injective hI0 hpair
    have hyx := tupleCode_injective hI0 b
      (fun t ↦ lt_trans (hy t) (lt_exp2 b))
      (fun t ↦ lt_trans (hx t) (lt_exp2 b)) hcode
    subst y
    exact hθy
  · intro h
    exact ⟨x, hx, i, h, rfl⟩

theorem exists_colorGraph_code {n r p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (b k : M) :
    ∃ A < exp2 (pairIndexBound (exp2 (b * (r : M)) + k)),
      ∀ x : Fin r → M, (∀ t, x t < b) → ∀ i < k,
        bitM A (mPair (tupleCode b x) i) = 1 ↔
          FOHolds θ (Fin.snoc (Fin.append v x) i) := by
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨ψ, hψ, hψiff⟩ := exists_colorGraphFormula hI0 θ hθ
  obtain ⟨A, hA, hAiff⟩ := hI.boundedComprehension ψ hψ (Fin.snoc v b)
    (pairIndexBound (exp2 (b * (r : M)) + k))
  refine ⟨A, hA, fun x hx i hi ↦ ?_⟩
  have hxcode : tupleCode b x < exp2 (b * (r : M)) :=
    tupleCode_lt hI0 b x (fun t ↦ lt_trans (hx t) (lt_exp2 b))
  have hindex : mPair (tupleCode b x) i <
      pairIndexBound (exp2 (b * (r : M)) + k) :=
    mPair_lt_pairIndexBound hI0 (le_trans hxcode.le le_self_add)
      (le_trans hi.le le_add_self)
  exact (hAiff _ hindex).trans (hψiff v b x hx i)

theorem exists_bounded_color_table (hI0 : ModelsISigma 0 M ∅)
    (A k L : M) (hk : 0 < k) :
    ∃ c < exp2 (k * L), ∀ u < L,
      seqAt k c u < k ∧
        (bitM A (mPair u (seqAt k c u)) = 1 ∨
          (seqAt k c u = 0 ∧ ∀ i < k, bitM A (mPair u i) ≠ 1)) := by
  classical
  have hbit : Delta0Definable (fun w : Fin 2 → M ↦
      bitM A (mPair (w 0) (w 1)) = 1) :=
    (Delta0Function.bit hI0 (.const A)
      (Delta0Function.pair hI0 (.var 0) (.var 1))).eq (.const 1)
  have hnone : Delta0Definable (fun w : Fin 2 → M ↦
      ∀ i < k, bitM A (mPair (w 0) i) ≠ 1) :=
    ((hbit.reindex ![0, 2]).not.bounded_all (TermDefinable.const k)).congr
      (fun _ ↦ Iff.rfl)
  let R : (Fin 2 → M) → Prop := fun w ↦
    w 1 < k ∧ (bitM A (mPair (w 0) (w 1)) = 1 ∨
      (w 1 = 0 ∧ ∀ i < k, bitM A (mPair (w 0) i) ≠ 1))
  have hR : Delta0Definable R :=
    (Delta0Function.lt (.var 1) (.const k)).and
      (hbit.or (((Delta0Function.var 1).eq (.const 0)).and hnone))
  apply hR.exists_seq_code hI0 k L
  intro u _hu
  by_cases hex : ∃ i < k, bitM A (mPair u i) = 1
  · obtain ⟨i, hi, hbit⟩ := hex
    exact ⟨i, lt_trans hi (lt_exp2 k), hi, Or.inl hbit⟩
  · exact ⟨0, exp2_pos k, hk, Or.inr ⟨rfl, fun i hi hbit ↦ hex ⟨i, hi, hbit⟩⟩⟩

theorem exists_delta0_coloring_succ {n r p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (b k : M) (hk : 0 < k)
    (hcolor : FormulaColoring θ v b k) :
    ∃ F : (Fin r → M) → M, Delta0Function F ∧ (∀ x, F x < k) ∧
      ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
        FOHolds θ (Fin.snoc (Fin.append v x) (F x)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, _, hA⟩ := exists_colorGraph_code hI θ hθ v b k
  let L : M := exp2 (b * (r : M))
  obtain ⟨c, _, hc⟩ := exists_bounded_color_table hI0 A k L hk
  let G : (Fin r → M) → M := fun x ↦ seqAt k c (tupleCode b x)
  let F : (Fin r → M) → M := fun x ↦
    if tupleCode b x < L then G x else 0
  have hFlt (x : Fin r → M) : F x < k := by
    dsimp [F]
    split_ifs with hx
    · exact (hc _ hx).1
    · exact hk
  have hidx : Delta0Function (fun x : Fin r → M ↦ tupleCode b x) :=
    (termDefinable_tupleCode b r).delta0Function
  have hG : Delta0Function G := Delta0Function.seqEntry hI0 (.const k) (.const c) hidx
  have hcond : Delta0Definable (fun w : Fin (r + 1) → M ↦
      tupleCode b (fun j ↦ w j.castSucc) < L) :=
    (hidx.lt (.const L)).reindex Fin.castSucc
  have hz : Delta0Definable (fun w : Fin (r + 1) → M ↦ (0 : M) = w (Fin.last r)) :=
    (Delta0Function.const 0).eq (.var (Fin.last r))
  have hF : Delta0Function F := by
    refine ⟨((hcond.and hG.1).or (hcond.not.and hz)).congr (fun w ↦ ?_),
      fun _ ↦ k, TermDefinable.const k, hFlt⟩
    by_cases hi : tupleCode b (fun j ↦ w j.castSucc) < L
    · simp [F, hi]
    · simp [F, hi]
  refine ⟨F, hF, hFlt, fun x hmono hx ↦ ?_⟩
  have hindex : tupleCode b x < L :=
    tupleCode_lt hI0 b x (fun t ↦ lt_trans (hx t) (lt_exp2 b))
  have hFx : F x = seqAt k c (tupleCode b x) := by simp only [F, G, ite_eq_left hindex]
  have htable := hc _ hindex
  have hbit : bitM A (mPair (tupleCode b x) (seqAt k c (tupleCode b x))) = 1 := by
    rcases htable.2 with hbit | ⟨_, hnone⟩
    · exact hbit
    · obtain ⟨i, hi, hθi⟩ := (hcolor x hmono hx).exists
      exact (hnone i hi ((hA x hx i hi).mpr hθi)).elim
  rw [hFx]
  exact (hA x hx _ htable.1).mp hbit

theorem exists_delta0_coloring {n r p : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma n)
    (v : Fin p → M) (b k : M) (hk : 0 < k)
    (hcolor : FormulaColoring θ v b k) :
    ∃ F : (Fin r → M) → M, Delta0Function F ∧ (∀ x, F x < k) ∧
      ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
        FOHolds θ (Fin.snoc (Fin.append v x) (F x)) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n => exact exists_delta0_coloring_succ hI θ hθ v b k hk hcolor

end Pigeonhole_Principle
