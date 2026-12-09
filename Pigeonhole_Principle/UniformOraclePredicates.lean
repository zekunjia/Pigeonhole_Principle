module

public import Pigeonhole_Principle.UniformBoundedPredicates
public import Pigeonhole_Principle.OracleCollection

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace UniformOracle

def conjoin {m : ℕ} : {r : ℕ} → (Fin r → OracleFormula m) → OracleFormula m
  | 0, _ => .eq .zero .zero
  | r + 1, f => .and (f 0) (conjoin (fun i : Fin r ↦ f i.succ))

theorem conjoin_delta0 {m r : ℕ} (f : Fin r → OracleFormula m)
    (hf : ∀ i, (f i).IsSigma0) : (conjoin f).IsSigma0 := by
  induction r with
  | zero => exact .eq _ _
  | succ r ih => exact .and (hf 0) (ih _ (fun i ↦ hf i.succ))

theorem holds_conjoin {M : Type*} [ExpArith M] {m r : ℕ}
    (f : Fin r → OracleFormula m) (v : Fin m → M) (Z : Set M) :
    OracleHolds (conjoin f) v Z ↔ ∀ i, OracleHolds (f i) v Z := by
  induction r with
  | zero => simp [conjoin, OracleHolds]
  | succ r ih =>
    rw [conjoin, OracleHolds, L2Formula.holds_and]
    change (OracleHolds (f 0) v Z ∧ OracleHolds (conjoin (fun i : Fin r ↦ f i.succ)) v Z) ↔ _
    rw [ih]
    exact ⟨fun h i ↦ Fin.cases h.1 h.2 i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

def boundedExs {m : ℕ} : (r : ℕ) → L2Term m → OracleFormula (m + r) → OracleFormula m
  | 0, _, φ => φ
  | r + 1, B, φ => boundedExs r B (.bdExLt (B.rename (Fin.castAdd r)) φ)

theorem boundedExs_delta0 {m r : ℕ} (B : L2Term m) (φ : OracleFormula (m + r))
    (hφ : φ.IsSigma0) : (boundedExs r B φ).IsSigma0 := by
  induction r with
  | zero => exact hφ
  | succ r ih => exact ih _ (.bdExLt _ hφ)

theorem holds_boundedExs {M : Type*} [ExpArith M] {m r : ℕ}
    (B : L2Term m) (φ : OracleFormula (m + r)) (v : Fin m → M) (Z : Set M) :
    OracleHolds (boundedExs r B φ) v Z ↔
      ∃ w : Fin r → M, (∀ i, w i < B.eval v) ∧ OracleHolds φ (Fin.append v w) Z := by
  induction r with
  | zero =>
    change OracleHolds φ v Z ↔ _
    have henv (w : Fin 0 → M) : Fin.append v w = v := by ext i; exact Fin.append_left v w i
    exact ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by rwa [henv]⟩,
      fun ⟨w, _, h⟩ ↦ by rwa [henv] at h⟩
  | succ r ih =>
    rw [boundedExs, ih]
    have hv (w : Fin r → M) : Fin.append v w ∘ Fin.castAdd r = v := by ext i; simp
    simp only [OracleHolds, L2Formula.holds_bdExLt, L2Term.eval_rename, hv]
    constructor
    · rintro ⟨w, hw, x, hx, hφ⟩
      refine ⟨Fin.snoc w x, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · exact hx
        · exact hw _
      · simpa only [Fin.append_snoc] using hφ
    · rintro ⟨w, hw, hφ⟩
      exact ⟨Fin.init w, fun i ↦ hw i.castSucc, w (Fin.last r), hw _,
        by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hφ⟩

end UniformOracle

structure UniformOraclePredicate (r : ℕ) where
  eval : {M : Type u} → [ExpArith M] → Set M → (Fin r → M) → Prop
  formula : OracleFormula r
  delta0 : formula.IsSigma0
  holds_iff : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (v : Fin r → M), OracleHolds formula v Z ↔ eval Z v

namespace UniformOraclePredicate

def of_formula {r : ℕ} (φ : OracleFormula r) (hφ : φ.IsSigma0) :
    UniformOraclePredicate.{u} r := ⟨fun Z v ↦ OracleHolds φ v Z, φ, hφ, fun _ _ _ ↦ Iff.rfl⟩

def arithmetic {r : ℕ} (P : UniformBoundedPredicate.{u} r) : UniformOraclePredicate.{u} r where
  eval := fun _ v ↦ P.eval v
  formula := P.formula.mapParams Fin.elim0
  delta0 := P.delta0.mapParams _
  holds_iff := by
    intro M _ hI0 Z v
    rw [OracleHolds, L2Formula.holds_mapParams]
    have hS : (![Z] : Fin 1 → Set M) ∘ Fin.elim0 = emptySetAssignment M := by
      funext j
      exact j.elim0
    rw [hS]
    exact P.holds_iff hI0 v

def and {r : ℕ} (P Q : UniformOraclePredicate.{u} r) : UniformOraclePredicate.{u} r where
  eval := fun Z v ↦ P.eval Z v ∧ Q.eval Z v
  formula := .and P.formula Q.formula
  delta0 := .and P.delta0 Q.delta0
  holds_iff := by
    intro M _ hI0 Z v
    simp only [OracleHolds, L2Formula.holds_and]
    exact and_congr (P.holds_iff hI0 Z v) (Q.holds_iff hI0 Z v)

def not {r : ℕ} (P : UniformOraclePredicate.{u} r) : UniformOraclePredicate.{u} r where
  eval := fun Z v ↦ ¬ P.eval Z v
  formula := .not P.formula
  delta0 := .not P.delta0
  holds_iff := by intro M _ hI0 Z v; exact not_congr (P.holds_iff hI0 Z v)

def imp {r : ℕ} (P Q : UniformOraclePredicate.{u} r) : UniformOraclePredicate.{u} r where
  eval := fun Z v ↦ P.eval Z v → Q.eval Z v
  formula := .imp P.formula Q.formula
  delta0 := .imp P.delta0 Q.delta0
  holds_iff := by intro M _ hI0 Z v; exact imp_congr (P.holds_iff hI0 Z v) (Q.holds_iff hI0 Z v)

def or {r : ℕ} (P Q : UniformOraclePredicate.{u} r) : UniformOraclePredicate.{u} r where
  eval := fun Z v ↦ P.eval Z v ∨ Q.eval Z v
  formula := .or P.formula Q.formula
  delta0 := .or P.delta0 Q.delta0
  holds_iff := by
    intro M _ hI0 Z v
    simp only [OracleHolds, L2Formula.holds_or]
    exact or_congr (P.holds_iff hI0 Z v) (Q.holds_iff hI0 Z v)

noncomputable def comp {r p : ℕ} (P : UniformOraclePredicate.{u} r)
    (G : Fin r → UniformBoundedFunction.{u} p) : UniformOraclePredicate.{u} p := by
  let B : L2Term p := UniformBounded.termSum (fun i ↦ (G i).bound)
  let ρG (i : Fin r) : Fin (p + 1) → Fin (p + r) :=
    Fin.snoc (fun j ↦ Fin.castAdd r j) (Fin.natAdd p i)
  let ψ : OracleFormula (p + r) := .and (P.formula.renameVars (Fin.natAdd p))
    (UniformOracle.conjoin (fun i ↦ ((G i).graph.renameVars (ρG i)).mapParams Fin.elim0))
  refine {
    eval := fun Z v ↦ P.eval Z (fun i ↦ (G i).eval v)
    formula := UniformOracle.boundedExs r B ψ
    delta0 := UniformOracle.boundedExs_delta0 _ _
      (.and (P.delta0.renameVars _) (UniformOracle.conjoin_delta0 _
        (fun i ↦ ((G i).graph_delta0.renameVars _).mapParams _)))
    holds_iff := ?_ }
  intro M _ hI0 Z v
  rw [UniformOracle.holds_boundedExs]
  have henvP (w : Fin r → M) : Fin.append v w ∘ Fin.natAdd p = w := by ext i; simp
  have henvG (w : Fin r → M) (i : Fin r) :
      Fin.append v w ∘ ρG i = Fin.snoc v (w i) := by
    ext j
    cases j using Fin.lastCases <;> simp [ρG]
  have hS : (![Z] : Fin 1 → Set M) ∘ Fin.elim0 = emptySetAssignment M := by
    funext j
    exact j.elim0
  have hψ (w : Fin r → M) : OracleHolds ψ (Fin.append v w) Z ↔
      P.eval Z w ∧ ∀ i, (G i).eval v = w i := by
    simp only [ψ, OracleHolds, L2Formula.holds_and, L2Formula.holds_renameVars, henvP]
    change (OracleHolds P.formula w Z ∧ OracleHolds (UniformOracle.conjoin _) _ Z) ↔ _
    rw [P.holds_iff hI0, UniformOracle.holds_conjoin]
    simp only [OracleHolds, L2Formula.holds_mapParams, L2Formula.holds_renameVars, henvG, hS]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ (G i).graph_iff hI0 v (w i)
  simp_rw [hψ]
  constructor
  · rintro ⟨w, _hb, hp, hg⟩
    have hw : (fun i ↦ (G i).eval v) = w := funext hg
    rwa [hw]
  · intro hp
    refine ⟨fun i ↦ (G i).eval v, fun i ↦ ?_, hp, fun _ ↦ rfl⟩
    change (G i).eval v < (UniformBounded.termSum (fun j ↦ (G j).bound)).eval v
    rw [UniformBounded.eval_termSum]
    exact lt_of_lt_of_le ((G i).lt_bound hI0 v)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ (G j).bound.eval v))
        (Finset.mem_univ i))

noncomputable def oracleMem {r : ℕ} (F : UniformBoundedFunction.{u} r) : UniformOraclePredicate.{u} r :=
  (of_formula (.mem 0 (.var 0) : OracleFormula 1) (.mem _ _)).comp ![F]

noncomputable def allBound {r : ℕ} (P : UniformOraclePredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) : UniformOraclePredicate.{u} r := by
  let B' := B.comp (fun i ↦ UniformBoundedFunction.var i.castSucc)
  let G := (arithmetic (UniformBoundedPredicate.lt (UniformBoundedFunction.var (Fin.last r)) B')).imp P
  refine {
    eval := fun Z v ↦ ∀ x < B.eval v, P.eval Z (Fin.snoc v x)
    formula := .bdAllLt B.bound G.formula
    delta0 := .bdAllLt _ G.delta0
    holds_iff := ?_ }
  intro M _ hI0 Z v
  rw [OracleHolds, L2Formula.holds_bdAllLt]
  change (∀ x < B.bound.eval v, OracleHolds G.formula (Fin.snoc v x) Z) ↔ _
  have hg (x : M) : G.eval Z (Fin.snoc v x) ↔
      x < B.eval v → P.eval Z (Fin.snoc v x) := by
    dsimp only [G, imp, arithmetic]
    apply imp_congr _ Iff.rfl
    simp only [UniformBoundedPredicate.eval_lt, B', UniformBoundedFunction.eval_var,
      UniformBoundedFunction.eval_comp, Fin.snoc_last, Fin.snoc_castSucc]
  simp_rw [G.holds_iff hI0, hg]
  exact ⟨fun h x hx ↦ h x (lt_trans hx (B.lt_bound hI0 v)) hx,
    fun h x _hx hxb ↦ h x hxb⟩

noncomputable def exBound {r : ℕ} (P : UniformOraclePredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) : UniformOraclePredicate.{u} r := (P.not.allBound B).not

variable {M : Type u} [ExpArith M] {r : ℕ}

@[simp] theorem eval_arithmetic (P : UniformBoundedPredicate.{u} r) (Z : Set M) (v : Fin r → M) :
    (arithmetic P).eval Z v ↔ P.eval v := Iff.rfl
@[simp] theorem eval_and (P Q : UniformOraclePredicate.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.and Q).eval Z v ↔ P.eval Z v ∧ Q.eval Z v := Iff.rfl
@[simp] theorem eval_not (P : UniformOraclePredicate.{u} r) (Z : Set M) (v : Fin r → M) :
    P.not.eval Z v ↔ ¬ P.eval Z v := Iff.rfl
@[simp] theorem eval_imp (P Q : UniformOraclePredicate.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.imp Q).eval Z v ↔ P.eval Z v → Q.eval Z v := Iff.rfl
@[simp] theorem eval_or (P Q : UniformOraclePredicate.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.or Q).eval Z v ↔ P.eval Z v ∨ Q.eval Z v := Iff.rfl
@[simp] theorem eval_comp {q : ℕ} (P : UniformOraclePredicate.{u} q)
    (F : Fin q → UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.comp F).eval Z v ↔ P.eval Z (fun i ↦ (F i).eval v) := Iff.rfl
@[simp] theorem eval_oracleMem (F : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (oracleMem F).eval Z v ↔ F.eval v ∈ Z := Iff.rfl
@[simp] theorem eval_allBound (P : UniformOraclePredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.allBound B).eval Z v ↔ ∀ x < B.eval v, P.eval Z (Fin.snoc v x) := Iff.rfl
@[simp] theorem eval_exBound (P : UniformOraclePredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.exBound B).eval Z v ↔ ∃ x < B.eval v, P.eval Z (Fin.snoc v x) := by
  simp only [exBound, eval_not, eval_allBound, not_forall, not_not, exists_prop]

theorem definable (P : UniformOraclePredicate.{u} r) (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (P.eval Z) :=
  (OracleDelta0Definable.of_formula P.formula P.delta0).congr (P.holds_iff hI0 Z)

end UniformOraclePredicate

end Pigeonhole_Principle
