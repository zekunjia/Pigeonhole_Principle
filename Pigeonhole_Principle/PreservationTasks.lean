module

public import Pigeonhole_Principle.CountableChainPreservation
public import Pigeonhole_Principle.SyntaxCountability
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

namespace IsSigmaElementary

theorem map_two {r : ℕ} {e : M → N} (he : IsSigmaElementary r e) : e 2 = 2 := by
  rw [← one_add_one_eq_two, he.map_add, he.map_one, one_add_one_eq_two]

theorem exists_lt_iff {r m : ℕ} {e : M → N}
    (he : IsSigmaElementary (r + 1) e) {φ : FOFormula (m + 1)}
    (hφ : φ.IsSigma (r + 1)) (v : Fin m → M) (b : M) :
    (∃ x < b, FOHolds φ (Fin.snoc v x)) ↔
      ∃ x < e b, FOHolds φ (Fin.snoc (e ∘ v) x) := by
  let ρ : Fin (m + 1) → Fin (m + 2) :=
    Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc) (Fin.last (m + 1))
  let α : FOFormula (m + 2) :=
    .lt (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_and_sigma0.{u} (hφ.renameVars ρ) α (.lt _ _)
  have hsem (A : Type u) [ExpArith A] (w : Fin m → A) (a : A) :
      FOHolds χ.ex (Fin.snoc w a) ↔ ∃ x < a, FOHolds φ (Fin.snoc w x) := by
    simp only [FOHolds, L2Formula.holds_ex]
    apply exists_congr
    intro x
    rw [hχiff A, L2Formula.holds_renameVars]
    have hw : Fin.snoc (Fin.snoc w a) x ∘ ρ = Fin.snoc w x := by
      ext i
      cases i using Fin.lastCases <;> simp [ρ]
    rw [hw]
    simp only [α, L2Formula.holds_lt, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
    exact and_comm
  have htransfer := he χ.ex hχ.ex (Fin.snoc v b)
  rw [Fin.comp_snoc] at htransfer
  exact (hsem M v b).symm.trans (htransfer.trans (hsem N (e ∘ v) (e b)))

end IsSigmaElementary

structure InjectionTask (n : ℕ) (M : Type u) [ExpArith M] where
  parameters : ℕ
  matrix : FOFormula (parameters + 3)
  isPi : matrix.IsPi (n + 1)
  values : Fin parameters → M
  bound : M
  positive : 0 < bound

namespace InjectionTask

variable {n : ℕ}

instance [Countable M] : Countable (InjectionTask n M) := by
  let f : InjectionTask n M → Σ p : ℕ, FOFormula (p + 3) × (Fin p → M) × M :=
    fun T ↦ ⟨T.parameters, T.matrix, T.values, T.bound⟩
  refine Function.Injective.countable (f := f) ?_
  intro S T h
  cases S
  cases T
  cases h
  rfl

instance : Nonempty (InjectionTask n M) :=
  ⟨⟨0, .falsum, .of_isSigma0 .falsum, Fin.elim0, 1, zero_lt_one⟩⟩

noncomputable def enumeration [Countable M] : ℕ → InjectionTask n M :=
  (exists_surjective_nat (InjectionTask n M)).choose

theorem enumeration_surjective [Countable M] :
    Function.Surjective (enumeration (n := n) (M := M)) :=
  (exists_surjective_nat (InjectionTask n M)).choose_spec

def graph (T : InjectionTask n M) : FOFormula (T.parameters + 2) := T.matrix.ex

theorem graph_isSigma (T : InjectionTask n M) : T.graph.IsSigma (n + 2) :=
  (L2Formula.IsSigma.of_isPi T.isPi).ex

def IsInjection (T : InjectionTask n M) : Prop :=
  FormulaInjection T.graph T.values (2 * T.bound) T.bound

def HasNoTarget (T : InjectionTask n M) (x : M) : Prop :=
  ∀ y < T.bound, ¬ FOHolds T.graph (Fin.snoc (Fin.snoc T.values x) y)

def Killed (T : InjectionTask n M) : Prop :=
  ∃ x < 2 * T.bound, T.HasNoTarget x

def map {e : M → N} (T : InjectionTask n M) (he : IsSigmaElementary (n + 2) e) :
    InjectionTask n N where
  parameters := T.parameters
  matrix := T.matrix
  isPi := T.isPi
  values := e ∘ T.values
  bound := e T.bound
  positive := by simpa only [he.map_zero] using (he.lt_iff 0 T.bound).mp T.positive

theorem map_comp {e : M → N} {f : N → P} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (hf : IsSigmaElementary (n + 2) f) :
    (T.map he).map hf = T.map (hf.comp he) := by
  cases T
  rfl

theorem map_congr {e f : M → N} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (hf : IsSigmaElementary (n + 2) f) (h : e = f) :
    T.map he = T.map hf := by
  cases h
  rfl

theorem map_id (T : InjectionTask n M) : T.map (IsSigmaElementary.refl (n + 2)) = T := by
  cases T
  rfl

theorem graph_map_iff {e : M → N} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (x y : M) :
    FOHolds T.graph (Fin.snoc (Fin.snoc T.values x) y) ↔
      FOHolds (T.map he).graph (Fin.snoc (Fin.snoc (T.map he).values (e x)) (e y)) := by
  simpa only [map, graph, Fin.comp_snoc] using
    he.sigma T.graph_isSigma (Fin.snoc (Fin.snoc T.values x) y)

theorem hasNoTarget_map_iff {e : M → N} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (x : M) :
    T.HasNoTarget x ↔ (T.map he).HasNoTarget (e x) := by
  have h := he.exists_lt_iff T.graph_isSigma (Fin.snoc T.values x) T.bound
  simp only [Fin.comp_snoc] at h
  change (∀ y < T.bound, ¬ FOHolds T.graph (Fin.snoc (Fin.snoc T.values x) y)) ↔
    (∀ y < e T.bound, ¬ FOHolds T.graph (Fin.snoc (Fin.snoc (e ∘ T.values) (e x)) y))
  simpa only [not_exists, not_and] using not_congr h

theorem killed_map {e : M → N} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (h : T.Killed) : (T.map he).Killed := by
  obtain ⟨x, hx, hnone⟩ := h
  refine ⟨e x, ?_, (T.hasNoTarget_map_iff he x).mp hnone⟩
  simpa only [map, he.map_mul, he.map_two] using (he.lt_iff x (2 * T.bound)).mp hx

theorem killed_not_injection (T : InjectionTask n M) (h : T.Killed) : ¬ T.IsInjection := by
  rintro hinj
  obtain ⟨x, hx, hnone⟩ := h
  obtain ⟨y, hy, hxy⟩ := hinj.1 x hx
  exact hnone y hy hxy

theorem injection_of_map {e : M → N} (T : InjectionTask n M)
    (he : IsSigmaElementary (n + 2) e) (h : (T.map he).IsInjection) : T.IsInjection := by
  constructor
  · intro x hx
    have hx' : e x < 2 * e T.bound := by
      simpa only [he.map_mul, he.map_two] using (he.lt_iff x (2 * T.bound)).mp hx
    have ht := h.1 (e x) hx'
    have heq := he.exists_lt_iff T.graph_isSigma (Fin.snoc T.values x) T.bound
    apply heq.mpr
    simpa only [Fin.comp_snoc, map, graph] using ht
  · intro x hx x' hx' y hy y' hy' hxy hxy'
    have hb (z : M) (hz : z < 2 * T.bound) : e z < 2 * e T.bound := by
      simpa only [he.map_mul, he.map_two] using (he.lt_iff z (2 * T.bound)).mp hz
    have hh := h.2 (e x) (hb x hx) (e x') (hb x' hx') (e y)
      ((he.lt_iff y T.bound).mp hy) (e y') ((he.lt_iff y' T.bound).mp hy')
      ((T.graph_map_iff he x y).mp hxy) ((T.graph_map_iff he x' y').mp hxy')
    exact (he.injective.eq_iff).symm.trans (hh.trans he.injective.eq_iff)

end InjectionTask

theorem modelsWPHP_iff_no_injectionTask {n : ℕ} (hI0 : ModelsISigma 0 M ∅) :
    ModelsWPHP (n + 2) M ↔ ∀ T : InjectionTask n M, ¬ T.IsInjection := by
  constructor
  · intro h T
    exact h T.graph T.graph_isSigma T.values T.bound T.positive
  · intro h p θ hθ v b hb hinj
    obtain ⟨φ, hφ, hφiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hθ
    let T : InjectionTask n M := ⟨p, φ, hφ, v, b, hb⟩
    have hgraph (x y : M) :
        FOHolds θ (Fin.snoc (Fin.snoc v x) y) ↔
          FOHolds T.graph (Fin.snoc (Fin.snoc v x) y) := by
      simpa only [FOHolds, InjectionTask.graph, T, L2Formula.holds_ex] using
        hφiff M hI0 (Fin.snoc (Fin.snoc v x) y) (emptySetAssignment M)
    apply h T
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hinj.1 x hx
      exact ⟨y, hy, (hgraph x y).mp hxy⟩
    · intro x hx x' hx' y hy y' hy' hxy hxy'
      exact hinj.2 x hx x' hx' y hy y' hy' ((hgraph x y).mpr hxy)
        ((hgraph x' y').mpr hxy')

end Pigeonhole_Principle
