module

public import Pigeonhole_Principle.CountableChainArithmetic
public import Pigeonhole_Principle.PrenexClosure

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)

theorem exists_of_above (i : ℕ) (x : C.Limit) :
    ∃ j, ∃ _hij : i ≤ j, ∃ y : C.Model j, C.of j y = x := by
  obtain ⟨t, y, rfl⟩ := C.exists_of x
  exact ⟨max i t, le_max_left _ _, C.transition t (max i t) (le_max_right _ _) y,
    C.of_transition _ _ _ _⟩

theorem of_comp_transition (i j : ℕ) (h : i ≤ j) {m : ℕ} (v : Fin m → C.Model i) :
    C.of j ∘ (C.transition i j h ∘ v) = C.of i ∘ v := by
  funext a
  exact C.of_transition i j h (v a)

def Absolute {m : ℕ} (φ : FOFormula m) : Prop :=
  ∀ i (v : Fin m → C.Model i), FOHolds φ v ↔ FOHolds φ (C.of i ∘ v)

def Preserved {m : ℕ} (φ : FOFormula m) : Prop :=
  ∀ i j (h : i ≤ j) (v : Fin m → C.Model i),
    FOHolds φ v ↔ FOHolds φ (C.transition i j h ∘ v)

theorem absolute_falsum {m : ℕ} : C.Absolute (.falsum : FOFormula m) := by
  intro i v
  rfl

theorem absolute_eq {m : ℕ} (s t : L2Term m) : C.Absolute (.eq s t) := by
  intro i v
  simp only [FOHolds, L2Formula.holds_eq, ← C.of_eval]
  exact (C.of_injective i).eq_iff.symm

theorem absolute_le {m : ℕ} (s t : L2Term m) : C.Absolute (.le s t) := by
  intro i v
  simp only [FOHolds, L2Formula.holds_le, ← C.of_eval]
  exact (C.of_le_of i _ _).symm

theorem absolute_imp {m : ℕ} {φ ψ : FOFormula m}
    (hφ : C.Absolute φ) (hψ : C.Absolute ψ) : C.Absolute (.imp φ ψ) := by
  intro i v
  exact imp_congr (hφ i v) (hψ i v)

theorem absolute_not {m : ℕ} {φ : FOFormula m}
    (hφ : C.Absolute φ) : C.Absolute φ.not :=
  C.absolute_imp hφ C.absolute_falsum

theorem absolute_all {m : ℕ} {φ : FOFormula (m + 1)}
    (hφ : C.Absolute φ) (hp : C.Preserved φ.all) : C.Absolute φ.all := by
  intro i v
  simp only [FOHolds, L2Formula.holds_all]
  constructor
  · intro h x
    obtain ⟨j, hij, y, rfl⟩ := C.exists_of_above i x
    have hj := (hp i j hij v).mp h
    have hy := (hφ j (Fin.snoc (C.transition i j hij ∘ v) y)).mp (hj y)
    simpa only [Fin.comp_snoc, C.of_comp_transition] using hy
  · intro h x
    apply (hφ i (Fin.snoc v x)).mpr
    simpa only [Fin.comp_snoc] using h (C.of i x)

theorem absolute_ex {m : ℕ} {φ : FOFormula (m + 1)}
    (hφ : C.Absolute φ) (hp : C.Preserved φ.ex) : C.Absolute φ.ex := by
  intro i v
  simp only [FOHolds, L2Formula.holds_ex]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨C.of i x, ?_⟩
    simpa only [Fin.comp_snoc] using (hφ i (Fin.snoc v x)).mp hx
  · rintro ⟨x, hx⟩
    obtain ⟨j, hij, y, rfl⟩ := C.exists_of_above i x
    apply (L2Formula.holds_ex _ _ _).mp
    apply (hp i j hij v).mpr
    apply (L2Formula.holds_ex _ _ _).mpr
    refine ⟨y, (hφ j (Fin.snoc (C.transition i j hij ∘ v) y)).mpr ?_⟩
    simpa only [Fin.comp_snoc, C.of_comp_transition] using hx

theorem preserved_sigma {m r : ℕ} {φ : FOFormula m}
    (hr : r ≤ k) (hφ : φ.IsSigma r) : C.Preserved φ :=
  fun i j h v ↦ IsSigmaElementary.sigma_of_le (C.elementary i j h) hr hφ v

theorem preserved_pi {m r : ℕ} {φ : FOFormula m}
    (hr : r ≤ k) (hφ : φ.IsPi r) : C.Preserved φ :=
  fun i j h v ↦ IsSigmaElementary.pi_of_le (C.elementary i j h) hr hφ v

theorem preserved_delta0 {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) :
    C.Preserved φ :=
  fun i j h v ↦ IsSigmaElementary.delta0 (C.elementary i j h) hφ v

private theorem absolute_delta0_map {m s : ℕ} {φ : L2Formula m s}
    (hφ : φ.IsSigma0) (τ : Fin s → Fin 0) : C.Absolute (φ.mapParams τ) := by
  induction hφ with
  | falsum => exact C.absolute_falsum
  | eq s t => exact C.absolute_eq s t
  | le s t => exact C.absolute_le s t
  | mem j _ => exact Fin.elim0 (τ j)
  | imp _ _ ihφ ihψ => exact C.absolute_imp (ihφ τ) (ihψ τ)
  | bdAllLe b hψ ih =>
    exact C.absolute_all (C.absolute_imp (C.absolute_le _ _) (ih τ))
      (C.preserved_delta0 (.bdAllLe b (hψ.mapParams τ)))
  | bdExLe b hψ ih =>
    exact C.absolute_not (C.absolute_all (C.absolute_imp (C.absolute_le _ _)
      (C.absolute_not (ih τ))) (C.preserved_delta0 (.bdAllLe b (hψ.mapParams τ).not)))

theorem absolute_delta0 {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) :
    C.Absolute φ := by
  intro i v
  have h := C.absolute_delta0_map hφ id i v
  simpa only [FOHolds, L2Formula.holds_mapParams, Function.comp_id] using h

private theorem absolute_hier_map {r : ℕ} {b : Bool} {m s : ℕ} {φ : L2Formula m s}
    (hφ : L2Formula.IsHier b r φ) (hr : r ≤ k) (τ : Fin s → Fin 0) :
    C.Absolute (φ.mapParams τ) := by
  induction r generalizing b m s with
  | zero => exact C.absolute_delta0_map hφ τ
  | succ r ihr =>
    cases b with
    | true =>
      induction hφ with
      | base h => exact ihr h (Nat.le_of_succ_le hr) τ
      | ex h ih =>
        exact C.absolute_ex (ih τ)
          (C.preserved_sigma hr (L2Formula.IsSigma.mapParams (n := r + 1) (.ex h) τ))
    | false =>
      induction hφ with
      | base h => exact ihr h (Nat.le_of_succ_le hr) τ
      | all h ih =>
        exact C.absolute_all (ih τ)
          (C.preserved_pi hr (L2Formula.IsPi.mapParams (n := r + 1) (.all h) τ))

theorem absolute_hier {r : ℕ} {b : Bool} {m : ℕ} {φ : FOFormula m}
    (hφ : L2Formula.IsHier b r φ) (hr : r ≤ k) : C.Absolute φ := by
  intro i v
  have h := C.absolute_hier_map hφ hr id i v
  simpa only [FOHolds, L2Formula.holds_mapParams, Function.comp_id] using h

theorem of_elementary (i : ℕ) : IsSigmaElementary k (C.of i) :=
  fun _ hφ v ↦ C.absolute_hier hφ le_rfl i v

theorem exists_tuple {m : ℕ} (v : Fin m → C.Limit) :
    ∃ i, ∃ w : Fin m → C.Model i, C.of i ∘ w = v := by
  classical
  choose stage value hvalue using fun a ↦ C.exists_of (v a)
  let j := Finset.univ.sup stage
  have hj (a : Fin m) : stage a ≤ j := Finset.le_sup (Finset.mem_univ a)
  refine ⟨j, fun a ↦ C.transition (stage a) j (hj a) (value a), ?_⟩
  funext a
  exact (C.of_transition _ _ _ _).trans (hvalue a)

theorem exists_tuple_above {m : ℕ} (i : ℕ) (v : Fin m → C.Limit) :
    ∃ j, ∃ _hij : i ≤ j, ∃ w : Fin m → C.Model j, C.of j ∘ w = v := by
  obtain ⟨t, w, rfl⟩ := C.exists_tuple v
  exact ⟨max i t, le_max_left _ _, C.transition t (max i t) (le_max_right _ _) ∘ w,
    C.of_comp_transition _ _ _ _⟩

theorem limit_modelsISigma {r : ℕ} (hr : r ≤ k)
    (hI : ∀ i, ModelsFirstOrderISigma r (C.Model i)) :
    ModelsFirstOrderISigma r C.Limit := by
  intro m φ hφ v hzero hstep x
  obtain ⟨i, v, rfl⟩ := C.exists_tuple v
  obtain ⟨j, hij, y, rfl⟩ := C.exists_of_above i x
  let w := C.transition i j hij ∘ v
  have hat (z : C.Model j) :
      FOHolds φ (Fin.snoc w z) ↔
        FOHolds φ (Fin.snoc (C.of i ∘ v) (C.of j z)) := by
    simpa only [Fin.comp_snoc, w, C.of_comp_transition] using
      C.absolute_hier hφ hr j (Fin.snoc w z)
  have hz : FOHolds φ (Fin.snoc w 0) := (hat 0).mpr (by
    simpa only [C.of_zero] using hzero)
  have hs : ∀ z : C.Model j, FOHolds φ (Fin.snoc w z) →
      FOHolds φ (Fin.snoc w (z + 1)) := by
    intro z h
    apply (hat (z + 1)).mpr
    simpa only [C.of_add, C.of_one] using hstep (C.of j z) ((hat z).mp h)
  exact (hat y).mp (hI j φ hφ w hz hs y)

end ArithmeticChain

end Pigeonhole_Principle
