module

public import Pigeonhole_Principle.UniformWitnessMatrix
public import Pigeonhole_Principle.PrenexClosure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Pigeonhole_Principle

universe u

structure SkolemPresentation (n : ℕ) (M : Type u) [ExpArith M] where
  graph : FOFormula 3
  graph_sigma : graph.IsSigma (n + 1)
  functional : ∀ a e x y : M, FOHolds graph ![a, e, x] →
    FOHolds graph ![a, e, y] → x = y
  standard_witness : ∀ χ : FOFormula 3, χ.IsPi n → ∃ e : ℕ,
    ∀ a : M, (∃ y z : M, FOHolds χ ![a, y, z]) →
      ∃ y : M, FOHolds graph ![a, (e : M), y] ∧
        ∃ z : M, FOHolds χ ![a, y, z]

namespace SkolemPresentation

variable {n : ℕ} {M : Type u} [ExpArith M] (S : SkolemPresentation n M)

abbrev Graph (a e x : M) : Prop := FOHolds S.graph ![a, e, x]

def Mem (a x : M) : Prop := ∃ e : ℕ, S.Graph a (e : M) x

theorem standard_select (hI0 : ModelsISigma 0 M ∅)
    (φ : FOFormula 2) (hφ : φ.IsSigma (n + 1)) :
    ∃ e : ℕ, ∀ a : M, (∃ x : M, FOHolds φ ![a, x]) →
      ∃ x : M, S.Graph a (e : M) x ∧ FOHolds φ ![a, x] := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  obtain ⟨e, he⟩ := S.standard_witness χ hχ
  refine ⟨e, fun a ha ↦ ?_⟩
  have hnorm (x : M) : FOHolds φ ![a, x] ↔ ∃ z : M, FOHolds χ ![a, x, z] := by
    simpa only [FOHolds, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
      hχiff M hI0 ![a, x] (emptySetAssignment M)
  obtain ⟨x, hx, hz⟩ := he a (by
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, (hnorm x).mp hx⟩)
  exact ⟨x, hx, (hnorm x).mpr hz⟩

theorem exists_specialization (a : M) :
    ∀ {m : ℕ} (v : Fin m → M), (∀ j, S.Mem a (v j)) →
      ∀ (φ : FOFormula (2 + m)), φ.IsSigma (n + 1) →
        ∃ θ : FOFormula 2, θ.IsSigma (n + 1) ∧ ∀ x : M,
          FOHolds θ ![a, x] ↔ FOHolds φ (Fin.append ![a, x] v) := by
  intro m
  induction m with
  | zero =>
    intro v _ φ hφ
    refine ⟨φ, hφ, fun x ↦ ?_⟩
    have hv : v = Fin.elim0 := funext (fun j ↦ Fin.elim0 j)
    subst v
    rw [Fin.append_elim0]
    rfl
  | succ m ih =>
    intro v hv φ hφ
    obtain ⟨e, he⟩ := hv (Fin.last m)
    let σ : Fin 3 → L2Term (2 + (m + 1)) :=
      ![.var (Fin.castAdd (m + 1) (0 : Fin 2)), .natLit e, .var (Fin.last (2 + m))]
    obtain ⟨ψ, hψ, hψiff⟩ := exists_isSigma_and.{u} (S.graph_sigma.substVars σ) hφ
    obtain ⟨θ, hθ, hθiff⟩ := ih (fun j ↦ v j.castSucc) (fun j ↦ hv j.castSucc) ψ.ex hψ.ex
    refine ⟨θ, hθ, fun x ↦ ?_⟩
    rw [hθiff, FOHolds, L2Formula.holds_ex]
    have hgraph (z : M) :
        FOHolds (S.graph.substVars σ)
          (Fin.snoc (Fin.append ![a, x] (fun j ↦ v j.castSucc)) z) ↔
          S.Graph a (e : M) z := by
      simp only [FOHolds, L2Formula.holds_substVars]
      have hvals : (fun i ↦ (σ i).eval
          (Fin.snoc (Fin.append ![a, x] (fun j ↦ v j.castSucc)) z)) = ![a, (e : M), z] := by
        ext i
        fin_cases i <;> simp [σ]
      rw [hvals]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨hgz, hpz⟩ := (hψiff M _ (emptySetAssignment M)).mp hz
      have hzv : z = v (Fin.last m) := S.functional a (e : M) z _ ((hgraph z).mp hgz) he
      subst z
      change FOHolds φ (Fin.snoc (Fin.append ![a, x] (Fin.init v)) (v (Fin.last m))) at hpz
      simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hpz
    · intro hp
      refine ⟨v (Fin.last m), (hψiff M _ (emptySetAssignment M)).mpr ⟨(hgraph _).mpr he, ?_⟩⟩
      change FOHolds φ (Fin.snoc (Fin.append ![a, x] (Fin.init v)) (v (Fin.last m)))
      simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hp

theorem witness (hI0 : ModelsISigma 0 M ∅) {a : M} {m : ℕ}
    (v : Fin m → M) (hv : ∀ j, S.Mem a (v j))
    (φ : FOFormula (m + 1)) (hφ : φ.IsSigma (n + 1))
    (hex : ∃ x : M, FOHolds φ (Fin.snoc v x)) :
    ∃ x : M, S.Mem a x ∧ FOHolds φ (Fin.snoc v x) := by
  let ρ : Fin (m + 1) → Fin (2 + m) :=
    Fin.snoc (fun j ↦ Fin.natAdd 2 j) (Fin.castAdd m (1 : Fin 2))
  obtain ⟨θ, hθ, hθiff⟩ := S.exists_specialization a v hv
    (φ.renameVars ρ) (hφ.renameVars ρ)
  have heq (x : M) : FOHolds θ ![a, x] ↔ FOHolds φ (Fin.snoc v x) := by
    rw [hθiff, FOHolds, L2Formula.holds_renameVars]
    have hv' : Fin.append ![a, x] v ∘ ρ = Fin.snoc v x := by
      ext j
      cases j using Fin.lastCases <;> simp [ρ]
    rw [hv']
  obtain ⟨e, he⟩ := S.standard_select hI0 θ hθ
  obtain ⟨x, hx, hφx⟩ := he a (by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, (heq x).mpr hx⟩)
  exact ⟨x, ⟨e, hx⟩, (heq x).mp hφx⟩

theorem parameter_mem (hI0 : ModelsISigma 0 M ∅) (a : M) : S.Mem a a := by
  obtain ⟨e, he⟩ := S.standard_select hI0 (.eq (.var 1) (.var 0)) (.of_isSigma0 (.eq _ _))
  obtain ⟨x, hx, hxa⟩ := he a ⟨a, rfl⟩
  have hxa' : x = a := hxa
  exact ⟨e, hxa' ▸ hx⟩

theorem term_mem (hI0 : ModelsISigma 0 M ∅) {a : M} {m : ℕ}
    (t : L2Term m) (v : Fin m → M) (hv : ∀ j, S.Mem a (v j)) :
    S.Mem a (t.eval v) := by
  let φ : FOFormula (m + 1) := .eq (.var (Fin.last m)) t.lift
  obtain ⟨x, hx, heq⟩ := S.witness hI0 v hv φ (.of_isSigma0 (.eq _ _))
    ⟨t.eval v, by simp [φ]⟩
  have hxt : x = t.eval v := by simpa [φ] using heq
  exact hxt ▸ hx

end SkolemPresentation

def DefinableHull {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (_hI0 : ModelsISigma 0 M ∅) (a : M) : Type u :=
  {x : M // S.Mem a x}

namespace DefinableHull

variable {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅) (a : M)

@[ext] theorem ext {x y : DefinableHull S hI0 a} (h : x.1 = y.1) : x = y := Subtype.ext h

noncomputable def standardIndex (x : DefinableHull S hI0 a) : ℕ := Classical.choose x.2

theorem standardIndex_spec (x : DefinableHull S hI0 a) :
    S.Graph a ((standardIndex S hI0 a x : ℕ) : M) x.1 := Classical.choose_spec x.2

theorem standardIndex_injective : Function.Injective (standardIndex S hI0 a) := by
  intro x y h
  apply Subtype.ext
  have hy := standardIndex_spec S hI0 a y
  rw [← h] at hy
  exact S.functional a _ _ _ (standardIndex_spec S hI0 a x) hy

instance : Countable (DefinableHull S hI0 a) :=
  Function.Injective.countable (standardIndex_injective S hI0 a)

end DefinableHull

end Pigeonhole_Principle
