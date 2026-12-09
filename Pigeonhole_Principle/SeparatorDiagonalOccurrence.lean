module

public import Pigeonhole_Principle.SeparatorDiagonalSchedule
public import Pigeonhole_Principle.UniversalSeparator
public import Pigeonhole_Principle.EndChainCardinality
public import Pigeonhole_Principle.CountableElementaryTransfer

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open Randomness ExpArith

universe u

noncomputable def tag {M : Type u} [ExpArith M] (z j x a : M) : M :=
  mPair z (mPair j (mPair x a))

noncomputable def tagArguments : Fin 1 → UniformBoundedFunction.{u} 4 :=
  ![.pair (.var 3) (.pair (.var 2) (.pair (.var 0) (.var 1)))]

theorem exists_tagged_formula (occ : FOFormula 1) (hocc : occ.IsSigma 2) :
    ∃ φ : FOFormula 4, φ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsISigma 0 M ∅) (x a j z : M),
        FOHolds φ ![x,a,j,z] ↔ FOHolds occ ![tag z j x a] := by
  obtain ⟨φ, hφ, he⟩ := exists_uniform_sigma_function_comp.{u} occ hocc tagArguments
  refine ⟨φ, hφ, fun M _ hI x a j z ↦ ?_⟩
  rw [he M hI]
  have eqv : (fun i ↦ (tagArguments.{u} i).eval ![x,a,j,z]) = ![tag z j x a] := by
    ext i
    fin_cases i
    rfl
  rw [eqv]

noncomputable def formula (occ : FOFormula 1) (hocc : occ.IsSigma 2) : FOFormula 4 :=
  (exists_tagged_formula.{u} occ hocc).choose

theorem formula_sigma (occ : FOFormula 1) (hocc : occ.IsSigma 2) :
    (formula.{u} occ hocc).IsSigma 2 := (exists_tagged_formula.{u} occ hocc).choose_spec.1

theorem formula_iff {M : Type u} [ExpArith M] (occ : FOFormula 1) (hocc : occ.IsSigma 2)
    (hI : ModelsISigma 0 M ∅) (x a j z : M) :
    FOHolds (formula.{u} occ hocc) ![x,a,j,z] ↔ FOHolds occ ![tag z j x a] :=
  (exists_tagged_formula.{u} occ hocc).choose_spec.2 M hI x a j z

def Listed (C : ArithmeticChain.{u} 1) (occ : FOFormula 1) (s : ℕ) (q : C.Limit) : Prop :=
  ∃ b : C.Model s, C.of s b = q ∧ FOHolds occ ![b]

theorem holds_iff_listed (C : ArithmeticChain.{u} 1)
    (hI : ∀ s, ModelsFirstOrderISigma 1 (C.Model s))
    (occ : FOFormula 1) (hocc : occ.IsSigma 2) (q : C.Limit) :
    FOHolds occ ![q] ↔ ∃ s, Listed C occ s q := by
  obtain ⟨i, b, rfl⟩ := C.exists_of q
  constructor
  · intro h
    have e : C.of i ∘ ![b] = ![C.of i b] := by ext k; fin_cases k; rfl
    obtain ⟨j, hij, hj⟩ := (C.sigma_succ_iff_exists_stage hI hocc i ![b]).mp (e ▸ h)
    have f : C.transition i j hij ∘ ![b] = ![C.transition i j hij b] := by
      ext k; fin_cases k; rfl
    exact ⟨j, C.transition i j hij b, C.of_transition i j hij b, f ▸ hj⟩
  · rintro ⟨s, t, ht, hp⟩
    have e : C.of s ∘ ![t] = ![C.of s t] := by ext k; fin_cases k; rfl
    rw [← ht, ← e]
    exact C.sigma_succ_of_stage hI hocc s ![t] hp

structure Rows (M : Type u) [ExpArith M] where
  scale : ℕ → M
  distinct : Function.Injective scale
  cofinal : ∀ b, ∃ r, b ≤ scale r
  fragment : ℕ → ℕ → M → M → Prop
  grow : ∀ r {n k}, n ≤ k → ∀ {x a}, fragment r n x a → fragment r k x a
  partialInjection : ∀ r n x a x' a', fragment r n x a → fragment r n x' a' →
    (x = x' ↔ a = a')
  cover : ∀ r x, x < separatorDomain (scale r) →
    ∃ n a, a < separatorRange (scale r) ∧ fragment r n x a

theorem Rows.safe_and_cofinal {M : Type u} [ExpArith M] (rows : Rows M)
    (φ : FOFormula 4) (z : M)
    (graph : ∀ j x a, FOHolds φ ![x,a,j,z] ↔ ∃ r n, j = rows.scale r ∧ rows.fragment r n x a) :
    Safe φ z ∧ CofTot φ z := by
  constructor
  · intro j x _ x' _ a _ a' _ h₁ h₂
    obtain ⟨r, n, hr, hn⟩ := (graph ..).mp h₁
    obtain ⟨s, k, hs, hk⟩ := (graph ..).mp h₂
    have hrs : r = s := rows.distinct (hr.symm.trans hs)
    subst s
    exact rows.partialInjection r (max n k) _ _ _ _
      (rows.grow r (Nat.le_max_left ..) hn) (rows.grow r (Nat.le_max_right ..) hk)
  · intro b
    obtain ⟨r, hr⟩ := rows.cofinal b
    refine ⟨_, hr, fun x hx ↦ ?_⟩
    obtain ⟨n, a, ha, hf⟩ := rows.cover r x hx
    exact ⟨a, ha, (graph ..).mpr ⟨r,n,rfl,hf⟩⟩

theorem countable_countermodel_of_diagonal_append
    (occ : FOFormula 1) (hocc : occ.IsSigma 2) (C : ArithmeticChain.{u} 1)
    (hI : ∀ i, ModelsFirstOrderISigma 1 (C.Model i))
    (endChain : C.IsEndChain)
    (growth : ∀ i, Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i+1)))
    (rows : Rows C.Limit) (z : C.Limit)
    (fresh : ∀ j x a, ¬Listed C occ 0 (tag z j x a))
    (append : ∀ s j x a, Listed C occ (s+1) (tag z j x a) ↔
      Listed C occ s (tag z j x a) ∨ ∃ r n, r+n = s ∧ j = rows.scale r ∧
        Increment rows.fragment r n x a) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      Countable N ∧ ModelsFirstOrderISigma 1 N ∧ ModelsGPHP 2 N ∧ ¬Sep (formula.{u} occ hocc) N := by
  obtain ⟨hL, hG⟩ := C.sigma_one_union_modelsISigma_and_GPHP hI endChain growth
  have hL0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 _).mp hL.zero
  have hg (j x a : C.Limit) : FOHolds (formula.{u} occ hocc) ![x,a,j,z] ↔
      ∃ r n, j = rows.scale r ∧ rows.fragment r n x a := by
    rw [formula_iff occ hocc hL0, holds_iff_listed C hI occ hocc]
    exact occurs_iff rows.scale rows.fragment (fun s j x a ↦ Listed C occ s (tag z j x a))
      fresh append j x a
  have hs := rows.safe_and_cofinal _ z hg
  exact countable_separator_countermodel_of_model _ hL hG (fun sep ↦ sep z hs)

end Pigeonhole_Principle.SeparatorDiagonal
