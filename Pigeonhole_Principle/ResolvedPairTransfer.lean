module

public import Pigeonhole_Principle.PairWitnessStages
public import Pigeonhole_Principle.UniformPiPredicates
public import Pigeonhole_Principle.ElementaryStageCoding
public import Pigeonhole_Principle.UniformBoundedTransfer

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PairResolutionSyntax

noncomputable def resolved {n p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    UniformPiPredicate.{u} n (p + 4) :=
  (((UniformPiPredicate.of_formula ρ hρ).rename
    (Fin.append (Fin.castAdd 6)
      ![Fin.natAdd p (2 : Fin 6), Fin.natAdd p (3 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)])).exBound
        (.var (Fin.natAdd p (1 : Fin 5)))).exBound (.var (Fin.natAdd p (0 : Fin 4)))

theorem resolved_iff {n p : ℕ} {M : Type u} [ExpArith M]
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k B a b : M) :
    (resolved.{u} ρ hρ).eval (Fin.append v ![k, B, a, b]) ↔
      ResolvedPairAt ρ v k B a b := by
  simp only [resolved, UniformPiPredicate.eval_exBound, L2Term.eval_var,
    Fin.append_right, Matrix.cons_val_zero ]
  have hb (i : M) : (Fin.snoc (Fin.append v ![k, B, a, b]) i : Fin (p + 5) → M)
      (Fin.natAdd p (1 : Fin 5)) = B := by
    rw [← Fin.append_snoc, Fin.append_right]
    rfl
  simp only [hb]
  change (∃ i < k, ∃ z < B,
    FOHolds ρ (Fin.snoc (Fin.snoc (Fin.append v ![k, B, a, b]) i) z ∘
      Fin.append (Fin.castAdd 6)
        ![Fin.natAdd p (2 : Fin 6), Fin.natAdd p (3 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)])) ↔ _
  refine exists_congr fun i ↦ and_congr_right fun _ ↦
    exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have he : Fin.snoc (Fin.snoc (Fin.append v ![k, B, a, b]) i) z ∘
      Fin.append (Fin.castAdd 6)
        ![Fin.natAdd p (2 : Fin 6), Fin.natAdd p (3 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)] =
        Fin.append v ![a, b, i, z] := by
    simp only [← Fin.append_snoc]
    ext j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
      fin_cases j <;> simp
  rw [he]
  rfl

noncomputable def clique {n p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    UniformPiPredicate.{u} n (p + 4) := by
  let P := (resolved.{u} ρ hρ).rename (Fin.append (Fin.castAdd 6)
    ![Fin.natAdd p (0 : Fin 6), Fin.natAdd p (1 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)])
  let X : UniformBoundedFunction.{u} (p + 6) := .var (Fin.natAdd p (4 : Fin 6))
  let Y : UniformBoundedFunction.{u} (p + 6) := .var (Fin.natAdd p (5 : Fin 6))
  let H : UniformBoundedFunction.{u} (p + 6) := .var (Fin.natAdd p (3 : Fin 6))
  let guard := (UniformBoundedPredicate.lt X Y).and
    ((UniformBoundedPredicate.eq (.bit H X) (.const 1)).and
      (UniformBoundedPredicate.eq (.bit H Y) (.const 1)))
  exact ((P.imp0 guard).allBound (.var (Fin.natAdd p (2 : Fin 5)))).allBound
    (.var (Fin.natAdd p (2 : Fin 4)))

theorem clique_iff {n p : ℕ} {M : Type u} [ExpArith M]
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k B y H : M) :
    (clique.{u} ρ hρ).eval (Fin.append v ![k, B, y, H]) ↔
      PairClique y H (ResolvedPairAt ρ v k B) := by
  simp only [clique, UniformPiPredicate.eval_allBound, L2Term.eval_var,
    Fin.append_right, Matrix.cons_val ]
  have henv (a b : M) :
      Fin.snoc (Fin.snoc (Fin.append v ![k, B, y, H]) a) b ∘
        Fin.append (Fin.castAdd 6)
          ![Fin.natAdd p (0 : Fin 6), Fin.natAdd p (1 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)] =
        Fin.append v ![k, B, a, b] := by
    simp only [← Fin.append_snoc]
    ext j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
      fin_cases j <;> simp
  have hbody (a b : M) :
      ((resolved.{u} ρ hρ).rename (Fin.append (Fin.castAdd 6)
        ![Fin.natAdd p (0 : Fin 6), Fin.natAdd p (1 : Fin 6), Fin.natAdd p (4 : Fin 6), Fin.natAdd p (5 : Fin 6)])).eval
        (Fin.snoc (Fin.snoc (Fin.append v ![k, B, y, H]) a) b) ↔
        ResolvedPairAt ρ v k B a b := by
    rw [UniformPiPredicate.eval_rename, henv, resolved_iff]
  simp only [UniformPiPredicate.eval_imp0, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_lt, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_bit, UniformBoundedFunction.eval_const,
    UniformBoundedFunction.eval_var, Nat.cast_one, hbody]
  simp only [← Fin.append_snoc, Fin.append_right]
  change (∀ a < y, ∀ b < y,
    (a < b ∧ bitM H a = 1 ∧ bitM H b = 1) → ResolvedPairAt ρ v k B a b) ↔ _
  exact ⟨fun h a b hab hb haH hbH ↦ h a (lt_trans hab hb) b hb ⟨hab, haH, hbH⟩,
    fun h a _ha b hb hh ↦ h a b hh.1 hb hh.2.1 hh.2.2⟩

end PairResolutionSyntax

namespace IsSigmaElementary

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem map_cardMask {k : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (b H : M) :
    e (cardMask b H) = cardMask (e b) (e H) := by
  exact he.map_uniformBoundedFunction hM0 hN0 UniformBoundedFunction.cardBase ![b, H]

theorem resolvedPairClique_iff {n p : ℕ} {e : M → N}
    (he : IsSigmaElementary (n + 1) e)
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k B y H : M) :
    PairClique y H (ResolvedPairAt ρ v k B) ↔
      PairClique (e y) (e H) (ResolvedPairAt ρ (e ∘ v) (e k) (e B)) := by
  let P := PairResolutionSyntax.clique.{u} ρ hρ
  have ht := he.pi_of_le (Nat.le_succ n) P.isPi (Fin.append v ![k, B, y, H])
  have henv : e ∘ Fin.append v ![k, B, y, H] =
      Fin.append (e ∘ v) ![e k, e B, e y, e H] := by
    ext j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
      fin_cases j <;> simp
  rw [henv, P.holds_iff hM, P.holds_iff hN] at ht
  exact (PairResolutionSyntax.clique_iff ρ hρ v k B y H).symm.trans
    (ht.trans (PairResolutionSyntax.clique_iff ρ hρ (e ∘ v) (e k) (e B) (e y) (e H)))

end IsSigmaElementary

end Pigeonhole_Principle
