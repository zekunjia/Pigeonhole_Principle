module

public import Pigeonhole_Principle.UniformBoundedSyntax

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

structure UniformBoundedFunction (r : ℕ) where
  eval : {M : Type u} → [ExpArith M] → (Fin r → M) → M
  graph : FOFormula (r + 1)
  graph_delta0 : graph.IsSigma0
  bound : L2Term r
  graph_iff : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
    (v : Fin r → M) (y : M), FOHolds graph (Fin.snoc v y) ↔ eval v = y
  lt_bound : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
    (v : Fin r → M), eval v < bound.eval v

namespace UniformBoundedFunction

def term {r : ℕ} (t : L2Term r) : UniformBoundedFunction.{u} r where
  eval := fun v ↦ t.eval v
  graph := .eq t.lift (.var (Fin.last r))
  graph_delta0 := .eq _ _
  bound := .add t .one
  graph_iff := by intro M _ _ v y; simp [FOHolds]
  lt_bound := by intro M _ _ v; exact ExpArith.lt_add_one _

def var {r : ℕ} (i : Fin r) : UniformBoundedFunction.{u} r := term (.var i)

def const {r : ℕ} (k : ℕ) : UniformBoundedFunction.{u} r := term (.natLit k)

def comp {r p : ℕ} (F : UniformBoundedFunction.{u} r)
    (G : Fin r → UniformBoundedFunction.{u} p) : UniformBoundedFunction.{u} p := by
  let B : L2Term p := UniformBounded.termSum (fun i ↦ (G i).bound)
  let ρF : Fin (r + 1) → Fin ((p + 1) + r) :=
    Fin.snoc (fun j ↦ Fin.natAdd (p + 1) j) (Fin.castAdd r (Fin.last p))
  let ρG (i : Fin r) : Fin (p + 1) → Fin ((p + 1) + r) :=
    Fin.snoc (fun j ↦ Fin.castAdd r j.castSucc) (Fin.natAdd (p + 1) i)
  let ψ : FOFormula ((p + 1) + r) :=
    .and (F.graph.renameVars ρF)
      (UniformBounded.conjoin (fun i ↦ (G i).graph.renameVars (ρG i)))
  refine {
    eval := fun v ↦ F.eval (fun i ↦ (G i).eval v)
    graph := UniformBounded.boundedExs r B.lift ψ
    graph_delta0 := UniformBounded.boundedExs_isSigma0 _ _
      (.and (F.graph_delta0.renameVars _) (UniformBounded.conjoin_isSigma0 _
        (fun i ↦ (G i).graph_delta0.renameVars _)))
    bound := F.bound.subst (fun i ↦ (G i).bound)
    graph_iff := ?_
    lt_bound := ?_ }
  · intro M _ hI0 v y
    rw [UniformBounded.holds_boundedExs]
    have henvF (w : Fin r → M) :
        Fin.append (Fin.snoc v y) w ∘ ρF = Fin.snoc w y := by
      ext i
      cases i using Fin.lastCases <;> simp [ρF]
    have henvG (w : Fin r → M) (i : Fin r) :
        Fin.append (Fin.snoc v y) w ∘ ρG i = Fin.snoc v (w i) := by
      ext j
      cases j using Fin.lastCases <;> simp [ρG]
    have hψ (w : Fin r → M) :
        FOHolds ψ (Fin.append (Fin.snoc v y) w) ↔
          F.eval w = y ∧ ∀ i, (G i).eval v = w i := by
      simp only [ψ, FOHolds, L2Formula.holds_and, L2Formula.holds_renameVars, henvF]
      change (FOHolds F.graph (Fin.snoc w y) ∧
        FOHolds (UniformBounded.conjoin (fun i ↦ (G i).graph.renameVars (ρG i))) _) ↔ _
      rw [F.graph_iff hI0, UniformBounded.holds_conjoin]
      simp only [FOHolds, L2Formula.holds_renameVars, henvG]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦ (G i).graph_iff hI0 v (w i)
    simp only [L2Term.eval_lift]
    simp_rw [hψ]
    constructor
    · rintro ⟨w, _hb, hf, hg⟩
      have hw : (fun i ↦ (G i).eval v) = w := funext hg
      rwa [hw]
    · intro hf
      refine ⟨fun i ↦ (G i).eval v, fun i ↦ ?_, hf, fun _ ↦ rfl⟩
      change (G i).eval v < (UniformBounded.termSum (fun j ↦ (G j).bound)).eval v
      rw [UniformBounded.eval_termSum]
      exact lt_of_lt_of_le ((G i).lt_bound hI0 v)
        (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ (G j).bound.eval v))
          (Finset.mem_univ i))
  · intro M _ hI0 v
    rw [L2Term.eval_subst]
    exact lt_of_lt_of_le (F.lt_bound hI0 _) (term_eval_mono F.bound
      (fun i ↦ ((G i).lt_bound hI0 v).le))

theorem delta0 {r : ℕ} (F : UniformBoundedFunction.{u} r)
    {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (F.eval (M := M)) := by
  refine ⟨?_, (fun v ↦ F.bound.eval v), TermDefinable.of_term _, F.lt_bound hI0⟩
  refine (Delta0Definable.of_formula F.graph F.graph_delta0).congr fun v ↦ ?_
  have h := F.graph_iff hI0 (Fin.init v) (v (Fin.last r))
  rw [Fin.snoc_init_self] at h
  have hs : emptySetAssignment M = (Fin.elim0 : Fin 0 → Set M) :=
    funext (fun i ↦ i.elim0)
  simpa only [FOHolds, Fin.init_def, hs] using h

end UniformBoundedFunction

end Pigeonhole_Principle
