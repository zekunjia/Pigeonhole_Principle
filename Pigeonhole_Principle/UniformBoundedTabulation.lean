module

public import Pigeonhole_Principle.UniformBoundedChoice

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

open ExpArith

universe u

theorem exists_tabulation {r : ℕ} (F : UniformBoundedFunction.{u} (r + 1))
    (K A : UniformBoundedFunction.{u} r)
    (hbound : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin r → M) x, x < A.eval v → F.eval (Fin.snoc v x) < ExpArith.exp2 (K.eval v)) :
    ∃ G : UniformBoundedFunction.{u} r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
        G.eval v < ExpArith.exp2 (K.eval v * A.eval v) ∧
        ∀ x < A.eval v, seqAt (K.eval v) (G.eval v) x = F.eval (Fin.snoc v x) := by
  let C := (K.mul A).exp2
  let ι : Fin r → UniformBoundedFunction.{u} (r + 1) := fun i ↦ .var i.castSucc
  let κ : Fin r → UniformBoundedFunction.{u} (r + 2) :=
    fun i ↦ .var i.castSucc.castSucc
  let ρ : Fin (r + 1) → UniformBoundedFunction.{u} (r + 2) :=
    Fin.snoc κ (.var (Fin.last (r + 1)))
  let body : UniformBoundedPredicate.{u} (r + 2) := UniformBoundedPredicate.eq
    (.seq (K.comp κ) (.var (Fin.last r).castSucc) (.var (Fin.last (r + 1)))) (F.comp ρ)
  let P : UniformBoundedPredicate.{u} (r + 1) :=
    (UniformBoundedPredicate.lt (.var (Fin.last r)) (C.comp ι)).and
      (body.allBound (A.comp ι))
  have hP {M : Type u} [ExpArith M] (v : Fin r → M) (z : M) :
      P.eval (Fin.snoc v z) ↔
        z < ExpArith.exp2 (K.eval v * A.eval v) ∧
        ∀ x < A.eval v, seqAt (K.eval v) z x = F.eval (Fin.snoc v x) := by
    have hι : (fun i ↦ (ι i).eval (Fin.snoc v z)) = v := by
      ext i
      simp [ι]
    have hκ (x : M) : (fun i ↦ (κ i).eval (Fin.snoc (Fin.snoc v z) x)) = v := by
      ext i
      simp [κ]
    have hρ (x : M) : (fun i ↦ (ρ i).eval (Fin.snoc (Fin.snoc v z) x)) = Fin.snoc v x := by
      ext i
      cases i using Fin.lastCases <;> simp [ρ, κ]
    simp only [P, UniformBoundedPredicate.eval_and, UniformBoundedPredicate.eval_lt,
      UniformBoundedPredicate.eval_allBound, eval_var, Fin.snoc_last, eval_comp, hι,
      C, eval_exp2, eval_mul, body, UniformBoundedPredicate.eval_eq,
      eval_seq, hκ, hρ, Fin.snoc_castSucc]
  have he : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
      ∃! z, z < C.bound.eval v ∧ P.eval (Fin.snoc v z) := by
    intro M _ hI0 v
    have hF : Delta0Function (fun w : Fin 1 → M ↦ F.eval (Fin.snoc v (w 0))) :=
      (F.delta0 hI0).snoc_comp (fun i _ ↦ v i) (fun i ↦ .const (v i)) (.var 0)
    obtain ⟨z, hz, hs⟩ := hF.exists_seq_code hI0 (K.eval v) (A.eval v)
      (fun x hx ↦ hbound hI0 v x hx)
    have hcb : ExpArith.exp2 (K.eval v * A.eval v) < C.bound.eval v := C.lt_bound hI0 v
    refine ⟨z, ⟨lt_trans hz hcb, (hP v z).mpr ⟨hz, hs⟩⟩, ?_⟩
    intro y hy
    obtain ⟨hyb, hys⟩ := (hP v y).mp hy.2
    exact seqAt_ext hI0 hyb hz (fun x hx ↦ (hys x hx).trans (hs x hx).symm)
  refine ⟨of_unique P C.bound he, fun {M} _ hI0 v ↦ ?_⟩
  exact (hP v _).mp (of_unique_spec P C.bound he hI0 v)

end Pigeonhole_Principle.UniformBoundedFunction
