module

public import Pigeonhole_Principle.InternalTermIterationLaws
public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def twStep (x : M) : M := exp2 (4 * x)

def twStepTerm : L2Term 1 := .exp2 (.mul (.natLit 4) (.var 0))

theorem twStepTerm_eval (x : M) : twStepTerm.eval ![x] = twStep x := by
  simp only [twStepTerm, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_natLit,
    L2Term.eval_var, Matrix.cons_val_zero, Nat.cast_ofNat, twStep]

theorem lt_twStep (x : M) : x < twStep x := by
  apply lt_of_le_of_lt _ (lt_exp2 (4 * x))
  calc x = 1 * x := (one_mul x).symm
    _ ≤ 4 * x := mul_le_mul_of_nonneg_right (by norm_num) zero_le

theorem twStep_mono {x y : M} (hxy : x ≤ y) : twStep x ≤ twStep y :=
  exp2_mono (mul_le_mul_of_nonneg_left hxy zero_le)

noncomputable def towerM (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) : M :=
  iterateTermM hI1 twStepTerm g x

def TowerGraph (g x y : M) : Prop := TermIterationGraph twStepTerm g x y

def towerGraphFormula : FOFormula 3 := termIterationGraphFormula twStepTerm

theorem towerGraphFormula_isSigma : towerGraphFormula.IsSigma 1 :=
  termIterationGraphFormula_isSigma twStepTerm

theorem towerGraphFormula_iff (hI0 : ModelsISigma 0 M ∅) (g x y : M) :
    FOHolds towerGraphFormula ![g, x, y] ↔ TowerGraph g x y :=
  termIterationGraphFormula_iff hI0 twStepTerm g x y

theorem towerGraph_iff (hI1 : ModelsFirstOrderISigma 1 M) (g x y : M) :
    TowerGraph g x y ↔ towerM hI1 g x = y :=
  termIterationGraph_iff hI1 twStepTerm g x y

theorem towerM_graph (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    TowerGraph g x (towerM hI1 g x) := iterateTermM_graph hI1 twStepTerm g x

theorem towerM_sigma (hI1 : ModelsFirstOrderISigma 1 M) :
    SigmaDefinable 1 (fun v : Fin 3 → M ↦ towerM hI1 (v 0) (v 1) = v 2) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  exact (termIterationGraph_sigma hI0 twStepTerm).congr
    (fun v ↦ termIterationGraph_iff hI1 twStepTerm (v 0) (v 1) (v 2))

@[simp] theorem towerM_zero (hI1 : ModelsFirstOrderISigma 1 M) (x : M) :
    towerM hI1 0 x = x := iterateTermM_zero hI1 twStepTerm x

theorem towerM_succ (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    towerM hI1 (g + 1) x = twStep (towerM hI1 g x) :=
  (iterateTermM_succ hI1 twStepTerm g x).trans (twStepTerm_eval _)

theorem towerM_add (hI1 : ModelsFirstOrderISigma 1 M) (g h x : M) :
    towerM hI1 (g + h) x = towerM hI1 g (towerM hI1 h x) :=
  iterateTermM_add hI1 twStepTerm g h x

theorem towerM_growth (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    x + g ≤ towerM hI1 g x :=
  iterateTermM_growth hI1 twStepTerm
    (fun y ↦ by rw [twStepTerm_eval]; exact add_one_le_iff.mpr (lt_twStep y)) g x

theorem le_towerM (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    x ≤ towerM hI1 g x := le_self_add.trans (towerM_growth hI1 g x)

theorem height_le_towerM (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    g ≤ towerM hI1 g x := le_add_self.trans (towerM_growth hI1 g x)

theorem towerM_mono_height (hI1 : ModelsFirstOrderISigma 1 M) {g h : M}
    (hgh : g ≤ h) (x : M) : towerM hI1 g x ≤ towerM hI1 h x :=
  iterateTermM_mono_height hI1 twStepTerm
    (fun y ↦ by rw [twStepTerm_eval]; exact add_one_le_iff.mpr (lt_twStep y)) hgh x

theorem towerM_mono_initial (hI1 : ModelsFirstOrderISigma 1 M) (g : M)
    {x y : M} (hxy : x ≤ y) : towerM hI1 g x ≤ towerM hI1 g y :=
  iterateTermM_mono_initial hI1 twStepTerm g hxy

theorem towerM_strictMono_height (hI1 : ModelsFirstOrderISigma 1 M) (x : M) :
    StrictMono (fun g ↦ towerM hI1 g x) := by
  intro g h hgh
  have hs : towerM hI1 g x < towerM hI1 (g + 1) x := by
    rw [towerM_succ]
    exact lt_twStep _
  exact hs.trans_le (towerM_mono_height hI1 (add_one_le_iff.mpr hgh) x)

theorem towerM_natCast (hI1 : ModelsFirstOrderISigma 1 M) (g : ℕ) (x : M) :
    towerM hI1 (g : M) x = twStep^[g] x := by
  induction g with
  | zero => simp only [Nat.cast_zero, towerM_zero, Function.iterate_zero_apply]
  | succ g ih =>
    rw [Nat.cast_add_one, towerM_succ, ih, Function.iterate_succ_apply']

theorem towerM_has_code (hI1 : ModelsFirstOrderISigma 1 M) (g x : M) :
    ∃ K c : M, c < exp2 (K * (g + 1)) ∧
      ∀ i ≤ g, seqAt K c i = towerM hI1 i x := by
  obtain ⟨K, c, hc⟩ := exists_termIterationTrace hI1 twStepTerm g x
  exact ⟨K, c, hc.1, hc.value hI1⟩

universe u

variable {A N : Type u} [ExpArith A] [ExpArith N]

theorem IsSigmaElementary.map_towerM {e : A → N} (he : IsSigmaElementary 1 e)
    (hA : ModelsFirstOrderISigma 1 A) (hN : ModelsFirstOrderISigma 1 N) (g x : A) :
    e (towerM hA g x) = towerM hN (e g) (e x) := by
  have hA0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hA.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  have hg : FOHolds towerGraphFormula ![g, x, towerM hA g x] :=
    (towerGraphFormula_iff hA0 _ _ _).mpr (towerM_graph hA g x)
  have ht := (he towerGraphFormula towerGraphFormula_isSigma ![g, x, towerM hA g x]).mp hg
  have hv : e ∘ ![g, x, towerM hA g x] = ![e g, e x, e (towerM hA g x)] := by
    ext j
    fin_cases j <;> rfl
  rw [hv] at ht
  exact ((towerGraph_iff hN _ _ _).mp ((towerGraphFormula_iff hN0 _ _ _).mp ht)).symm

end Pigeonhole_Principle
