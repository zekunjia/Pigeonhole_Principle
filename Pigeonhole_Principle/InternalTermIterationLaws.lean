module

public import Pigeonhole_Principle.InternalTermIterationFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem TermIterationTrace.prefix (hI0 : ModelsISigma 0 M ∅)
    {t : L2Term 1} {g x K c : M} (hc : TermIterationTrace t g x K c)
    (i : M) (hi : i ≤ g) :
    ∃ d : M, TermIterationTrace t i x K d ∧ seqAt K d i = seqAt K c i := by
  obtain ⟨d, hd, hds⟩ :=
    (Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).exists_seq_code hI0 K (i + 1)
      (fun j _ ↦ seqAt_lt hI0 K c j)
  have he (j : M) (hj : j ≤ i) : seqAt K d j = seqAt K c j :=
    hds j (lt_add_one_iff.mpr hj)
  refine ⟨d, ⟨hd, (he 0 zero_le).trans hc.2.1, ?_⟩, he i le_rfl⟩
  intro j hj
  rw [he (j + 1) (add_one_le_iff.mpr hj), he j hj.le, hc.2.2 j (lt_of_lt_of_le hj hi)]

theorem TermIterationTrace.value (hI1 : ModelsFirstOrderISigma 1 M)
    {t : L2Term 1} {g x K c : M} (hc : TermIterationTrace t g x K c)
    (i : M) (hi : i ≤ g) : seqAt K c i = iterateTermM hI1 t i x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨d, hd, he⟩ := hc.prefix hI0 i hi
  exact ((termIterationGraph_iff hI1 t i x _).mp ⟨K, d, hd, he⟩).symm

theorem TermIterationTrace.mono_initial (hI0 : ModelsISigma 0 M ∅)
    {t : L2Term 1} {g x y K c J d : M}
    (hc : TermIterationTrace t g x K c) (hd : TermIterationTrace t g y J d)
    (hxy : x ≤ y) : ∀ i ≤ g, seqAt K c i ≤ seqAt J d i := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ g → seqAt K c (v 0) ≤ seqAt J d (v 0)) :=
    ((Delta0Function.var 0).le (.const g)).imp
      ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).le
        (.seq hI0 (.const J) (.const d) (.var 0)))
  have hz : (0 : M) ≤ g → seqAt K c 0 ≤ seqAt J d 0 := by
    intro _
    rwa [hc.2.1, hd.2.1]
  have hs (i : M) (hi : i ≤ g → seqAt K c i ≤ seqAt J d i)
      (hig : i + 1 ≤ g) : seqAt K c (i + 1) ≤ seqAt J d (i + 1) := by
    have hlt := add_one_le_iff.mp hig
    rw [hc.2.2 i hlt, hd.2.2 i hlt]
    exact term_eval_mono t (fun j ↦ by fin_cases j; exact hi hlt.le)
  exact fun i hi ↦ hp.induction hI0 hz hs i hi

theorem iterateTermM_mono_initial (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g : M) {x y : M} (hxy : x ≤ y) :
    iterateTermM hI1 t g x ≤ iterateTermM hI1 t g y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨K, c, hc, hx⟩ := iterateTermM_graph hI1 t g x
  obtain ⟨J, d, hd, hy⟩ := iterateTermM_graph hI1 t g y
  rw [← hx, ← hy]
  exact hc.mono_initial hI0 hd hxy g le_rfl

theorem TermIterationTrace.growth (hI0 : ModelsISigma 0 M ∅)
    {t : L2Term 1} (hinc : ∀ x : M, x + 1 ≤ t.eval ![x])
    {g x K c : M} (hc : TermIterationTrace t g x K c) :
    ∀ i ≤ g, x + i ≤ seqAt K c i := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ g → x + v 0 ≤ seqAt K c (v 0)) :=
    ((Delta0Function.var 0).le (.const g)).imp
      (((Delta0Function.const x).add (.var 0)).le
        (.seq hI0 (.const K) (.const c) (.var 0)))
  have hz : (0 : M) ≤ g → x + 0 ≤ seqAt K c 0 := by simp only [hc.2.1, add_zero, le_refl, implies_true]
  have hs (i : M) (hi : i ≤ g → x + i ≤ seqAt K c i)
      (hig : i + 1 ≤ g) : x + (i + 1) ≤ seqAt K c (i + 1) := by
    have hlt := add_one_le_iff.mp hig
    rw [hc.2.2 i hlt, ← add_assoc]
    exact (add_le_add (hi hlt.le) (le_refl 1)).trans (hinc _)
  exact fun i hi ↦ hp.induction hI0 hz hs i hi

theorem iterateTermM_growth (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (hinc : ∀ x : M, x + 1 ≤ t.eval ![x]) (g x : M) :
    x + g ≤ iterateTermM hI1 t g x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨K, c, hc, hy⟩ := iterateTermM_graph hI1 t g x
  rw [← hy]
  exact hc.growth hI0 hinc g le_rfl

theorem iterateTermM_add (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g h x : M) :
    iterateTermM hI1 t (g + h) x =
      iterateTermM hI1 t g (iterateTermM hI1 t h x) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨K, c, hc, hy⟩ := iterateTermM_graph hI1 t (g + h) x
  obtain ⟨d, hd, hds⟩ :=
    (Delta0Function.seq hI0 (.const K) (.const c)
      ((Delta0Function.const h).add (.var 0))).exists_seq_code hI0 K (g + 1)
        (fun j _ ↦ seqAt_lt hI0 K c (h + j))
  have he (i : M) (hi : i ≤ g) : seqAt K d i = seqAt K c (h + i) :=
    hds i (lt_add_one_iff.mpr hi)
  have ht : TermIterationTrace t g (iterateTermM hI1 t h x) K d := by
    refine ⟨hd, ?_, ?_⟩
    · rw [he 0 zero_le, add_zero]
      exact hc.value hI1 h le_add_self
    · intro i hi
      rw [he (i + 1) (add_one_le_iff.mpr hi), he i hi.le, ← add_assoc]
      exact hc.2.2 (h + i) (by simpa only [add_comm] using add_lt_add_left hi h)
  rw [← hy, ← ht.value hI1 g le_rfl, he g le_rfl, add_comm h g]

theorem iterateTermM_mono_height (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (hinc : ∀ x : M, x + 1 ≤ t.eval ![x])
    {g h : M} (hgh : g ≤ h) (x : M) :
    iterateTermM hI1 t g x ≤ iterateTermM hI1 t h x := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hgh
  rw [add_comm g d, iterateTermM_add]
  exact le_self_add.trans (iterateTermM_growth hI1 t hinc d _)

end Pigeonhole_Principle
