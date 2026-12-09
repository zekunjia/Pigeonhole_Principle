module

public import Pigeonhole_Principle.HierarchyBoundedClosure
public import Pigeonhole_Principle.FunctionTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem SigmaDefinable.induction {n : ℕ} {P : (Fin 1 → M) → Prop}
    (hP : SigmaDefinable n P) (hI : ModelsFirstOrderISigma n M)
    (h0 : P ![0]) (hs : ∀ x, P ![x] → P ![x + 1]) : ∀ x, P ![x] := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  have hev (x : M) : FOHolds φ (Fin.snoc a x) ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  exact fun x ↦ (hev x).mp (hI φ hφ a ((hev 0).mpr h0)
    (fun x hx ↦ (hev (x + 1)).mpr (hs x ((hev x).mp hx))) x)

def TermIterationTrace (t : L2Term 1) (g x K c : M) : Prop :=
  c < exp2 (K * (g + 1)) ∧ seqAt K c 0 = x ∧
    ∀ i < g, seqAt K c (i + 1) = t.eval ![seqAt K c i]

def TermIterationGraph (t : L2Term 1) (g x y : M) : Prop :=
  ∃ K c : M, TermIterationTrace t g x K c ∧ seqAt K c g = y

theorem termIterationTrace_delta0 (hI0 : ModelsISigma 0 M ∅) (t : L2Term 1) :
    Delta0Definable (fun v : Fin 4 → M ↦
      TermIterationTrace t (v 0) (v 1) (v 2) (v 3)) := by
  have hb : Delta0Definable (fun v : Fin 4 → M ↦
      v 3 < exp2 (v 2 * (v 0 + 1))) :=
    (Delta0Function.var 3).lt (((Delta0Function.var 2).mul
      ((Delta0Function.var 0).add (.const 1))).exp2)
  have hz : Delta0Definable (fun v : Fin 4 → M ↦ seqAt (v 2) (v 3) 0 = v 1) :=
    (Delta0Function.seq hI0 (.var 2) (.var 3) (.const 0)).eq (.var 1)
  have ht : Delta0Function (fun v : Fin 5 → M ↦ t.eval ![seqAt (v 2) (v 3) (v 4)]) := by
    exact ((TermDefinable.of_term t).delta0Function.comp
      ![fun v : Fin 5 → M ↦ seqAt (v 2) (v 3) (v 4)]
      (by intro j; fin_cases j; exact .seq hI0 (.var 2) (.var 3) (.var 4))).congr
        (fun v ↦ by congr 1; ext j; fin_cases j; rfl)
  have hs : Delta0Definable (fun v : Fin 5 → M ↦
      seqAt (v 2) (v 3) (v 4 + 1) = t.eval ![seqAt (v 2) (v 3) (v 4)]) :=
    (Delta0Function.seq hI0 (.var 2) (.var 3) ((Delta0Function.var 4).add (.const 1))).eq ht
  exact (hb.and (hz.and (hs.bounded_all (TermDefinable.var 0)))).congr
    (fun _ ↦ Iff.rfl)

theorem termIterationGraph_sigma (hI0 : ModelsISigma 0 M ∅) (t : L2Term 1) :
    SigmaDefinable 1 (fun v : Fin 3 → M ↦ TermIterationGraph t (v 0) (v 1) (v 2)) := by
  have ht : Delta0Definable (fun v : Fin 5 → M ↦
      TermIterationTrace t (v 0) (v 1) (v 3) (v 4)) :=
    ((termIterationTrace_delta0 hI0 t).reindex ![0, 1, 3, 4]).congr (fun _ ↦ Iff.rfl)
  have he : Delta0Definable (fun v : Fin 5 → M ↦ seqAt (v 3) (v 4) (v 0) = v 2) :=
    (Delta0Function.seq hI0 (.var 3) (.var 4) (.var 0)).eq (.var 2)
  exact ((ht.and he).sigma 1).ex.ex.congr (fun _ ↦ Iff.rfl)

theorem TermIterationTrace.zero (hI0 : ModelsISigma 0 M ∅) (t : L2Term 1) (x : M) :
    ∃ K c : M, TermIterationTrace t 0 x K c := by
  let K := x + 1
  have hx : x < exp2 K := lt_trans (ExpArith.lt_add_one x) (lt_exp2 _)
  obtain ⟨hb, hz, _⟩ := seqAt_append hI0 (k := K) (n := 0) (code := 0)
    (by simp [exp2_zero]) hx
  refine ⟨K, x, ?_, ?_, ?_⟩
  · simpa only [mul_zero, exp2_zero, one_mul, zero_add] using hb
  · simpa only [mul_zero, exp2_zero, one_mul, zero_add] using hz
  · intro i hi
    exact (not_lt_of_ge zero_le hi).elim

theorem TermIterationTrace.extend (hI0 : ModelsISigma 0 M ∅) {t : L2Term 1}
    {g x K c : M} (h : TermIterationTrace t g x K c) :
    ∃ J d : M, TermIterationTrace t (g + 1) x J d ∧
      (∀ i ≤ g, seqAt J d i = seqAt K c i) ∧
      seqAt J d (g + 1) = t.eval ![seqAt K c g] := by
  let v := t.eval ![seqAt K c g]
  let J := exp2 K + v + 1
  have hKJ : exp2 K < exp2 J := by
    apply lt_trans _ (lt_exp2 J)
    exact lt_of_le_of_lt (le_self_add : exp2 K ≤ exp2 K + v) (ExpArith.lt_add_one _)
  have hvJ : v < exp2 J := by
    apply lt_trans _ (lt_exp2 J)
    exact lt_of_le_of_lt (le_add_self : v ≤ exp2 K + v) (ExpArith.lt_add_one _)
  obtain ⟨r, hr, hrs⟩ :=
    (Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).exists_seq_code hI0 J (g + 1)
      (fun i _ ↦ lt_trans (seqAt_lt hI0 K c i) hKJ)
  obtain ⟨hd, hlast, hprev⟩ := seqAt_append hI0 hr hvJ
  let d := r + exp2 (J * (g + 1)) * v
  have he (i : M) (hi : i ≤ g) : seqAt J d i = seqAt K c i :=
    (hprev i (lt_add_one_iff.mpr hi)).trans (hrs i (lt_add_one_iff.mpr hi))
  refine ⟨J, d, ⟨hd, (he 0 zero_le).trans h.2.1, ?_⟩, he, hlast⟩
  intro i hi
  rcases eq_or_lt_of_le (lt_add_one_iff.mp hi) with rfl | hlt
  · rw [hlast, he i le_rfl]
  · rw [he (i + 1) (add_one_le_iff.mpr hlt), he i hlt.le, h.2.2 i hlt]

theorem exists_termIterationTrace (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g x : M) : ∃ K c : M, TermIterationTrace t g x K c := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  have hd : Delta0Definable (fun v : Fin 3 → M ↦
      TermIterationTrace t (v 0) x (v 1) (v 2)) := by
    exact ((termIterationTrace_delta0 hI0 t).comp
      ![fun v : Fin 3 → M ↦ v 0, fun _ ↦ x, fun v ↦ v 1, fun v ↦ v 2]
      (by intro j; fin_cases j; exact .var 0; exact .const x; exact .var 1; exact .var 2)).congr
        (fun _ ↦ Iff.rfl)
  have hp : SigmaDefinable 1 (fun v : Fin 1 → M ↦
      ∃ K c : M, TermIterationTrace t (v 0) x K c) :=
    (hd.sigma 1).ex.ex.congr (fun _ ↦ Iff.rfl)
  apply hp.induction hI1 (TermIterationTrace.zero hI0 t x) _ g
  intro a ha
  obtain ⟨K, c, hc⟩ := ha
  obtain ⟨J, d, hd, _, _⟩ := hc.extend hI0
  exact ⟨J, d, hd⟩

theorem TermIterationTrace.unique_prefix (hI0 : ModelsISigma 0 M ∅)
    {t : L2Term 1} {g h x K c J d : M}
    (hc : TermIterationTrace t g x K c) (hd : TermIterationTrace t h x J d) :
    ∀ i, i ≤ g → i ≤ h → seqAt K c i = seqAt J d i := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ g ∧ v 0 ≤ h → seqAt K c (v 0) = seqAt J d (v 0)) :=
    (((Delta0Function.var 0).le (.const g)).and ((Delta0Function.var 0).le (.const h))).imp
      ((Delta0Function.seq hI0 (.const K) (.const c) (.var 0)).eq
        (.seq hI0 (.const J) (.const d) (.var 0)))
  have hz : (0 : M) ≤ g ∧ 0 ≤ h → seqAt K c 0 = seqAt J d 0 :=
    fun _ ↦ hc.2.1.trans hd.2.1.symm
  have hs (i : M) (hi : i ≤ g ∧ i ≤ h → seqAt K c i = seqAt J d i)
      (hb : i + 1 ≤ g ∧ i + 1 ≤ h) : seqAt K c (i + 1) = seqAt J d (i + 1) := by
    have hig := add_one_le_iff.mp hb.1
    have hih := add_one_le_iff.mp hb.2
    rw [hc.2.2 i hig, hd.2.2 i hih, hi ⟨hig.le, hih.le⟩]
  exact fun i hig hih ↦ hp.induction hI0 hz hs i ⟨hig, hih⟩

theorem TermIterationGraph.unique (hI0 : ModelsISigma 0 M ∅)
    {t : L2Term 1} {g x y z : M}
    (hy : TermIterationGraph t g x y) (hz : TermIterationGraph t g x z) : y = z := by
  obtain ⟨K, c, hc, rfl⟩ := hy
  obtain ⟨J, d, hd, rfl⟩ := hz
  exact hc.unique_prefix hI0 hd g le_rfl le_rfl

noncomputable def iterateTermM (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g x : M) : M :=
  let ex := exists_termIterationTrace hI1 t g x
  seqAt (Classical.choose ex) (Classical.choose (Classical.choose_spec ex)) g

theorem iterateTermM_graph (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g x : M) : TermIterationGraph t g x (iterateTermM hI1 t g x) := by
  let ex := exists_termIterationTrace hI1 t g x
  exact ⟨Classical.choose ex, Classical.choose (Classical.choose_spec ex),
    Classical.choose_spec (Classical.choose_spec ex), rfl⟩

theorem termIterationGraph_iff (hI1 : ModelsFirstOrderISigma 1 M)
    (t : L2Term 1) (g x y : M) :
    TermIterationGraph t g x y ↔ iterateTermM hI1 t g x = y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  exact ⟨fun hy ↦ (iterateTermM_graph hI1 t g x).unique hI0 hy,
    fun he ↦ he ▸ iterateTermM_graph hI1 t g x⟩

theorem iterateTermM_zero (hI1 : ModelsFirstOrderISigma 1 M) (t : L2Term 1) (x : M) :
    iterateTermM hI1 t 0 x = x := by
  obtain ⟨K, c, hc, hy⟩ := iterateTermM_graph hI1 t 0 x
  exact hy.symm.trans hc.2.1

theorem iterateTermM_succ (hI1 : ModelsFirstOrderISigma 1 M) (t : L2Term 1) (g x : M) :
    iterateTermM hI1 t (g + 1) x = t.eval ![iterateTermM hI1 t g x] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨K, c, hc, hy⟩ := iterateTermM_graph hI1 t g x
  obtain ⟨J, d, hd, _, he⟩ := hc.extend hI0
  apply (termIterationGraph_iff hI1 t (g + 1) x _).mp
  exact ⟨J, d, hd, he.trans (by rw [hy])⟩

end Pigeonhole_Principle
