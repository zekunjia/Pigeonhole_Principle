module

public import Pigeonhole_Principle.FirstOrderDefinableFunctions
public import Pigeonhole_Principle.CertifiedTableExactness
public import Pigeonhole_Principle.UnpairDefinability

@[expose] public section

namespace Pigeonhole_Principle.CodedSkolemCover

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

theorem mask_of_definable {P : (Fin 1 → M) → Prop} (hP : FirstOrderDefinable P)
    (hPA : ModelsFirstOrderPA M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] := by
  have hb : FirstOrderDefinable (fun w : Fin 2 → M ↦ w 1 < exp2 (w 0)) :=
    .of_delta0 ((Delta0Function.var 1).lt (.exp2 (.var 0)))
  have hx : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < w 0) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 0))
  have hk : FirstOrderDefinable (fun w : Fin 3 → M ↦ bitM (w 1) (w 2) = 1) :=
    .of_delta0 ((Delta0Function.bit hPA.isSigma0 (.var 1) (.var 2)).eq (.const 1))
  have hp : FirstOrderDefinable (fun w : Fin 3 → M ↦ P ![w 2]) :=
    (hP.reindex ![2]).congr (fun _ ↦ iff_of_eq (congrArg P (by ext i; fin_cases i; rfl)))
  have hprop : FirstOrderDefinable (fun w : Fin 1 → M ↦
      ∃ A < exp2 (w 0), ∀ x < w 0, bitM A x = 1 ↔ P ![x]) :=
    (hb.and (hx.imp (hk.iff hp)).all).ex.congr (fun _ ↦ Iff.rfl)
  apply hprop.induction hPA ?_ ?_ a
  · exact ⟨0, exp2_pos _, fun x hx ↦ (not_lt_of_ge zero_le hx).elim⟩
  · intro x ih
    obtain ⟨A, hA, hbits⟩ := ih
    have hA' : A < exp2 (x + 1) := hA.trans (exp2_strictMono (ExpArith.lt_add_one x))
    have hzero := bitM_eq_zero_of_bound hA (le_refl x)
    by_cases h : P ![x]
    · obtain ⟨hbound, hset, hold⟩ := bitM_add_exp2 hPA.isSigma0 (ExpArith.lt_add_one x) hA' hzero
      refine ⟨_, hbound, fun i hi ↦ ?_⟩
      obtain hil | rfl := lt_or_eq_of_le (lt_add_one_iff.mp hi)
      · rw [hold _ hil.ne]
        exact hbits _ hil
      · exact ⟨fun _ ↦ h, fun _ ↦ hset⟩
    · refine ⟨A, hA', fun i hi ↦ ?_⟩
      obtain hil | rfl := lt_or_eq_of_le (lt_add_one_iff.mp hi)
      · exact hbits _ hil
      · simp [h, hzero]

theorem graph_mask_of_definable (hPA : ModelsFirstOrderPA M) {G : M → M → Prop}
    (hg : FirstOrderDefinable (fun w : Fin 2 → M ↦ G (w 0) (w 1))) {d b : M}
    (hrect : ∀ {x y}, G x y → x < d ∧ y < b) :
    ∃ A : M, ∀ x y : M, bitM A (mPair x y) = 1 ↔ G x y := by
  let q := (d + b) * (d + b + 1) + 2*b + 1
  have hp : FirstOrderDefinable (fun w : Fin 1 → M ↦ G (mUnpair1 (w 0)) (mUnpair2 (w 0))) :=
    hg.comp ![fun w ↦ mUnpair1 (w 0), fun w ↦ mUnpair2 (w 0)] (by
      intro i; fin_cases i
      · exact .of_delta0 (Delta0Function.unpair1 hPA.isSigma0)
      · exact .of_delta0 (Delta0Function.unpair2 hPA.isSigma0))
  obtain ⟨A, ha, hA⟩ := mask_of_definable hp hPA q
  have small {x y : M} (hx : x < d) (hy : y < b) : mPair x y < q := by
    apply lt_of_le_of_lt (mPair_le_polynomial hPA.isSigma0 x y)
    apply lt_of_le_of_lt _ (ExpArith.lt_add_one _)
    gcongr
  refine ⟨A, fun x y ↦ ?_⟩
  by_cases hxy : mPair x y < q
  · simpa only [Matrix.cons_val_zero, mUnpair1_mPair hPA.isSigma0, mUnpair2_mPair hPA.isSigma0]
      using hA _ hxy
  · constructor
    · intro h; exact (hxy (lt_bound_of_bitM_one ha h)).elim
    · intro h; exact (hxy (small (hrect h).1 (hrect h).2)).elim

structure Approx (d b : M) where
  graph : M → M → Prop
  definable : FirstOrderDefinable (fun w : Fin 2 → M ↦ graph (w 0) (w 1))
  bounds : ∀ {x y}, graph x y → x < d ∧ y < b
  functional : ∀ {x y z}, graph x y → graph x z → y = z
  injective : ∀ {x z y}, graph x y → graph z y → x = z

private def LeastPreimage (F : M → M) (x t : M) : Prop :=
  F t = x ∧ ∀ i < t, F i ≠ x

private theorem leastPreimage_definable (F : M → M)
    (hF : FirstOrderFunction (fun w : Fin 1 → M ↦ F (w 0))) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ LeastPreimage F (w 0) (w 1)) := by
  have heq : FirstOrderDefinable (fun w : Fin 2 → M ↦ F (w 1) = w 0) :=
    (FirstOrderDefinable.reindex hF ![1,0]).congr (fun _ ↦ Iff.rfl)
  have hi : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < w 1) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 1))
  have hq : FirstOrderDefinable (fun w : Fin 3 → M ↦ F (w 2) = w 0) :=
    (FirstOrderDefinable.reindex hF ![2,0]).congr (fun _ ↦ Iff.rfl)
  exact (heq.and (hi.imp hq.not).all).congr (fun _ ↦ Iff.rfl)

private theorem unique_least {F : M → M} {x s t : M}
    (hs : LeastPreimage F x s) (ht : LeastPreimage F x t) : s = t :=
  le_antisymm (le_of_not_gt (fun h ↦ hs.2 t h ht.1)) (le_of_not_gt (fun h ↦ ht.2 s h hs.1))

private theorem least_preimage_exists (F : M → M)
    (hF : FirstOrderFunction (fun w : Fin 1 → M ↦ F (w 0))) (hPA : ModelsFirstOrderPA M)
    (t : M) : ∃ s ≤ t, LeastPreimage F (F t) s := by
  have hp : FirstOrderDefinable (fun w : Fin 1 → M ↦ F (w 0) = F t) :=
    (FirstOrderDefinable.specialize_last hF (F t)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨s, hs, hleast⟩ := hp.exists_least hPA ⟨t, rfl⟩
  exact ⟨s, le_of_not_gt (fun h ↦ hleast t h rfl), hs, hleast⟩

private def extendGraph {d b : M} (g : Approx d b) (F : M → M) (h : M) (x y : M) : Prop :=
  g.graph x y ∨ (x < d ∧ (¬∃ z, g.graph x z) ∧
    ∃ t < h, y = b + t ∧ LeastPreimage F x t)

private theorem extendGraph_definable {d b : M} (g : Approx d b) (F : M → M)
    (hF : FirstOrderFunction (fun w : Fin 1 → M ↦ F (w 0))) (h : M) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ extendGraph g F h (w 0) (w 1)) := by
  have hx : FirstOrderDefinable (fun w : Fin 2 → M ↦ w 0 < d) :=
    .of_delta0 ((Delta0Function.var 0).lt (.const d))
  have hnone : FirstOrderDefinable (fun w : Fin 2 → M ↦ ¬∃ z, g.graph (w 0) z) :=
    ((g.definable.reindex ![0,2]).ex.not).congr (fun _ ↦ Iff.rfl)
  have ht : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < h) :=
    .of_delta0 ((Delta0Function.var 2).lt (.const h))
  have heq : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 1 = b + w 2) :=
    .of_delta0 ((Delta0Function.var 1).eq ((Delta0Function.const b).add (.var 2)))
  have hmin : FirstOrderDefinable (fun w : Fin 3 → M ↦ LeastPreimage F (w 0) (w 2)) :=
    ((leastPreimage_definable F hF).reindex ![0,2]).congr (fun _ ↦ Iff.rfl)
  exact (g.definable.or (hx.and (hnone.and (ht.and (heq.and hmin)).ex))).congr
    (fun _ ↦ Iff.rfl)

private def next {d b : M} (g : Approx d b) (F : M → M)
    (hF : FirstOrderFunction (fun w : Fin 1 → M ↦ F (w 0))) (h : M) : Approx d (b+h) where
  graph := extendGraph g F h
  definable := extendGraph_definable g F hF h
  bounds := by
    rintro x y (old | ⟨hd, _, t, ht, rfl, _⟩)
    · exact ⟨(g.bounds old).1, (g.bounds old).2.trans_le le_self_add⟩
    · exact ⟨hd, add_lt_add_right ht _⟩
  functional := by
    rintro x y z (old | ⟨_, hn, t, _, rfl, ht⟩) (old' | ⟨_, hn', s, _, rfl, hs⟩)
    · exact g.functional old old'
    · exact (hn' ⟨_, old⟩).elim
    · exact (hn ⟨_, old'⟩).elim
    · rw [unique_least ht hs]
  injective := by
    rintro x z y (old | ⟨_, _, t, _, hy, ht⟩) (old' | ⟨_, _, s, _, hy', hs⟩)
    · exact g.injective old old'
    · exact ((g.bounds old).2.not_ge (hy' ▸ le_self_add)).elim
    · exact ((g.bounds old').2.not_ge (hy ▸ le_self_add)).elim
    · have hts : t = s := add_left_cancel (hy.symm.trans hy')
      exact ht.1.symm.trans (hts ▸ hs.1)

private theorem new_inputs {d b : M} (g : Approx d b) (F : M → M)
    (hF : FirstOrderFunction (fun w : Fin 1 → M ↦ F (w 0))) (hPA : ModelsFirstOrderPA M)
    {h t : M} (ht : t < h) (hu : F t < d) :
    ∃ y, (next g F hF h).graph (F t) y := by
  classical
  by_cases old : ∃ y, g.graph (F t) y
  · obtain ⟨y, hy⟩ := old
    exact ⟨y, Or.inl hy⟩
  · obtain ⟨s, hs, hmin⟩ := least_preimage_exists F hF hPA t
    exact ⟨_, Or.inr ⟨hu, old, s, hs.trans_lt ht, rfl, hmin⟩⟩

def blockStart (b : ℕ → M) : ℕ → M
  | 0 => 0
  | n+1 => blockStart b n + b n

private def empty (d : M) : Approx d (0 : M) where
  graph := fun _ _ ↦ False
  definable := .falsity
  bounds := False.elim
  functional := False.elim
  injective := False.elim

private def sequence (d : M) (F : ℕ → M → M)
    (hF : ∀ i, FirstOrderFunction (fun w : Fin 1 → M ↦ F i (w 0))) (b : ℕ → M) :
    (n : ℕ) → Approx d (blockStart b n)
  | 0 => empty d
  | n+1 => next (sequence d F hF b n) (F n) (hF n) (b n)

theorem exists_coded_cover_of_skolem_ranges (hPA : ModelsFirstOrderPA M) (d : M)
    (F : ℕ → M → M) (hF : ∀ i, FirstOrderFunction (fun w : Fin 1 → M ↦ F i (w 0)))
    (b : ℕ → M) (covers : ∀ x < d, ∃ n, ∃ t < b n, F n t = x) :
    ∃ C G : ℕ → M,
      (∀ n x, bitM (C n) x = 1 ↔ ∃ y, bitM (G n) (mPair x y) = 1) ∧
      (∀ n x y, bitM (G n) (mPair x y) = 1 → x < d ∧ y < blockStart b n) ∧
      (∀ n x y z, bitM (G n) (mPair x y) = 1 → bitM (G n) (mPair x z) = 1 → y = z) ∧
      (∀ n x z y, bitM (G n) (mPair x y) = 1 → bitM (G n) (mPair z y) = 1 → x = z) ∧
      (∀ n x y, bitM (G n) (mPair x y) = 1 → bitM (G (n+1)) (mPair x y) = 1) ∧
      (∀ x < d, ∃ n, bitM (C n) x = 1) := by
  classical
  let s := sequence d F hF b
  have codes n := graph_mask_of_definable hPA (s n).definable (s n).bounds
  choose G hG using codes
  have domains (n : ℕ) : ∃ C : M, ∀ x, bitM C x = 1 ↔ ∃ y, (s n).graph x y := by
    have hd : FirstOrderDefinable (fun w : Fin 1 → M ↦ ∃ y, (s n).graph (w 0) y) :=
      (s n).definable.ex.congr (fun _ ↦ Iff.rfl)
    obtain ⟨C, hc, hC⟩ := mask_of_definable hd hPA d
    refine ⟨C, fun x ↦ ?_⟩
    by_cases hx : x < d
    · exact hC x hx
    · exact ⟨fun h ↦ (hx (lt_bound_of_bitM_one hc h)).elim,
        fun ⟨_, h⟩ ↦ (hx ((s n).bounds h).1).elim⟩
  choose C hC using domains
  refine ⟨C, G, fun n x ↦ (hC n x).trans (exists_congr fun y ↦ (hG n x y).symm),
    fun n x y h ↦ (s n).bounds ((hG n x y).mp h),
    fun n x y z h h' ↦ (s n).functional ((hG n x y).mp h) ((hG n x z).mp h'),
    fun n x z y h h' ↦ (s n).injective ((hG n x y).mp h) ((hG n z y).mp h'),
    fun n x y h ↦ (hG (n+1) x y).mpr (Or.inl ((hG n x y).mp h)), ?_⟩
  intro x hx
  obtain ⟨n, t, ht, rfl⟩ := covers x hx
  exact ⟨n+1, (hC _ _).mpr (new_inputs (s n) (F n) (hF n) hPA ht hx)⟩

end Pigeonhole_Principle.CodedSkolemCover
