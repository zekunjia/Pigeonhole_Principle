module

public import Pigeonhole_Principle.CofinalEndExtension
public import Pigeonhole_Principle.BinaryHalfLength

@[expose] public section

namespace Pigeonhole_Principle.DefinableThinning

open ExpArith BinaryString

universe u
variable {M : Type u} [ExpArith M]

private def Trace (R : M → M → Prop) (x n a : M) : Prop :=
  a < exp2 n ∧ ∀ q < n, bitM a (reverseIndex n q) = 1 ↔ R x q

private theorem trace_def {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun w : Fin 3 → M ↦ Trace R (w 0) (w 1) (w 2)) := by
  have ha : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < exp2 (w 1)) :=
    .of_delta0 ((Delta0Function.var 2).lt (.exp2 (.var 1)))
  have hq : FirstOrderDefinable (fun w : Fin 4 → M ↦ w 3 < w 1) :=
    .of_delta0 ((Delta0Function.var 3).lt (.var 1))
  have hb : FirstOrderDefinable (fun w : Fin 4 → M ↦ bitM (w 2) (reverseIndex (w 1) (w 3)) = 1) :=
    .of_delta0 ((Delta0Function.bit hPA.isSigma0 (.var 2)
      ((Delta0Function.var 1).subM ((Delta0Function.var 3).add (.const 1)))).eq (.const 1))
  exact (ha.and (hq.imp (hb.iff (hR.reindex ![0,3]))).all).congr (fun _ ↦ Iff.rfl)

private theorem exists_trace (hPA : ModelsFirstOrderPA M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (x n : M) :
    ∃ a, Trace R x n a := by
  have hR' : FirstOrderDefinable (fun w : Fin 1 → M ↦ R x (reverseIndex n (w 0))) :=
    hR.comp ![fun _ ↦ x, fun w ↦ reverseIndex n (w 0)] (by
      intro i; fin_cases i
      · exact .const x
      · exact .of_delta0 ((Delta0Function.const n).subM ((Delta0Function.var 0).add (.const 1))))
  obtain ⟨a, ha, hb⟩ := CodedSkolemCover.mask_of_definable hR' hPA n
  refine ⟨a, ha, fun q hq ↦ ?_⟩
  simpa only [Matrix.cons_val_zero, reverseIndex_invol hq] using hb _ (reverseIndex_lt hq)

private theorem trace_unique (hPA : ModelsFirstOrderPA M) {R : M → M → Prop} {x n a b : M}
    (ha : Trace R x n a) (hb : Trace R x n b) : a = b := by
  apply bitmask_ext hPA.isSigma0 ha.1 hb.1
  intro k hk
  apply bitM_eq_of_one_iff hPA.isSigma0
  simpa only [reverseIndex_invol hk] using
    (ha.2 _ (reverseIndex_lt hk)).trans (hb.2 _ (reverseIndex_lt hk)).symm

private noncomputable def trunc (n m a : M) := divM a (exp2 (subM m n))

private theorem trace_prefix (hPA : ModelsFirstOrderPA M) {R : M → M → Prop} {x n m a : M}
    (hn : n ≤ m) (h : Trace R x m a) : Trace R x n (trunc n m a) := by
  have hpre := restrict_prefix hPA.isSigma0 (valid_mk hPA.isSigma0 h.1)
    (show n ≤ length (mk m a) by simpa only [length_mk hPA.isSigma0] using hn)
  have ht : value (restrict (mk m a) n) = trunc n m a := by
    simp only [restrict, value_mk hPA.isSigma0, length_mk hPA.isSigma0, trunc]
  refine ⟨by simpa only [Valid, ht, length_restrict hPA.isSigma0] using hpre.1, fun q hq ↦ ?_⟩
  have hb := hpre.2.2.2 q (by simpa only [length_restrict hPA.isSigma0] using hq)
  simp only [bit, ht, length_restrict hPA.isSigma0, value_mk hPA.isSigma0, length_mk hPA.isSigma0] at hb
  rw [hb]
  exact h.2 _ (hq.trans_le hn)

private def Often (C : UnboundedDefinableSet M) (R : M → M → Prop) (n a : M) : Prop :=
  ∀ t, ∃ x > t, x ∈ C.support ∧ Trace R x n a

private theorem often_def (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ Often C R (w 0) (w 1)) := by
  have ht : FirstOrderDefinable (fun w : Fin 4 → M ↦ w 2 < w 3) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 3))
  exact (ht.and ((C.definable.reindex ![3]).and ((trace_def hR hPA).reindex ![3,0,1]))).ex.all.congr
    (fun _ ↦ Iff.rfl)

private theorem often_exists (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M)
    (n : M) : ∃ a, Often C R n a := by
  have htr : FirstOrderDefinable (fun w : Fin 2 → M ↦ Trace R (w 0) n (w 1)) :=
    (trace_def hR hPA).comp ![fun w ↦ w 0, fun _ ↦ n, fun w ↦ w 1] (by
      intro i; fin_cases i; exact .var 0; exact .const n; exact .var 1)
  obtain ⟨a, _, h⟩ := ((C.definable.reindex ![0]).and htr).regularity hPA (exp2 n) (by
    intro z
    obtain ⟨x,hx,hc⟩ := C.unbounded z
    obtain ⟨a,ha⟩ := exists_trace hPA hR x n
    exact ⟨x,hx,a,ha.1,hc,ha⟩)
  exact ⟨a,h⟩

private def LeastPattern (C : UnboundedDefinableSet M) (R : M → M → Prop) (n a : M) : Prop :=
  Often C R n a ∧ ∀ b < a, ¬ Often C R n b

private theorem least_def (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ LeastPattern C R (w 0) (w 1)) := by
  have ht : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < w 1) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 1))
  have ho := often_def C hR hPA
  exact (ho.and (ht.imp ((ho.reindex ![0,2]).not)).all).congr (fun _ ↦ Iff.rfl)

private theorem least_exists (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M)
    (n : M) : ∃ a, LeastPattern C R n a := by
  have hp : FirstOrderDefinable (fun w : Fin 1 → M ↦ Often C R n (w 0)) :=
    (often_def C hR hPA).comp ![fun _ ↦ n, fun w ↦ w 0] (by
      intro i; fin_cases i; exact .const n; exact .var 0)
  exact hp.exists_least hPA (often_exists C hR hPA n)

private theorem often_extend (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M)
    {n m a : M} (hn : n ≤ m) (ha : Often C R n a) :
    ∃ b, Often C R m b ∧ trunc n m b = a := by
  have htr : FirstOrderDefinable (fun w : Fin 1 → M ↦ Trace R (w 0) n a) :=
    (trace_def hR hPA).comp ![fun w ↦ w 0, fun _ ↦ n, fun _ ↦ a] (by
      intro i; fin_cases i; exact .var 0; exact .const n; exact .const a)
  let fiber : UnboundedDefinableSet M := ⟨{x | x ∈ C.support ∧ Trace R x n a}, C.definable.and htr, ha⟩
  obtain ⟨b,hb⟩ := often_exists fiber hR hPA m
  obtain ⟨x,_,hx,hx'⟩ := hb 0
  refine ⟨b, fun t ↦ ?_, trace_unique hPA (trace_prefix hPA hn hx') hx.2⟩
  obtain ⟨y,hy,hcy,hby⟩ := hb t
  exact ⟨y,hy,hcy.1,hby⟩

private theorem least_prefix (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M)
    {n m a b : M} (hn : n ≤ m) (ha : LeastPattern C R n a) (hb : LeastPattern C R m b) :
    trunc n m b = a := by
  have hp : Often C R n (trunc n m b) := fun t ↦ by
    obtain ⟨x,hx,hcx,ht⟩ := hb.1 t
    exact ⟨x,hx,hcx,trace_prefix hPA hn ht⟩
  obtain ⟨d,hd,hda⟩ := often_extend C hR hPA hn ha.1
  apply le_antisymm _ (le_of_not_gt (fun h ↦ ha.2 _ h hp))
  have hbd : b ≤ d := le_of_not_gt (fun h ↦ hb.2 _ h hd)
  exact hda ▸ divM_mono_left hPA.isSigma0 (exp2_pos _) hbd

private def Candidate (C : UnboundedDefinableSet M) (R : M → M → Prop) (n x : M) : Prop :=
  n < x ∧ x ∈ C.support ∧ ∃ a, LeastPattern C R n a ∧ Trace R x n a

private def Chosen (C : UnboundedDefinableSet M) (R : M → M → Prop) (n x : M) : Prop :=
  Candidate C R n x ∧ ∀ y < x, ¬ Candidate C R n y

private theorem candidate_def (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ Candidate C R (w 0) (w 1)) := by
  have hlt : FirstOrderDefinable (fun w : Fin 2 → M ↦ w 0 < w 1) :=
    .of_delta0 ((Delta0Function.var 0).lt (.var 1))
  have hp := ((least_def C hR hPA).reindex ![(0 : Fin 3),2]).and ((trace_def hR hPA).reindex ![1,0,2])
  exact (hlt.and ((C.definable.reindex ![1]).and hp.ex)).congr (fun _ ↦ Iff.rfl)

private theorem chosen_def (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun w : Fin 2 → M ↦ Chosen C R (w 0) (w 1)) := by
  have hc := candidate_def C hR hPA
  have hl : FirstOrderDefinable (fun w : Fin 3 → M ↦ w 2 < w 1) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 1))
  exact (hc.and (hl.imp (hc.reindex ![0,2]).not).all).congr (fun _ ↦ Iff.rfl)

private theorem chosen_exists (C : UnboundedDefinableSet M) {R : M → M → Prop}
    (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) (hPA : ModelsFirstOrderPA M)
    (n : M) : ∃ x, Chosen C R n x := by
  have hc : FirstOrderDefinable (fun w : Fin 1 → M ↦ Candidate C R n (w 0)) :=
    (candidate_def C hR hPA).comp ![fun _ ↦ n, fun w ↦ w 0] (by
      intro i; fin_cases i; exact .const n; exact .var 0)
  obtain ⟨a,ha⟩ := least_exists C hR hPA n
  obtain ⟨x,hx,hcx,htr⟩ := ha.1 n
  exact hc.exists_least hPA ⟨x,hx,hcx,a,ha,htr⟩

private theorem chosen_unique {C : UnboundedDefinableSet M} {R : M → M → Prop} {n x y : M}
    (hx : Chosen C R n x) (hy : Chosen C R n y) : x = y :=
  le_antisymm (le_of_not_gt (fun h ↦ hx.2 _ h hy.1)) (le_of_not_gt (fun h ↦ hy.2 _ h hx.1))

theorem stable_thinning (hPA : ModelsFirstOrderPA M) (C : UnboundedDefinableSet M)
    (R : M → M → Prop) (hR : FirstOrderDefinable (fun w : Fin 2 → M ↦ R (w 0) (w 1))) :
    ∃ D : UnboundedDefinableSet M, D.support ⊆ C.support ∧
      ∀ n : M, ∃ t : M, ∀ x ∈ D.support, t ≤ x → ∀ x' ∈ D.support, t ≤ x' →
        ∀ q < n, R x q ↔ R x' q := by
  have hs := chosen_def C hR hPA
  let D : UnboundedDefinableSet M := {
    support := {x | ∃ n, Chosen C R n x}
    definable := ((hs.reindex ![1,0]).ex).congr (fun _ ↦ Iff.rfl)
    unbounded := fun n ↦ by
      obtain ⟨x,hx⟩ := chosen_exists C hR hPA n
      exact ⟨x,hx.1.1,n,hx⟩ }
  refine ⟨D, fun _ ⟨_,hx⟩ ↦ hx.1.2.1, fun n ↦ ?_⟩
  obtain ⟨t,ht⟩ := hs.uniformBound hPA n (fun i _ ↦ chosen_exists C hR hPA i)
  obtain ⟨a,ha⟩ := least_exists C hR hPA n
  have agree {x : M} (hx : x ∈ D.support) (hxt : t ≤ x) : Trace R x n a := by
    obtain ⟨m,hm⟩ := hx
    have hnm : n ≤ m := by
      apply le_of_not_gt
      intro hmn
      obtain ⟨y,hy,hmy⟩ := ht m hmn
      have he : x = y := chosen_unique hm hmy
      exact hy.not_ge (he ▸ hxt)
    obtain ⟨b,hb,htr⟩ := hm.1.2.2
    exact (least_prefix C hR hPA hnm ha hb) ▸ trace_prefix hPA hnm htr
  exact ⟨t, fun _ hx htx _ hx' htx' q hq ↦
    ((agree hx htx).2 q hq).symm.trans ((agree hx' htx').2 q hq)⟩

end Pigeonhole_Principle.DefinableThinning
