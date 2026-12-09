module

public import Pigeonhole_Principle.SeparatorDiagonalOccurrence
public import Pigeonhole_Principle.CodedUltrapowerRows
public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.CertifiedTableExactness

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open ExpArith

universe u

structure CodedList (M : Type u) where
  len : M
  width : M
  data : M

variable {M : Type u} [ExpArith M]

def CodedList.Occurs (s : CodedList M) (q : M) : Prop :=
  ∃ i < s.len, seqAt s.width s.data i = q

def CodedList.Prefix (s t : CodedList M) : Prop :=
  s.len ≤ t.len ∧ ∀ i < s.len, seqAt t.width t.data i = seqAt s.width s.data i

theorem CodedList.Prefix.trans {s t v : CodedList M} (h : s.Prefix t) (k : t.Prefix v) :
    s.Prefix v := ⟨h.1.trans k.1, fun i hi ↦ (k.2 i (hi.trans_le h.1)).trans (h.2 i hi)⟩

theorem append_block (hI : ModelsISigma 0 M ∅) (s : CodedList M) (len : M)
    (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0))) :
    ∃ t : CodedList M, s.Prefix t ∧ t.len = s.len + len ∧
      ∀ q, t.Occurs q ↔ s.Occurs q ∨ ∃ i < len, f i = q := by
  classical
  let g i := if i < s.len then seqAt s.width s.data i else f (subM i s.len)
  have hg : Delta0Function (fun v : Fin 1 → M ↦ g (v 0)) :=
    .ite ((Delta0Function.var 0).lt (.const _)) (.seq hI (.const _) (.const _) (.var 0))
      (hf.comp ![fun v : Fin 1 → M ↦ subM (v 0) s.len] (by
        intro j; fin_cases j; exact (Delta0Function.var 0).subM (.const _)))
  obtain ⟨K,A,_,hA⟩ := hg.exists_interval_code hI (s.len+len)
  refine ⟨⟨s.len+len,K,A⟩, ⟨le_self_add, fun i hi ↦ ?_⟩, rfl, fun q ↦ ?_⟩
  · exact (hA i (hi.trans_le le_self_add)).trans (ite_eq_left hi)
  · constructor
    · rintro ⟨i,hi,he⟩
      have hv := (hA i hi).symm.trans he
      by_cases hs : i < s.len
      · exact .inl ⟨i,hs,(ite_eq_left hs).symm.trans hv⟩
      · have diff := add_subM_cancel (le_of_not_gt hs)
        have small : subM i s.len < len := lt_of_add_lt_add_left (diff ▸ hi)
        exact .inr ⟨_,small,(ite_eq_right hs).symm.trans hv⟩
    · rintro (⟨i,hi,he⟩ | ⟨i,hi,he⟩)
      · exact ⟨i,hi.trans_le le_self_add,(hA i (hi.trans_le le_self_add)).trans ((ite_eq_left hi).trans he)⟩
      ·
        have hlt' : s.len+i < s.len+len := add_lt_add_right hi _
        have hv := hA (s.len+i) hlt'
        refine ⟨s.len+i,hlt',hv.trans ?_⟩
        simp [g, not_lt.mpr (le_self_add : s.len ≤ s.len+i), he]

theorem tag_inj (hI : ModelsISigma 0 M ∅) {z j x a z' j' x' a' : M}
    (h : tag z j x a = tag z' j' x' a') : z = z' ∧ j = j' ∧ x = x' ∧ a = a' := by
  obtain ⟨hz,hj⟩ := mPair_injective hI h
  obtain ⟨hj,hx⟩ := mPair_injective hI hj
  exact ⟨hz,hj,mPair_injective hI hx⟩

theorem append_graph_mask (hI : ModelsISigma 0 M ∅) (s : CodedList M)
    (z j G bound : M) (small : ∀ x a, bitM G (mPair x a) = 1 → mPair x a < bound) :
    ∃ t : CodedList M, s.Prefix t ∧ ∀ j' x a,
      t.Occurs (tag z j' x a) ↔ s.Occurs (tag z j' x a) ∨ j' = j ∧ bitM G (mPair x a) = 1 := by
  classical
  let f (v : M) := if bitM G v = 1 then tag z j (mUnpair1 v) (mUnpair2 v) else tag (z+1) 0 0 0
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    .ite ((Delta0Function.bit hI (.const _) (.var 0)).eq (.const 1))
      (.pair hI (.const z) (.pair hI (.const j)
        (.pair hI (.unpairLeft hI (.var 0)) (.unpairRight hI (.var 0))))) (.const _)
  obtain ⟨t,hp,_,he⟩ := append_block hI s bound f hf
  refine ⟨t,hp,fun j' x a ↦ (he _).trans (or_congr_right ?_)⟩
  constructor
  · rintro ⟨i,_,hi⟩
    by_cases hbit : bitM G i = 1
    · have ht := tag_inj hI ((ite_eq_left hbit).symm.trans hi)
      obtain ⟨_,hj,hx,ha⟩ := ht
      refine ⟨hj.symm, ?_⟩
      rw [← hx, ← ha, mPair_mUnpair hI]
      exact hbit
    · have ht := tag_inj hI ((ite_eq_right hbit).symm.trans hi)
      exact False.elim ((ExpArith.lt_add_one z).ne ht.1.symm)
  · rintro ⟨rfl, hbit⟩
    refine ⟨_,small _ _ hbit,?_⟩
    simp only [f,ite_eq_left hbit,mUnpair1_mPair hI,mUnpair2_mPair hI]

theorem append_graph_masks (hI : ModelsISigma 0 M ∅) (s : CodedList M)
    (z : M) (blocks : List (M × M)) :
    ∃ t : CodedList M, s.Prefix t ∧ ∀ j x a, t.Occurs (tag z j x a) ↔
      s.Occurs (tag z j x a) ∨ ∃ b ∈ blocks, j = b.1 ∧ bitM b.2 (mPair x a) = 1 := by
  induction blocks generalizing s with
  | nil =>
    refine ⟨s,⟨le_rfl,fun _ _ ↦ rfl⟩,fun j x a ↦ ?_⟩
    simp
  | cons b rest ih =>
    have hb : b.2 < exp2 b.2 := lt_exp2 _
    obtain ⟨t, hst, ht⟩ := append_graph_mask hI s z b.1 b.2 b.2
      (fun _ _ h ↦ lt_bound_of_bitM_one hb h)
    obtain ⟨v, htv, hv⟩ := ih t
    refine ⟨v,hst.trans htv,fun j x a ↦ ?_⟩
    rw [hv,ht]
    constructor
    · rintro ((old | added) | ⟨b',hb',found⟩)
      · exact .inl old
      · exact .inr ⟨b,List.mem_cons_self,added⟩
      · exact .inr ⟨b',List.mem_cons_of_mem _ hb',found⟩
    · rintro (old | ⟨b',hb',found⟩)
      · exact .inl (.inl old)
      · rcases List.mem_cons.mp hb' with rfl | hrest
        · exact .inl (.inr found)
        · exact .inr ⟨b',hrest,found⟩

theorem exists_fresh_tag (hI : ModelsISigma 0 M ∅) (s : CodedList M) :
    ∃ z, ∀ j x a, ¬s.Occurs (tag z j x a) := by
  let z := exp2 s.width
  refine ⟨z,fun j x a h ↦ ?_⟩
  obtain ⟨i,_,he⟩ := h
  have small := seqAt_lt hI s.width s.data i
  rw [he] at small
  have lower : z ≤ tag z j x a := le_mPair_left hI _ _
  exact lower.not_gt small

end Pigeonhole_Principle.SeparatorDiagonal
