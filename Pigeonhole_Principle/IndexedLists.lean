module

public import Pigeonhole_Principle.GroundConsistencySearch
public import Pigeonhole_Principle.SeparatorEndMaps
public import Pigeonhole_Principle.UniformBoundedTransfer

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered

open ExpArith SeparatorDiagonal
universe u
variable {M N : Type u} [ExpArith M] [ExpArith N]

def Indexed (s : CodedList M) : Prop :=
  ∀ i < s.len, mUnpair1 (seqAt s.width s.data i) = i

def At (s : CodedList M) (i x : M) : Prop :=
  i < s.len ∧ seqAt s.width s.data i = x

noncomputable def tab (h0 : ModelsISigma 0 M ∅) (l : M) {f : M → M}
    (hf : Delta0Function (fun w : Fin 1 → M ↦ f (w 0))) : CodedList M :=
  let h := hf.exists_interval_code h0 l
  ⟨l,h.choose,h.choose_spec.choose⟩

private theorem tab_entry (h0 : ModelsISigma 0 M ∅) (l : M) {f : M → M}
    (hf : Delta0Function (fun w : Fin 1 → M ↦ f (w 0))) {i : M} (h : i < l) :
    seqAt (tab h0 l hf).width (tab h0 l hf).data i = f i :=
  (hf.exists_interval_code h0 l).choose_spec.choose_spec.2 i h

noncomputable def encode_list (h0 : ModelsISigma 0 M ∅) (s : CodedList M) : CodedList M :=
  tab h0 s.len (f := fun i ↦ mPair i (seqAt s.width s.data i))
    (.pair h0 (.var 0) (.seq h0 (.const _) (.const _) (.var 0)))

noncomputable def decode_list (h0 : ModelsISigma 0 M ∅) (s : CodedList M) : CodedList M :=
  tab h0 s.len (f := fun i ↦ mUnpair2 (seqAt s.width s.data i))
    (.unpairRight h0 (.seq h0 (.const _) (.const _) (.var 0)))

@[simp] theorem encode_len (h0 : ModelsISigma 0 M ∅) (s : CodedList M) :
    (encode_list h0 s).len = s.len := rfl

@[simp] theorem decode_len (h0 : ModelsISigma 0 M ∅) (s : CodedList M) :
    (decode_list h0 s).len = s.len := rfl

theorem encode_entry (h0 : ModelsISigma 0 M ∅) (s : CodedList M) {i : M} (hi : i < s.len) :
    seqAt (encode_list h0 s).width (encode_list h0 s).data i = mPair i (seqAt s.width s.data i) :=
  tab_entry h0 s.len _ hi

theorem decode_entry (h0 : ModelsISigma 0 M ∅) (s : CodedList M) {i : M} (hi : i < s.len) :
    seqAt (decode_list h0 s).width (decode_list h0 s).data i = mUnpair2 (seqAt s.width s.data i) :=
  tab_entry h0 s.len _ hi

theorem encode_indexed (h0 : ModelsISigma 0 M ∅) (s : CodedList M) : Indexed (encode_list h0 s) := by
  intro i hi
  rw [encode_entry h0 s hi,mUnpair1_mPair h0]

theorem occurs_pair_decode (h0 : ModelsISigma 0 M ∅) {s : CodedList M}
    (hs : Indexed s) (i x : M) : s.Occurs (mPair i x) ↔ At (decode_list h0 s) i x := by
  constructor
  · rintro ⟨j,hj,e⟩
    have eq := hs j hj
    rw [e,mUnpair1_mPair h0] at eq
    subst j
    exact ⟨hj,(decode_entry h0 s hj).trans (e ▸ mUnpair2_mPair h0 ..)⟩
  · rintro ⟨hi,e⟩
    refine ⟨i,hi,?_⟩
    rw [decode_entry h0 s hi] at e
    simpa only [hs i hi,e] using (mPair_mUnpair h0 (seqAt s.width s.data i)).symm

theorem decode_prefix (h0 : ModelsISigma 0 M ∅) {s t : CodedList M} (hs : Indexed s)
    (ht : (decode_list h0 s).Prefix t) : s.Prefix (encode_list h0 t) := by
  refine ⟨ht.1,fun i hi ↦ ?_⟩
  rw [encode_entry h0 t (hi.trans_le ht.1),ht.2 i hi,decode_entry h0 s hi]
  simpa only [hs i hi] using mPair_mUnpair h0 (seqAt s.width s.data i)

noncomputable def encodeTest : UniformBoundedPredicate.{u} 5 :=
  (UniformBoundedPredicate.eq (UniformBoundedFunction.seq (.var 1) (.var 2) (.var 5))
    ((UniformBoundedFunction.var 5).pair (UniformBoundedFunction.seq (.var 3) (.var 4) (.var 5)))).allBound (.var 0)

theorem eval_encodeTest (v : Fin 5 → M) : encodeTest.eval v ↔
    ∀ i < v 0, seqAt (v 1) (v 2) i = mPair i (seqAt (v 3) (v 4) i) := by
  simp only [encodeTest,UniformBoundedPredicate.eval_allBound,UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_seq,UniformBoundedFunction.eval_var,UniformBoundedFunction.eval_pair]
  rfl

theorem occurs_mapped_encode {k : ℕ} {f : M → N} (h0 : ModelsISigma 0 M ∅)
    (hN : ModelsISigma 0 N ∅) (elem : IsSigmaElementary k f) (t : CodedList M) (i x : N) :
    ((encode_list h0 t).map f).Occurs (mPair i x) ↔ At (t.map f) i x := by
  let s := encode_list h0 t
  let v : Fin 5 → M := ![t.len,s.width,s.data,t.width,t.data]
  have hp := (encodeTest.holds_iff h0 v).mpr ((eval_encodeTest v).mpr (fun j hj ↦ encode_entry h0 t hj))
  have hn := (eval_encodeTest (f ∘ v)).mp ((encodeTest.holds_iff hN _).mp ((elem.delta0 encodeTest.delta0 v).mp hp))
  constructor
  · rintro ⟨j,hj,eq⟩
    have pair := mPair_injective hN ((hn j hj).symm.trans eq)
    obtain ⟨rfl,hv⟩ := pair
    exact ⟨hj,hv⟩
  · rintro ⟨hi,hv⟩
    exact ⟨i,hi,(hn i hi).trans (congrArg (mPair i) hv)⟩

end Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
