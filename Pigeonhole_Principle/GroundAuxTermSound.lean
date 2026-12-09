module

public import Pigeonhole_Principle.GroundAuxSource
public import Pigeonhole_Principle.GroundLocalTuples

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundCode

universe u
variable {M : Type u} [ExpArith M] (h0 : ModelsISigma 0 M ∅) (X : Set M) (K : ℕ)

structure TermRules (k : M) (X : Set M) : Prop where
  var (m x e : M) : termIntro X k m (GroundCode.node 0 x) e (rowAt e x) (x<m) (x<m)
  zero (m e : M) : termIntro X k m (GroundCode.node 1 0) e (lit 0) True True
  one (m e : M) : termIntro X k m (GroundCode.node 2 0) e (lit 1) True True
  add (m x y e a b : M) : termIntro X k m (GroundCode.node 3 (mPair x y)) e (app 0 a b)
    (GT X m x ∧ GT X m y) (VT X m x e a ∧ VT X m y e b)
  mul (m x y e a b : M) : termIntro X k m (GroundCode.node 4 (mPair x y)) e (app 1 a b)
    (GT X m x ∧ GT X m y) (VT X m x e a ∧ VT X m y e b)
  exp (m x e a : M) : termIntro X k m (GroundCode.node 5 x) e (app 2 a (lit 0))
    (GT X m x) (VT X m x e a)

include h0

theorem source_GT_at (i : ℕ) (x : M) (h : GT (source X K) (i:M) x) :
    ∃ t : L2Term i, x = (termKey t : M) := by
  obtain ⟨j,t,_,_,he,hx⟩ := (source_GT h0 X K _ _).mp h
  obtain rfl : i = j := Nat.cast_injective (R := M) he
  exact ⟨t,hx⟩

theorem source_VT_at (i : ℕ) (x e g : M) (h : VT (source X K) (i:M) x e g) :
    ∃ t : L2Term i, x = (termKey t : M) ∧ groundTerm (envTuple i e) t = g := by
  obtain ⟨j,t,_,_,he,hx,hy⟩ := (source_VT h0 X K _ _ _ _).mp h
  obtain rfl : i = j := Nat.cast_injective (R := M) he
  exact ⟨t,hx,hy⟩

private theorem make_G {i : ℕ} (hi : i < K) {c : M} (hc : c < (K:M)) (t : L2Term i)
    (eqc : c = (termKey t : M)) : GT (source X K) (i:M) c :=
  (source_GT h0 X K _ _).mpr ⟨i,t,hi,Nat.cast_lt.mp (eqc ▸ hc),rfl,eqc⟩

private theorem make_V {i : ℕ} (hi : i < K) {c e g : M} (hc : c < (K:M))
    (t : L2Term i) (eqc : c = (termKey t : M)) (he : groundTerm (envTuple i e) t = g) :
    VT (source X K) (i:M) c e g :=
  (source_VT h0 X K _ _ _ _).mpr ⟨i,t,hi,Nat.cast_lt.mp (eqc ▸ hc),rfl,eqc,he⟩

theorem source_term_rules : TermRules (K:M) (source X K) := by
  constructor
  · rintro m x e ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor <;> intro hx <;> obtain ⟨j,rfl⟩ := exists_fin_cast_of_lt_natCast i.val hx
    · apply make_G h0 X K i.isLt hc (.var j)
      simp [termKey,natCast_node]
    · apply make_V h0 X K i.isLt hc (.var j) _ rfl
      simp [termKey,natCast_node]
  · rintro m e ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    have hk : GroundCode.node (1:M) 0 = (termKey (L2Term.zero : L2Term i.val) : M) := by simp [termKey,natCast_node]
    exact ⟨fun _ => make_G h0 X K i.isLt hc .zero hk, fun _ => make_V h0 X K i.isLt hc .zero hk rfl⟩
  · rintro m e ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    have hk : GroundCode.node (2:M) 0 = (termKey (L2Term.one : L2Term i.val) : M) := by simp [termKey,natCast_node]
    exact ⟨fun _ => make_G h0 X K i.isLt hc .one hk, fun _ => make_V h0 X K i.isLt hc .one hk rfl⟩
  · rintro m x y e a b ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl⟩ := source_GT_at h0 X K _ _ hx
      obtain ⟨t,rfl⟩ := source_GT_at h0 X K _ _ hy
      apply make_G h0 X K i.isLt hc (.add s t)
      simp [termKey,natCast_node,natCast_pair]
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl,rfl⟩ := source_VT_at h0 X K _ _ _ _ hx
      obtain ⟨t,rfl,rfl⟩ := source_VT_at h0 X K _ _ _ _ hy
      apply make_V h0 X K i.isLt hc (.add s t) _ rfl
      simp [termKey,natCast_node,natCast_pair]
  · rintro m x y e a b ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl⟩ := source_GT_at h0 X K _ _ hx
      obtain ⟨t,rfl⟩ := source_GT_at h0 X K _ _ hy
      apply make_G h0 X K i.isLt hc (.mul s t)
      simp [termKey,natCast_node,natCast_pair]
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl,rfl⟩ := source_VT_at h0 X K _ _ _ _ hx
      obtain ⟨t,rfl,rfl⟩ := source_VT_at h0 X K _ _ _ _ hy
      apply make_V h0 X K i.isLt hc (.mul s t) _ rfl
      simp [termKey,natCast_node,natCast_pair]
  · rintro m x e a ⟨hm,hc⟩
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · intro hx
      obtain ⟨s,rfl⟩ := source_GT_at h0 X K _ _ hx
      apply make_G h0 X K i.isLt hc (.exp2 s)
      simp [termKey,natCast_node]
    · intro hx
      obtain ⟨s,rfl,rfl⟩ := source_VT_at h0 X K _ _ _ _ hx
      apply make_V h0 X K i.isLt hc (.exp2 s) _ rfl
      simp [termKey,natCast_node]

end Pigeonhole_Principle.UniversalSequence.GroundAux
