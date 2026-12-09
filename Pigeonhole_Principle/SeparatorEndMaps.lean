module

public import Pigeonhole_Principle.SeparatorCodedAppends
public import Pigeonhole_Principle.CodedIntervalExtension

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open ExpArith Randomness

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

def InitialImage (e : M → N) : Prop := ∀ a y, y ≤ e a → ∃ b, e b = y

omit [ExpArith M] in
theorem InitialImage.comp {e : M → N} {f : N → P} (hf : InitialImage f) (he : InitialImage e)
    (ord : ∀ x y, f x ≤ f y → x ≤ y) : InitialImage (f ∘ e) := by
  intro a y hy
  obtain ⟨x,rfl⟩ := hf _ y hy
  obtain ⟨b,rfl⟩ := he a x (ord _ _ hy)
  exact ⟨b,rfl⟩

def CodedList.map (s : CodedList M) (e : M → N) : CodedList N := ⟨e s.len,e s.width,e s.data⟩

theorem CodedList.occurs_map {k : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (endness : InitialImage e) (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅)
    (s : CodedList M) (q : N) :
    (s.map e).Occurs q ↔ ∃ a, e a = q ∧ s.Occurs a := by
  constructor
  · rintro ⟨i,hi,heq⟩
    obtain ⟨i,rfl⟩ := endness _ i hi.le
    exact ⟨_,(he.map_seqAt hM hN ..).trans heq, i,(he.lt_iff ..).mpr hi,rfl⟩
  · rintro ⟨_,rfl,i,hi,rfl⟩
    exact ⟨e i,(he.lt_iff ..).mp hi,(he.map_seqAt hM hN ..).symm⟩

def Edge (G x a : M) : Prop := bitM G (mPair x a) = 1

theorem edge_map {k : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) (G x a : M) :
    Edge (e G) (e x) (e a) ↔ Edge G x a := by
  simp only [Edge,← he.map_mPair hM hN, ← he.map_bit hM hN, ← he.map_one,he.injective.eq_iff]

theorem edge_in_image {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (endness : InitialImage e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) (G : M) (x a : N) :
    Edge (e G) x a ↔ ∃ x' a', e x' = x ∧ e a' = a ∧ Edge G x' a' := by
  constructor
  · intro h
    have small : mPair x a < e G := lt_bound_of_bitM_one (lt_exp2 _) h
    obtain ⟨x',rfl⟩ := endness _ x ((le_mPair_left hN _ _).trans small.le)
    obtain ⟨a',rfl⟩ := endness _ a ((le_mPair_right hN _ _).trans small.le)
    exact ⟨x',a',rfl,rfl,(edge_map he hM hN ..).mp h⟩
  · rintro ⟨x',a',rfl,rfl,h⟩
    exact (edge_map he hM hN ..).mpr h

structure RowCodes (M : Type u) [ExpArith M] where
  scale : M
  mask : ℕ → M
  compatible : ∀ n x a y b, Edge (mask n) x a → Edge (mask n) y b → (x = y ↔ a = b)
  persists : ∀ n x a, Edge (mask n) x a → Edge (mask (n+1)) x a
  cover : ∀ x < separatorDomain scale, ∃ n a, a < separatorRange scale ∧ Edge (mask n) x a

def RowCodes.fromCover {e : M → N} {j : N} (row : CodedSkolemCover.CodedCover e j) : RowCodes N where
  scale := j
  mask := row.graphCode
  compatible := by
    intro n x a x' a' hx hx'; constructor
    · rintro rfl; exact row.functional n _ _ _ hx hx'
    · rintro rfl; exact row.injective n _ _ _ hx hx'
  persists := row.persists
  cover := by
    intro x hx
    obtain ⟨n, hn⟩ := row.covers x hx
    obtain ⟨a,ha⟩ := (row.domain n x).mp hn
    exact ⟨n,a,((row.bounds n x a ha).2).trans (row.below n),ha⟩

theorem map_domain {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (j : M) :
    e (separatorDomain j) = separatorDomain (e j) := by
  simp only [separatorDomain, he.map_exp2, he.map_add,he.map_mul,he.map_one]
  have h₂ : e 2 = 2 := he.map_natCast 2
  rw [h₂]

def RowCodes.map {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (endness : InitialImage e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) (row : RowCodes M) : RowCodes N where
  scale := e row.scale
  mask := e ∘ row.mask
  compatible := by
    intro n x a x' a' h h'
    obtain ⟨x,a,rfl,rfl,hb⟩ := (edge_in_image he endness hM hN ..).mp h
    obtain ⟨x',a',rfl,rfl,hb'⟩ := (edge_in_image he endness hM hN ..).mp h'
    simpa only [he.injective.eq_iff] using row.compatible n x a x' a' hb hb'
  persists := by
    intro n x a h
    obtain ⟨x,a,rfl,rfl,hb⟩ := (edge_in_image he endness hM hN ..).mp h
    exact (edge_map he hM hN ..).mpr (row.persists n x a hb)
  cover := by
    intro x hx
    rw [←map_domain he] at hx
    obtain ⟨b,rfl⟩ := endness _ x hx.le
    obtain ⟨n,a,ha,hedge⟩ := row.cover b ((he.lt_iff ..).mpr hx)
    refine ⟨n,e a,?_,(edge_map he hM hN ..).mpr hedge⟩
    simpa only [separatorRange,he.map_exp2] using (he.lt_iff ..).mp ha

theorem RowCodes.grow (row : RowCodes M) {n k : ℕ} (h : n ≤ k) {x a : M}
    (edge : Edge (row.mask n) x a) : Edge (row.mask k) x a := by
  induction h with
  | refl => exact edge
  | step _ ih => exact row.persists _ _ _ ih

end Pigeonhole_Principle.SeparatorDiagonal
