module

public import Pigeonhole_Principle.SeparatorFrames

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open ExpArith

universe u
variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

def Image₃ (e : M → N) (R : M → M → M → Prop) (j x a : N) : Prop :=
  ∃ j' x' a', e j' = j ∧ e x' = x ∧ e a' = a ∧ R j' x' a'

omit [ExpArith M] [ExpArith N] in
theorem image_or {e : M → N} {A B : M → M → M → Prop} (j x a : N) :
    Image₃ e (fun j x a ↦ A j x a ∨ B j x a) j x a ↔ Image₃ e A j x a ∨ Image₃ e B j x a := by
  constructor
  · rintro ⟨j',x',a',rfl,rfl,rfl,ha|hb⟩
    · exact .inl ⟨_,_,_,rfl,rfl,rfl,ha⟩
    · exact .inr ⟨_,_,_,rfl,rfl,rfl,hb⟩
  · rintro (⟨j',x',a',rfl,rfl,rfl,h⟩ | ⟨j',x',a',rfl,rfl,rfl,h⟩)
    · exact ⟨_,_,_,rfl,rfl,rfl,.inl h⟩
    · exact ⟨_,_,_,rfl,rfl,rfl,.inr h⟩

omit [ExpArith M] [ExpArith N] [ExpArith P] in
theorem image_comp {e : M → N} {f : N → P} (R : M → M → M → Prop) (j x a : P) :
    Image₃ f (Image₃ e R) j x a ↔ Image₃ (f ∘ e) R j x a := by
  constructor
  · rintro ⟨j',x',a',rfl,rfl,rfl,i,u,v,rfl,rfl,rfl,h⟩
    exact ⟨i,u,v,rfl,rfl,rfl,h⟩
  · rintro ⟨i,u,v,rfl,rfl,rfl,h⟩
    exact ⟨e i,e u,e v,rfl,rfl,rfl,i,u,v,rfl,rfl,rfl,h⟩

theorem map_tag {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (hM : ModelsISigma 0 M ∅)
    (hN : ModelsISigma 0 N ∅) (z j x a : M) :
    e (tag z j x a) = tag (e z) (e j) (e x) (e a) := by simp only [tag, he.map_mPair hM hN]

theorem tagged_image {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (hend : InitialImage e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) (S : M → Prop) (z : M) (j x a : N) :
    (∃ b, e b = tag (e z) j x a ∧ S b) ↔ Image₃ e (fun j x a ↦ S (tag z j x a)) j x a := by
  constructor
  · rintro ⟨b,hb,hs⟩
    have h₁ := le_mPair_right hN (e z) (mPair j (mPair x a))
    have h₂ := le_mPair_right hN j (mPair x a)
    obtain ⟨v,hv⟩ := hend b j (hb ▸ ((le_mPair_left hN _ _).trans h₁))
    obtain ⟨u,hu⟩ := hend b x (hb ▸ ((le_mPair_left hN _ _).trans (h₂.trans h₁)))
    obtain ⟨w,hw⟩ := hend b a (hb ▸ ((le_mPair_right hN _ _).trans (h₂.trans h₁)))
    subst j; subst x; subst a
    have hh := he.injective (hb.trans (map_tag he hM hN ..).symm)
    exact ⟨v,u,w,rfl,rfl,rfl,by simpa only [← hh] using hs⟩
  · rintro ⟨v,u,w,rfl,rfl,rfl,hs⟩
    exact ⟨_,map_tag he hM hN ..,hs⟩

theorem image_of_elementary_bounded {e : M → N} (he : IsFirstOrderElementary e)
    (hend : InitialImage e) (occ : FOFormula 1) (bound : M)
    (bounded : ∀ q : M, FOHolds occ ![q] → q < bound) (q : N) :
    FOHolds occ ![q] ↔ ∃ b, e b = q ∧ FOHolds occ ![b] := by
  let θ : FOFormula 1 := (L2Formula.imp (occ.renameVars ![(1 : Fin 2)]) (.lt (.var 1) (.var 0))).all
  have sem {A : Type u} [ExpArith A] (a : A) :
      FOHolds θ ![a] ↔ ∀ u : A, FOHolds occ ![u] → u < a := by
    have hv (i : A) : (Fin.snoc ![a] i) ∘ ![(1 : Fin 2)] = ![i] := by ext k; fin_cases k; rfl
    simp only [θ,FOHolds,L2Formula.holds_all,L2Formula.holds_imp,L2Formula.holds_renameVars,hv,
      L2Formula.holds_lt,L2Term.eval_var]
    rfl
  have single (b : M) : e ∘ ![b] = ![e b] := by ext k; fin_cases k; rfl
  have hn := (he θ ![bound]).mp ((sem bound).mpr bounded)
  rw [single] at hn
  have old (b : M) : FOHolds occ ![b] ↔ FOHolds occ ![e b] := by
    simpa only [single] using he occ ![b]
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := hend bound q ((sem (e bound)).mp hn q h).le
    exact ⟨b,rfl,(old b).mpr h⟩
  · rintro ⟨b,rfl,h⟩
    exact (old b).mp h

theorem elementary_tags {e : M → N} (he : IsFirstOrderElementary e) (hend : InitialImage e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) (occ : FOFormula 1)
    (s : CodedList M) (enum : ∀ q, FOHolds occ ![q] ↔ s.Occurs q) (z : M) (j x a : N) :
    FOHolds occ ![tag (e z) j x a] ↔ Image₃ e (fun j x a ↦ FOHolds occ ![tag z j x a]) j x a := by
  have bd q (h : FOHolds occ ![q]) : q < exp2 s.width := by
    obtain ⟨i,_,rfl⟩ := (enum q).mp h
    exact seqAt_lt hM ..
  exact (image_of_elementary_bounded he hend occ _ bd _).trans
    (tagged_image (he.sigma 0) hend hM hN _ z j x a)

end Pigeonhole_Principle.SeparatorDiagonal
