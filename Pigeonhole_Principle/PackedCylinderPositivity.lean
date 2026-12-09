module

public import Pigeonhole_Principle.CompatibleCylinderTower
public import Pigeonhole_Principle.RowRefinement

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith CodedUltrapower

variable {M : Type*} [ExpArith M]

def maskSet (T : PackedShape M) (a : M) : Set M := {x | x < T.size ∧ bitM a x = 1}

def members (T : PackedShape M) (a : M) : Set {x : M // x < T.size} :=
  {x | bitM a x.val = 1}

theorem pos_append_preimage (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : M) (hN : 0 < N) (X : Set M) :
    (T.append hI0 N A hN).Pos {z | z < T.size*N ∧ modM z T.size ∈ X} ↔ T.Pos X := by
  let F := radixFibers hI0 T.size N T.size_pos
  constructor
  · intro h
    have he : T.Pos {x | modM x T.size ∈ X} := by
      apply PositiveTree.eraseLast hI0 hN (F := F.mask) (h := h)
      intro x z hz hf hx
      change modM x T.size ∈ X
      rw [← (F.bits x z hz).mp hf]
      exact hx.2
    apply (T.bounded _ he).mono
    intro x hx
    have hx' : modM x T.size ∈ X := hx.1
    rwa [modM_of_lt hx.2] at hx'
  · intro h
    apply (T.bounded X h).snoc (W := F.mask) (m := 0) F.definable
    intro x hx
    refine ⟨F.bound x, by simp only [pow_zero,one_mul,F.card]; exact le_rfl, ?_⟩
    intro z hz hf
    exact ⟨hf,hz,by rw [(F.bits x z hz).mp hf, modM_of_lt hx.2]; exact hx.1⟩

noncomputable def projection (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N : M) : IndexProjection T.size (T.size*N) where
  value := fun z ↦ modM z T.size
  definable := Thinning.delta0_remainder hI0 (.var 0) (.const T.size)
  bound := fun _ _ ↦ modM_lt hI0 T.size_pos

theorem projection_surjective (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N : M) (hN : 0 < N) : Function.Surjective (T.projection hI0 N).index := by
  intro x
  have h : x.val < T.size*N := by simpa using (radix_child_lt x.property hN)
  exact ⟨⟨x.val,h⟩, Subtype.ext (modM_of_lt x.property)⟩

theorem exists_pull_mask (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : M) (hN : 0 < N) (a : M) :
    let V := T.append hI0 N A hN
    ∃ b < exp2 V.size, V.members b = (T.projection hI0 N).index ⁻¹' T.members a ∧
      (V.Pos (V.maskSet b) ↔ T.Pos (T.maskSet a)) := by
  let V := T.append hI0 N A hN
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ bitM a (modM (v 0) T.size) = 1) :=
    (Delta0Function.bit hI0 (.const a) (T.projection hI0 N).definable).eq (.const 1)
  obtain ⟨b,hb,hs⟩ := hd.exists_bitmask hI0 V.size
  refine ⟨b,hb,?_,?_⟩
  · ext z
    exact hs z.val z.property
  · have he : V.maskSet b = {z | z < T.size*N ∧ modM z T.size ∈ T.maskSet a} := by
      ext z
      change (z < V.size ∧ bitM b z = 1) ↔ z < V.size ∧
        modM z T.size < T.size ∧ bitM a (modM z T.size) = 1
      constructor
      · rintro ⟨hz,hbz⟩
        exact ⟨hz,modM_lt hI0 T.size_pos,(hs z hz).mp hbz⟩
      · rintro ⟨hz,_,ha⟩
        exact ⟨hz,(hs z hz).mpr ha⟩
    rw [he]
    exact T.pos_append_preimage hI0 N A hN _

theorem exists_deciding_mask (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (hS : ∀ j, 2 ≤ T.S j) (a : M) (ha : T.Pos (T.maskSet a)) (b : M) :
    ∃ c, T.Pos (T.maskSet c) ∧ T.members c ⊆ T.members a ∧
      (T.members c ⊆ T.members b ∨ T.members c ⊆ (T.members b)ᶜ) := by
  let f : M → M := bitM b
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) := .bit hI0 (.const b) (.var 0)
  obtain ⟨k,_,hk⟩ := ha.exists_monochromatic hI0 (show 0 < (2 : M) from zero_lt_two) hS f hf
    (fun x ↦ lt_of_le_of_lt (bitM_le_one hI0 b x) one_lt_two)
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ bitM a (v 0) = 1 ∧ f (v 0) = k) :=
    ((Delta0Function.bit hI0 (.const a) (.var 0)).eq (.const 1)).and (hf.eq (.const k))
  obtain ⟨c,_,hc⟩ := hd.exists_bitmask hI0 T.size
  refine ⟨c,?_,fun x hx ↦ ((hc x.val x.property).mp hx).1,?_⟩
  · apply hk.mono
    intro x hx
    exact ⟨hx.1.1,(hc x hx.1.1).mpr ⟨hx.1.2,hx.2⟩⟩
  · by_cases h : k = 1
    · exact Or.inl (fun x hx ↦ ((hc x.val x.property).mp hx).2.trans h)
    · exact Or.inr (fun x hx hb ↦ h (((hc x.val x.property).mp hx).2.symm.trans hb))

end Pigeonhole_Principle.RandomBlock.PackedShape
