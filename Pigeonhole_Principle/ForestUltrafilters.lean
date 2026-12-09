module

public import Pigeonhole_Principle.PackedTableUltrafilters
public import Pigeonhole_Principle.ForwardCylinderTower
public import Pigeonhole_Principle.RandomRebase

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith CodedUltrapower CodedUltrapower.InverseThreads

universe u
variable {M : Type u} [ExpArith M]

def Projection.indexProjection {S T : PackedShape M} (P : Projection S T) :
    IndexProjection T.size S.size := ⟨P.map,P.definable,P.bounded⟩

theorem Projection.indexProjection_surj {S T : PackedShape M} (P : Projection S T) :
    Function.Surjective P.indexProjection.index := by
  intro x
  obtain ⟨y,hy,he⟩ := P.onto x.val x.property
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem Projection.pull_mask {S T : PackedShape M} (P : Projection S T)
    (hI0 : ModelsISigma 0 M ∅) (a : M) : ∃ b, S.members b = P.indexProjection.index ⁻¹' T.members a ∧
      (T.Pos (T.maskSet a) → S.Pos (S.maskSet b)) := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ bitM a (P.map (v 0)) = 1) :=
    (Delta0Function.bit hI0 (.const a) P.definable).eq (.const 1)
  obtain ⟨b,_,hs⟩ := hd.exists_bitmask hI0 S.size
  exact ⟨b,Set.ext (fun x ↦ hs x.val x.property),fun h ↦
    (P.pull _ h).mono (fun z hz ↦ ⟨hz.1,(hs z hz.1).mpr hz.2.2⟩)⟩

noncomputable def forestProjection (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) := (forget hI0 scale K L t).indexProjection

noncomputable def forestTable (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t j : ℕ) : M → M :=
  (randomBase hI0 (blockWidth L t) scale (blockWidth_pos L t)).tableAt hI0 K t j

abbrev ForestIndex (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M) (t : ℕ) :=
  {x : M // x < (forest hI0 scale K L t).size}

noncomputable def forestDown (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    {i k : ℕ} (h : i ≤ k) : ForestIndex hI0 scale K L k → ForestIndex hI0 scale K L i :=
  down (I := ForestIndex hI0 scale K L) (fun t ↦ (forestProjection hI0 scale K L t).index) h

private theorem definable_down {B : ℕ → M} (P : ∀ t, IndexProjection (B t) (B (t+1)))
    {i k : ℕ} (h : i ≤ k) : ∃ g : M → M, Delta0Function (fun v : Fin 1 → M ↦ g (v 0)) ∧
      ∀ x, g x.val = (down (I := fun n ↦ {x : M // x < B n}) (fun n ↦ (P n).index) h x).val := by
  induction h with
  | refl => exact ⟨id,.var 0,fun _ ↦ by simp only [down,Nat.leRecOn_self,id_eq]⟩
  | @step t h ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨g ∘ (P t).value,(P t).compose_definable hg,?_⟩
    intro x
    simp only [down,Nat.leRecOn_succ h,Function.comp_apply]
    exact he ((P t).index x)

private theorem shape_sizes (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M)
    (hn : ∀ j, 0 < base.N j) (hs : ∀ j, 2 ≤ base.S j)
    (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j)) (t : ℕ) :
    (∀ j, 0 < (base.tableStack hI0 K t).N j) ∧ (∀ j, 2 ≤ (base.tableStack hI0 K t).S j) := by
  induction t with
  | zero => exact ⟨hn,hs⟩
  | succ t ih =>
    have h1 : (1 : M) ≤ exp2 (K t) := by simpa using (hy t 1).le
    have h2 : (2 : M) ≤ exp2 (K t) := by simpa using (hy t 2).le
    constructor
    · intro j
      cases j using Fin.lastCases with
      | last => simpa only [tableStack,append,Fin.snoc_last] using (exp2_pos (K t*(exp2 (K t))^4))
      | cast j => simpa only [tableStack,append,Fin.snoc_castSucc] using ih.1 j
    · intro j
      cases j using Fin.lastCases with
      | last =>
        simpa only [tableStack,append,Fin.snoc_last] using h2.trans
          (show exp2 (K t) ≤ (exp2 (K t))^4 by
            simpa only [pow_one] using pow_le_pow_right' h1 (by decide : 1 ≤ 4))
      | cast j => simpa only [tableStack,append,Fin.snoc_castSucc] using ih.2 j

private theorem initial_mask (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M) :
    let T := forest hI0 scale K L 0
    ∃ a, T.Pos (T.maskSet a) := by
  let b : M := (exists_fullMask hI0 (1:M)).choose
  obtain ⟨hl,hb,hcard⟩ := (exists_fullMask hI0 (1:M)).choose_spec
  refine ⟨b,fun _ ↦ 0,fun _ _ ↦ b,fun _ ↦ .const _,hl,?_,?_⟩
  · change (1:M) ≤ scale^0 * cardMask 1 b
    simp only [pow_zero,one_mul,show cardMask 1 b = 1 from hcard,le_rfl]
  · intro i hi hbi
    exact ⟨hb i hi,hi,hbi⟩

theorem exists_forest_ultrafilters [Countable M]
    (hI0 : ModelsISigma 0 M ∅) (scale : M) (hscale : 2 ≤ scale) (K L : ℕ → M)
    (mono : Monotone K) (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j)) :
    let T := forest hI0 scale K L
    let P := forestProjection hI0 scale K L
    ∃ U : ∀ t, Ultrafilter (ForestIndex hI0 scale K L t),
      (∀ t, (P t).sourceUltrafilter (U (t+1)) = U t) ∧
      (∀ t a, (T t).members a ∈ U t → ∃ k, ∃ h : t ≤ k, ∃ b,
        (T k).Pos ((T k).maskSet b) ∧ (T k).members b ⊆ forestDown hI0 scale K L h ⁻¹' (T t).members a) ∧
      ∀ t j, j < t → ∀ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) →
        (∀ x < (T t).size, f x < exp2 (K j)) → ∃ k, ∃ h : t ≤ k, ∃ r < (exp2 (K j))^4,
          {x | seqAt (K j) (forestTable hI0 scale K L k j x.val) r =
            f (forestDown hI0 scale K L h x).val} ∈ U k := by
  classical
  let T := forest hI0 scale K L
  let I := ForestIndex hI0 scale K L
  let P := forestProjection hI0 scale K L
  let p : ∀ t, I (t+1) → I t := fun t ↦ (P t).index
  let m := fun t ↦ (T t).members
  let pos := fun t a ↦ (T t).Pos ((T t).maskSet a)
  let R := ℕ × ℕ × M
  let Good (q : R) (k : ℕ) (a : M) := ∃ h : q.2.1 ≤ k, ∃ r < (exp2 (K q.1))^4,
    ∀ x ∈ m k a, seqAt (K q.1) (forestTable hI0 scale K L k q.1 x.val) r =
      seqAt (K q.1) q.2.2 (forestDown hI0 scale K L h x).val
  have step (t : ℕ) (a : M) : ∃ b, m (t+1) b = p t ⁻¹' m t a ∧ (pos t a → pos (t+1) b) :=
    (forget hI0 scale K L t).pull_mask hI0 a
  have pull {i k : ℕ} (h : i ≤ k) (a : M) :
      ∃ b, m k b = down (I := I) p h ⁻¹' m i a ∧ (pos i a → pos k b) := by
    induction h with
    | refl => exact ⟨a,by simp only [down,Nat.leRecOn_self,Set.preimage_id],id⟩
    | step h ih =>
      obtain ⟨b,hm,hp⟩ := ih
      obtain ⟨d,he,hd⟩ := step _ b
      refine ⟨d,?_,hd ∘ hp⟩
      rw [he,hm]
      simp only [down,Nat.leRecOn_succ h]
      rfl
  have ns (t : ℕ) : (∀ j, 0 < (T t).N j) ∧ ∀ j, 2 ≤ (T t).S j :=
    shape_sizes _ hI0 K (fun _ ↦ blockWidth_pos L t) (fun _ ↦ hscale) hy t
  obtain ⟨a₀,ha₀⟩ := initial_mask hI0 scale K L
  obtain ⟨U,hU,_,hmem,hgood⟩ := CoherentTower.exists_of_forward_refinements
    (fun t ↦ (T t).size) P (fun t ↦ (forget hI0 scale K L t).indexProjection_surj) m pos step
    (by
      intro t a ha
      obtain ⟨x,hx⟩ := ha.nonempty hI0 (ns t).1
      exact ⟨⟨x,hx.1⟩,hx.2⟩)
    (fun t ↦ (T t).exists_deciding_mask hI0 (ns t).2) Good (by
      intro i a ha q
      let j := q.1
      let t := q.2.1
      let k := max (max i t) (j+1)
      have hi : i ≤ k := (Nat.le_max_left i t).trans (Nat.le_max_left _ _)
      have ht : t ≤ k := (Nat.le_max_right i t).trans (Nat.le_max_left _ _)
      have hj : j < k := Nat.le_max_right _ _
      obtain ⟨a',he,hp⟩ := pull hi a
      obtain ⟨g,hg,hgv⟩ := definable_down P ht
      let base := randomBase hI0 (blockWidth L k) scale (blockWidth_pos L k)
      obtain ⟨b,hb,hba,r,hr,hm⟩ := (base.tableStack_matches hI0 K mono hy (fun _ ↦ hscale) k j hj).refine_mask
        hI0 (base.tableAt_definable hI0 K k j) (fun x ↦ seqAt (K j) q.2.2 (g x))
        (.seq hI0 (.const _) (.const _) hg) (fun x ↦ seqAt_lt hI0 _ _ _) a' (hp ha)
      refine ⟨k,hi,b,hb,he ▸ hba,ht,r,hr,?_⟩
      intro x hx
      exact (hm x hx).trans (congrArg (seqAt (K j) q.2.2) (hgv x)))
    (t₀ := 0) a₀ ha₀
  refine ⟨U,hU,hmem,?_⟩
  intro t j _ f hf hfb
  obtain ⟨code,_,hcode⟩ := hf.exists_seq_code hI0 (K j) (T t).size hfb
  obtain ⟨k,b,_,⟨h,r,hr,he⟩,hub⟩ := hgood (j,t,code)
  refine ⟨k,h,r,hr,Filter.mem_of_superset hub ?_⟩
  intro x hx
  exact (he x hx).trans (hcode _ (forestDown hI0 scale K L h x).property)

end Pigeonhole_Principle.RandomBlock.PackedShape
