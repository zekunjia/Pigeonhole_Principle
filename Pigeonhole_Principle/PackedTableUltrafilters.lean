module

public import Pigeonhole_Principle.PackedCylinderPositivity

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith CodedUltrapower CodedUltrapower.InverseThreads

universe u v
variable {M : Type u} [ExpArith M]

noncomputable def prefixes (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : ℕ → M) (hn : ∀ i, 0 < N i) : ℕ → PackedShape M
  | 0 => T
  | t+1 => (prefixes T hI0 N A hn t).append hI0 (N t) (A t) (hn t)

theorem prefixes_nonempty_scales (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : ℕ → M) (hn : ∀ i, 0 < N i) (hs : ∀ i, 2 ≤ A i)
    (hN : ∀ j, 0 < T.N j) (hS : ∀ j, 2 ≤ T.S j) (t : ℕ) :
    let L := prefixes T hI0 N A hn t
    (∀ j, 0 < L.N j) ∧ (∀ j, 2 ≤ L.S j) := by
  induction t with
  | zero => exact ⟨hN,hS⟩
  | succ t ih =>
    constructor
    · intro j
      cases j using Fin.lastCases with
      | last => simpa only [prefixes, append, Fin.snoc_last] using hn t
      | cast j => simpa only [prefixes, append, Fin.snoc_castSucc] using ih.1 j
    · intro j
      cases j using Fin.lastCases with
      | last => simpa only [prefixes, append, Fin.snoc_last] using hs t
      | cast j => simpa only [prefixes, append, Fin.snoc_castSucc] using ih.2 j

theorem Matches.refine_mask {T : PackedShape M} (hI0 : ModelsISigma 0 M ∅)
    {K : M} {row : M → M} (hm : T.Matches K row)
    (hr : Delta0Function (fun v : Fin 1 → M ↦ row (v 0)))
    (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hfb : ∀ x, f x < exp2 K) (a : M) (ha : T.Pos (T.maskSet a)) :
    ∃ b, T.Pos (T.maskSet b) ∧ T.members b ⊆ T.members a ∧
      ∃ j < (exp2 K)^4, ∀ x ∈ T.members b, seqAt K (row x.val) j = f x.val := by
  obtain ⟨j,hj,hkeep⟩ := hm _ ha f hf hfb
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      bitM a (v 0) = 1 ∧ seqAt K (row (v 0)) j = f (v 0)) :=
    ((Delta0Function.bit hI0 (.const a) (.var 0)).eq (.const 1)).and
      ((Delta0Function.seq hI0 (.const K) hr (.const j)).eq hf)
  obtain ⟨b,_,hs⟩ := hd.exists_bitmask hI0 T.size
  refine ⟨b,?_,fun x hx ↦ ((hs x.val x.property).mp hx).1,j,hj,fun x hx ↦ ((hs _ x.property).mp hx).2⟩
  apply hkeep.mono
  intro x hx
  exact ⟨hx.1.1,(hs x hx.1.1).mpr ⟨hx.1.2,hx.2⟩⟩

theorem exists_table_ultrafilters [Countable M] {R : Type v} [Countable R]
    (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : ℕ → M) (hn : ∀ i, 0 < N i) (hs : ∀ i, 2 ≤ A i)
    (hN : ∀ j, 0 < T.N j) (hS : ∀ j, 2 ≤ T.S j)
    (initial : M) (hi : T.Pos (T.maskSet initial))
    (start : R → ℕ) (K : R → M) (row f : R → ℕ → M → M)
    (hr : ∀ r t, start r ≤ t → Delta0Function (fun v : Fin 1 → M ↦ row r t (v 0)))
    (hf : ∀ r t, start r ≤ t → Delta0Function (fun v : Fin 1 → M ↦ f r t (v 0)))
    (hb : ∀ r t, start r ≤ t → ∀ x, f r t x < exp2 (K r))
    (hm : ∀ r t, start r ≤ t → (T.prefixes hI0 N A hn t).Matches (K r) (row r t)) :
    let L := T.prefixes hI0 N A hn
    ∃ (U : ∀ t, Ultrafilter {i : M // i < (L t).size}),
      (∀ t, ((L t).projection hI0 (N t)).sourceUltrafilter (U (t+1)) = U t) ∧
      T.members initial ∈ U 0 ∧ (∀ t a, (L t).members a ∈ U t → (L t).Pos ((L t).maskSet a)) ∧
      ∀ r, ∃ t ≥ start r, ∃ j < (exp2 (K r))^4,
        {x | seqAt (K r) (row r t x.val) j = f r t x.val} ∈ U t := by
  classical
  let L := T.prefixes hI0 N A hn
  let I := fun t ↦ {i : M // i < (L t).size}
  let m := fun t ↦ (L t).members
  let pos := fun t a ↦ (L t).Pos ((L t).maskSet a)
  let P : ∀ t, IndexProjection (L t).size (L (t+1)).size := fun t ↦ (L t).projection hI0 (N t)
  let p : ∀ t, I (t+1) → I t := fun t ↦ (P t).index
  have step (t : ℕ) (a : M) : ∃ b, m (t+1) b = p t ⁻¹' m t a ∧ (pos (t+1) b ↔ pos t a) := by
    obtain ⟨b,_,he,hp⟩ := (L t).exists_pull_mask hI0 (N t) (A t) (hn t) a
    exact ⟨b,he,hp⟩
  choose lift hmem hpos using step
  let Good (r : R) (t : ℕ) (a : M) : Prop := start r ≤ t ∧ ∃ j < (exp2 (K r))^4,
    ∀ x ∈ m t a, seqAt (K r) (row r t x.val) j = f r t x.val
  obtain ⟨U,hu,hi',hpp,hr'⟩ := CoherentTower.exists_of_local_refinements (fun t ↦ (L t).size)
    P (fun t ↦ (L t).projection_surjective hI0 (N t) (hn t)) m pos lift hmem hpos
    (by
      intro t a ha
      obtain ⟨x,hx⟩ := ha.nonempty hI0 (T.prefixes_nonempty_scales hI0 N A hn hs hN hS t).1
      exact ⟨⟨x,hx.1⟩,hx.2⟩)
    (by
      intro t a b h hp
      apply hp.mono
      intro x hx
      exact ⟨hx.1,h (show (⟨x,hx.1⟩ : I t) ∈ m t a from hx.2)⟩)
    (fun t ↦ (L t).exists_deciding_mask hI0 (T.prefixes_nonempty_scales hI0 N A hn hs hN hS t).2)
    Good (by
      intro i a ha r
      let t := max i (start r)
      have hr₀ : start r ≤ t := Nat.le_max_right _ _
      have hi₀ : i ≤ t := Nat.le_max_left _ _
      obtain ⟨a',he,hp⟩ := exists_pull_code (I := I) p m pos (fun t a ↦ ⟨lift t a,hmem t a,hpos t a⟩) hi₀ a
      obtain ⟨b,hb',hba,hj⟩ := (hm r t hr₀).refine_mask hI0 (hr r t hr₀) (f r t) (hf r t hr₀)
        (hb r t hr₀) a' (hp.mpr ha)
      exact ⟨t,hi₀,b,hb',he ▸ hba,hr₀,hj⟩)
    (t₀ := 0) initial hi
  refine ⟨U,hu,hi',hpp,?_⟩
  intro r
  obtain ⟨t,a,_,⟨ha,j,hj,he⟩,hm'⟩ := hr' r
  exact ⟨t,ha,j,hj,Filter.mem_of_superset hm' he⟩

theorem exists_scheduled_table_ultrafilters [Countable M] {R : Type v} [Countable R]
    (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M)
    (mono : Monotone K) (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j))
    (hN : ∀ j, 0 < T.N j) (hS : ∀ j, 2 ≤ T.S j)
    (initial : M) (hi : T.Pos (T.maskSet initial))
    (target start : R → ℕ) (hstart : ∀ r, target r < start r)
    (f : R → ℕ → M → M)
    (hf : ∀ r t, start r ≤ t → Delta0Function (fun v : Fin 1 → M ↦ f r t (v 0)))
    (hb : ∀ r t, start r ≤ t → ∀ x, f r t x < exp2 (K (target r))) :
    let N := fun t ↦ exp2 (K t * (exp2 (K t))^4)
    let A := fun t ↦ (exp2 (K t))^4
    let L := T.prefixes hI0 N A (fun _ ↦ exp2_pos _)
    ∃ (U : ∀ t, Ultrafilter {i : M // i < (L t).size}),
      (∀ t, ((L t).projection hI0 (N t)).sourceUltrafilter (U (t+1)) = U t) ∧
      T.members initial ∈ U 0 ∧ (∀ t a, (L t).members a ∈ U t → (L t).Pos ((L t).maskSet a)) ∧
      ∀ r, ∃ t ≥ start r, ∃ j < (exp2 (K (target r)))^4,
        {x | seqAt (K (target r)) (T.tableAt hI0 K t (target r) x.val) j = f r t x.val} ∈ U t := by
  let N := fun t ↦ exp2 (K t * (exp2 (K t))^4)
  let A := fun t ↦ (exp2 (K t))^4
  have eqStack (t : ℕ) : T.prefixes hI0 N A (fun _ ↦ exp2_pos _) t = T.tableStack hI0 K t := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [prefixes, tableStack, ih, N, A]
  have large (t : ℕ) : 2 ≤ A t := by
    have h : (1 : M) ≤ exp2 (K t) := by simpa using (hy t 1).le
    exact (show (2 : M) ≤ exp2 (K t) by simpa using (hy t 2).le).trans
      (by simpa only [A,pow_one] using pow_le_pow_right' h (by decide : 1 ≤ 4))
  apply T.exists_table_ultrafilters hI0 N A (fun _ ↦ exp2_pos _) large hN hS initial hi start
    (fun r ↦ K (target r)) (fun r t ↦ T.tableAt hI0 K t (target r)) f
    (fun r t _ ↦ T.tableAt_definable hI0 K t (target r)) hf hb
  intro r t ht
  rw [eqStack]
  exact T.tableStack_matches hI0 K mono hy hS t (target r) (lt_of_lt_of_le (hstart r) ht)

end Pigeonhole_Principle.RandomBlock.PackedShape
