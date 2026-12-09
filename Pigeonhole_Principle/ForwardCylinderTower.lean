module

public import Pigeonhole_Principle.CompatibleCylinderTower

@[expose] public section

namespace Pigeonhole_Principle.CodedUltrapower.CoherentTower

open InverseThreads

universe u v w
variable {M : Type u} [ExpArith M]

theorem exists_of_forward_refinements
    (B : ℕ → M) (P : ∀ t, IndexProjection (B t) (B (t+1)))
    (hp : ∀ t, Function.Surjective (P t).index)
    {C : ℕ → Type v} [∀ t, Countable (C t)] {R : Type w} [Countable R]
    (members : ∀ t, C t → Set {i : M // i < B t})
    (Pos : ∀ t, C t → Prop)
    (step : ∀ t a, ∃ b, members (t+1) b = (P t).index ⁻¹' members t a ∧
      (Pos t a → Pos (t+1) b))
    (hne : ∀ t a, Pos t a → (members t a).Nonempty)
    (hdec : ∀ t a, Pos t a → ∀ b, ∃ d, Pos t d ∧ members t d ⊆ members t a ∧
      (members t d ⊆ members t b ∨ members t d ⊆ (members t b)ᶜ))
    (Good : R → ∀ t, C t → Prop)
    (hrow : ∀ i a, Pos i a → ∀ r, ∃ k, ∃ h : i ≤ k, ∃ b, Pos k b ∧
      members k b ⊆ down (I := fun n ↦ {x : M // x < B n}) (fun n ↦ (P n).index) h ⁻¹'
        members i a ∧ Good r k b)
    {t₀ : ℕ} (a₀ : C t₀) (ha₀ : Pos t₀ a₀) :
    ∃ (U : ∀ t, Ultrafilter {i : M // i < B t}),
      (∀ t, (P t).sourceUltrafilter (U (t+1)) = U t) ∧ members t₀ a₀ ∈ U t₀ ∧
      (∀ t a, members t a ∈ U t → ∃ k, ∃ h : t ≤ k, ∃ b, Pos k b ∧ members k b ⊆
        down (I := fun n ↦ {x : M // x < B n}) (fun n ↦ (P n).index) h ⁻¹' members t a) ∧
      ∀ r, ∃ t a, Pos t a ∧ Good r t a ∧ members t a ∈ U t := by
  classical
  let I := fun t ↦ {i : M // i < B t}
  let p : ∀ t, I (t+1) → I t := fun t ↦ (P t).index
  let Cyl := Σ t, C t
  let all : Cyl → Set (Thread (I := I) p) := fun c ↦ coord (I := I) p c.1 ⁻¹' members c.1 c.2
  let Cond := {c : Cyl // Pos c.1 c.2}
  let support (c : Cond) := all c.1
  have pull {i k : ℕ} (h : i ≤ k) (a : C i) : ∃ b : C k,
      members k b = down (I := I) p h ⁻¹' members i a ∧ (Pos i a → Pos k b) := by
    induction h with
    | refl => exact ⟨a, by simp only [down, Nat.leRecOn_self, Set.preimage_id], id⟩
    | step h ih =>
      obtain ⟨b,hm,hb⟩ := ih
      obtain ⟨c,hn,hc⟩ := step _ b
      refine ⟨c,?_,hc ∘ hb⟩
      rw [hn,hm]
      simp only [down, Nat.leRecOn_succ h]
      rfl
  have sub {i k : ℕ} {a : C i} {b : C k} (h : i ≤ k)
      (hb : members k b ⊆ down (I := I) p h ⁻¹' members i a) : all ⟨k,b⟩ ⊆ all ⟨i,a⟩ := by
    intro x hx
    have h' : down (I := I) p h (coord (I := I) p k x) ∈ members i a := hb hx
    rwa [down_coord] at h'
  let decideAt (c : Cyl) (d : Cond) : Prop :=
    ∃ h : c.1 ≤ d.1.1, members d.1.1 d.1.2 ⊆ down (I := I) p h ⁻¹' members c.1 c.2 ∨
      members d.1.1 d.1.2 ⊆ (down (I := I) p h ⁻¹' members c.1 c.2)ᶜ
  let task : Cyl ⊕ R → Cond → Prop := fun e d ↦ match e with
    | Sum.inl c => decideAt c d
    | Sum.inr r => Good r d.1.1 d.1.2
  let _ : Nonempty (Cyl ⊕ R) := ⟨Sum.inl ⟨t₀,a₀⟩⟩
  have dense (c : Cond) (e : Cyl ⊕ R) : ∃ d, support d ⊆ support c ∧ task e d := by
    rcases c with ⟨⟨i,a⟩,ha⟩
    cases e with
    | inl c =>
      rcases c with ⟨j,b⟩
      obtain ⟨a',hA,hpa⟩ := pull (Nat.le_max_left i j) a
      obtain ⟨b',hB,_⟩ := pull (Nat.le_max_right i j) b
      obtain ⟨d,hd,hda,hdb⟩ := hdec _ a' (hpa ha) b'
      refine ⟨⟨⟨_,d⟩,hd⟩,sub (Nat.le_max_left i j) (hA ▸ hda),Nat.le_max_right i j,?_⟩
      rwa [← hB]
    | inr r =>
      obtain ⟨k,h,b,hb,he,hg⟩ := hrow i a ha r
      exact ⟨⟨⟨k,b⟩,hb⟩,sub h he,hg⟩
  obtain ⟨V,hi,hv⟩ := exists_ultrafilter_of_countable_refinements support (by
    rintro ⟨⟨i,a⟩,ha⟩
    obtain ⟨x,hx⟩ := hne i a ha
    obtain ⟨g,rfl⟩ := coord_surjective (I := I) p hp i x
    exact ⟨g,hx⟩) task dense ⟨⟨t₀,a₀⟩,ha₀⟩
  let T := ofGlobal B P (coord (I := I) p) (fun t x ↦ x.property t) V
  refine ⟨T.ultrafilter,T.compatible,hi,?_,?_⟩
  · intro t a hm
    obtain ⟨⟨⟨k,b⟩,hb⟩,⟨h,hd⟩,hu⟩ := hv (Sum.inl ⟨t,a⟩)
    rcases hd with hs | hs
    · exact ⟨k,h,b,hb,hs⟩
    · have hn : (all ⟨t,a⟩)ᶜ ∈ V := Filter.mem_of_superset hu (by
        intro x hx hmem
        apply hs hx
        change down (I := I) p h (coord (I := I) p k x) ∈ members t a
        rwa [down_coord])
      exact (Ultrafilter.compl_mem_iff_notMem.mp hn hm).elim
  · intro r
    obtain ⟨⟨⟨t,a⟩,ha⟩,hg,hu⟩ := hv (Sum.inr r)
    exact ⟨t,a,ha,hg,hu⟩

end Pigeonhole_Principle.CodedUltrapower.CoherentTower
