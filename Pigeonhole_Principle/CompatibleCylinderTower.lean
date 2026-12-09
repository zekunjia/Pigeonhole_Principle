module

public import Pigeonhole_Principle.GlobalUltrafilterTowers
public import Pigeonhole_Principle.PositiveRefinementUltrafilter

@[expose] public section

namespace Pigeonhole_Principle.CodedUltrapower

universe u v w

namespace InverseThreads

variable {I : ℕ → Type u} (p : ∀ t, I (t + 1) → I t)

def Thread := {f : ∀ t, I t // ∀ t, p t (f (t + 1)) = f t}

def coord (t : ℕ) (x : Thread p) : I t := x.val t

theorem coord_surjective (hp : ∀ t, Function.Surjective (p t)) (t : ℕ) :
    Function.Surjective (coord p t) := by
  classical
  induction t generalizing I with
  | zero =>
    intro a
    let f : ∀ n, I n := Nat.rec a (fun n b ↦ (hp n b).choose)
    exact ⟨⟨f, fun n ↦ (hp n (f n)).choose_spec⟩, rfl⟩
  | succ t ih =>
    intro a
    obtain ⟨f, hf⟩ := ih (I := fun n ↦ I (n+1)) (fun n ↦ p (n+1)) (fun n ↦ hp (n+1)) a
    let g : ∀ n, I n := fun n ↦ match n with
      | 0 => p 0 (f.val 0)
      | k+1 => f.val k
    refine ⟨⟨g, ?_⟩, hf⟩
    intro n
    cases n with
    | zero => rfl
    | succ k => exact f.property k

def down {s t : ℕ} (h : s ≤ t) : I t → I s :=
  Nat.leRecOn h (fun {k} f ↦ f ∘ p k) id

theorem down_coord {s t : ℕ} (h : s ≤ t) (x : Thread p) :
    down p h (coord p t x) = coord p s x := by
  induction h with
  | refl => simp only [down, Nat.leRecOn_self, id_eq]
  | step h ih =>
    rw [down, Nat.leRecOn_succ h]
    change down p h (p _ (x.val _)) = _
    rw [x.property]
    exact ih

theorem exists_pull_code {C : ℕ → Type v} (members : ∀ t, C t → Set (I t))
    (Pos : ∀ t, C t → Prop) (step : ∀ t a, ∃ b, members (t+1) b = p t ⁻¹' members t a ∧
      (Pos (t+1) b ↔ Pos t a)) {i k : ℕ} (h : i ≤ k) (a : C i) :
    ∃ b : C k, members k b = down p h ⁻¹' members i a ∧ (Pos k b ↔ Pos i a) := by
  induction h with
  | refl => exact ⟨a, by simp only [down, Nat.leRecOn_self, Set.preimage_id], Iff.rfl⟩
  | step h ih =>
    obtain ⟨b,hm,hp⟩ := ih
    obtain ⟨c,hn,hr⟩ := step _ b
    refine ⟨c,?_,hr.trans hp⟩
    rw [hn,hm]
    simp only [down, Nat.leRecOn_succ h]
    rfl

end InverseThreads

namespace CoherentTower

open InverseThreads

variable {M : Type u} [ExpArith M]

theorem exists_of_local_refinements
    (B : ℕ → M) (P : ∀ t, IndexProjection (B t) (B (t+1)))
    (hp : ∀ t, Function.Surjective (P t).index)
    {C : ℕ → Type v} [∀ t, Countable (C t)] {R : Type w} [Countable R]
    (members : ∀ t, C t → Set {i : M // i < B t})
    (Pos : ∀ t, C t → Prop) (copy : ∀ t, C t → C (t+1))
    (hcopy : ∀ t a, members (t+1) (copy t a) = (P t).index ⁻¹' members t a)
    (hpos : ∀ t a, Pos (t+1) (copy t a) ↔ Pos t a)
    (hne : ∀ t a, Pos t a → (members t a).Nonempty)
    (hmono : ∀ t a b, members t a ⊆ members t b → Pos t a → Pos t b)
    (hdec : ∀ t a, Pos t a → ∀ b, ∃ d, Pos t d ∧ members t d ⊆ members t a ∧
      (members t d ⊆ members t b ∨ members t d ⊆ (members t b)ᶜ))
    (Good : R → ∀ t, C t → Prop)
    (hrow : ∀ i a, Pos i a → ∀ r, ∃ k, ∃ h : i ≤ k, ∃ b, Pos k b ∧
      members k b ⊆ down (I := fun t ↦ {i : M // i < B t}) (fun n ↦ (P n).index) h ⁻¹' members i a ∧ Good r k b)
    {t₀ : ℕ} (a₀ : C t₀) (ha₀ : Pos t₀ a₀) :
    ∃ (U : ∀ t, Ultrafilter {i : M // i < B t}),
      (∀ t, (P t).sourceUltrafilter (U (t+1)) = U t) ∧
      members t₀ a₀ ∈ U t₀ ∧ (∀ t a, members t a ∈ U t → Pos t a) ∧
      ∀ r, ∃ t a, Pos t a ∧ Good r t a ∧ members t a ∈ U t := by
  classical
  let I := fun t ↦ {i : M // i < B t}
  let p : ∀ t, I (t+1) → I t := fun t ↦ (P t).index
  let support : (Σ t, C t) → Set (Thread (I := I) p) := fun c ↦ coord (I := I) p c.1 ⁻¹' members c.1 c.2
  have next (i : ℕ) (a : C i) : support ⟨i+1, copy i a⟩ = support ⟨i, a⟩ := by
    ext x
    change coord (I := I) p (i+1) x ∈ members (i+1) (copy i a) ↔ _
    rw [hcopy]
    change p i (x.val (i+1)) ∈ members i a ↔ x.val i ∈ members i a
    rw [x.property]
  have lift' {i k : ℕ} (h : i ≤ k) (a : C i) :
      ∃ b : C k, support ⟨k,b⟩ = support ⟨i,a⟩ ∧ (Pos k b ↔ Pos i a) := by
    induction h with
    | refl => exact ⟨a,rfl,Iff.rfl⟩
    | step h ih =>
      obtain ⟨b, hab, hb⟩ := ih
      exact ⟨copy _ b, (next _ b).trans hab, (hpos _ b).trans hb⟩
  have reflect' {t : ℕ} {a b : C t} (h : support ⟨t,a⟩ ⊆ support ⟨t,b⟩) :
      members t a ⊆ members t b := by
    intro i hi
    obtain ⟨x,rfl⟩ := coord_surjective (I := I) p hp t i
    exact h (show x ∈ support ⟨t,a⟩ from hi)
  obtain ⟨V, hinit, hpositive, hgood⟩ := exists_positive_refinement_ultrafilter support
    (fun a ↦ Pos a.1 a.2)
    (by
      intro ⟨i,a⟩ ha
      obtain ⟨x,hx⟩ := hne i a ha
      obtain ⟨g,rfl⟩ := coord_surjective (I := I) p hp i x
      exact ⟨g,hx⟩)
    (by
      intro ⟨i,a⟩ ⟨j,b⟩ hab ha
      obtain ⟨a',hA,hpa⟩ := lift' (Nat.le_max_left i j) a
      obtain ⟨b',hB,hpb⟩ := lift' (Nat.le_max_right i j) b
      apply hpb.mp
      exact hmono _ _ _ (reflect' (by rw [hA,hB]; exact hab)) (hpa.mpr ha))
    (by
      intro ⟨i,a⟩ ha ⟨j,b⟩
      obtain ⟨a',hA,hpa⟩ := lift' (Nat.le_max_left i j) a
      obtain ⟨b',hB,_⟩ := lift' (Nat.le_max_right i j) b
      obtain ⟨d,hd,hdA,hdB⟩ := hdec _ a' (hpa.mpr ha) b'
      refine ⟨⟨_,d⟩,hd,?_,?_⟩
      · rw [← hA]
        exact Set.preimage_mono hdA
      · rw [← hB]
        exact hdB.imp (fun h ↦ Set.preimage_mono h) (fun h ↦ Set.preimage_mono h))
    (fun r a ↦ Good r a.1 a.2)
    (by
      intro ⟨i,a⟩ ha r
      obtain ⟨k,h,b,hb,hba,hg⟩ := hrow i a ha r
      refine ⟨⟨k,b⟩,hb,?_,hg⟩
      intro x hx
      have hs : down (I := I) p h (coord (I := I) p k x) ∈ members i a := hba hx
      rwa [down_coord] at hs)
    ⟨t₀,a₀⟩ ha₀
  let T := ofGlobal B P (coord (I := I) p) (fun t x ↦ x.property t) V
  refine ⟨T.ultrafilter, T.compatible, hinit, fun t a h ↦ hpositive ⟨t,a⟩ h, ?_⟩
  intro r
  obtain ⟨⟨t,a⟩,hp',hg,hm⟩ := hgood r
  exact ⟨t,a,hp',hg,hm⟩

end CoherentTower

end Pigeonhole_Principle.CodedUltrapower
