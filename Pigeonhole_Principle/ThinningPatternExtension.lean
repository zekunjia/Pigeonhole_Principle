module

public import Pigeonhole_Principle.ThinningEqualAnchors
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Order

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M]

structure RoomAt (Y : Set M) (b : M) where
  lower₀ : M
  lower₁ : M
  upper₀ : M
  upper₁ : M
  lower_lt : lower₀ < lower₁
  lower_center : lower₁ < b
  center_upper : b < upper₀
  upper_lt : upper₀ < upper₁
  lower₀_mem : lower₀ ∈ Y
  lower₁_mem : lower₁ ∈ Y
  center_mem : b ∈ Y
  upper₀_mem : upper₀ ∈ Y
  upper₁_mem : upper₁ ∈ Y

def HasTwoSidedRoom (Y Y₀ : Set M) : Prop :=
  ∀ b ∈ Y₀, Nonempty (RoomAt Y b)

namespace RoomAt

def values {Y : Set M} {b : M} (R : RoomAt Y b) : Fin 5 → M :=
  ![R.lower₀, R.lower₁, b, R.upper₀, R.upper₁]

theorem values_strictMono {Y : Set M} {b : M} (R : RoomAt Y b) : StrictMono R.values := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j
  · exact R.lower_lt
  · exact R.lower_center
  · exact R.center_upper
  · exact R.upper_lt

theorem values_mem {Y : Set M} {b : M} (R : RoomAt Y b) (j : Fin 5) : R.values j ∈ Y := by
  fin_cases j
  · exact R.lower₀_mem
  · exact R.lower₁_mem
  · exact R.center_mem
  · exact R.upper₀_mem
  · exact R.upper₁_mem

end RoomAt

def PairSupport (s r : Pair M) : Set M :=
  {x | x = s.left ∨ x = s.right ∨ x = r.left ∨ x = r.right}

theorem SamePattern.diagonal (s r : Pair M) : SamePattern s s r r := by
  have hs := s.increasing
  have hr := r.increasing
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [points] <;>
    constructor <;> intro h <;> order

theorem Pair.eq_of_endpoints_subset (s r : Pair M)
    (hl : s.left = r.left ∨ s.left = r.right)
    (hr : s.right = r.left ∨ s.right = r.right) : s = r := by
  have hslt := s.increasing
  have hrlt := r.increasing
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact (by order : False).elim
  · exact Pair.ext hl hr
  · exact (by order : False).elim
  · exact (by order : False).elim

theorem exists_move_common_vertex (s r : Pair M) {a b : M}
    (has : a = s.left ∨ a = s.right) (har : a = r.left ∨ a = r.right)
    {Y : Set M} (R : RoomAt Y b) :
    ∃ f : M → M, StrictMonoOn f (PairSupport s r) ∧
      (∀ x ∈ PairSupport s r, f x ∈ Y) ∧ f a = b := by
  classical
  let S₁ : Finset M := {s.left, s.right}
  let S₂ : Finset M := {r.left, r.right}
  let S := S₁ ∪ S₂
  have hS (x : M) : x ∈ S ↔ x ∈ PairSupport s r := by
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      PairSupport, Set.mem_ofPred_eq, or_assoc]
  have ha₁ : a ∈ S₁ := by simpa only [S₁, Finset.mem_insert, Finset.mem_singleton] using has
  have ha₂ : a ∈ S₂ := by simpa only [S₂, Finset.mem_insert, Finset.mem_singleton] using har
  have ha : a ∈ S := Finset.mem_union_left _ ha₁
  have hcard₁ : S₁.card = 2 := by simp [S₁, s.increasing.ne]
  have hcard₂ : S₂.card = 2 := by simp [S₂, r.increasing.ne]
  have hinter : 1 ≤ (S₁ ∩ S₂).card := Finset.one_le_card.mpr
    ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
  have hcount := Finset.card_union_add_card_inter S₁ S₂
  have hcard : S.card ≤ 3 := by dsimp only [S]; omega
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let q : Fin S.card := e.symm ⟨a, ha⟩
  have hq : q.val ≤ 2 := by have hq' := q.isLt; omega
  let ι : S → Fin 5 := fun x ↦ ⟨(e.symm x).val + (2 - q.val), by
    have hx := (e.symm x).isLt
    omega⟩
  have hι : StrictMono ι := by
    intro x y hxy
    exact Nat.add_lt_add_right (e.symm.strictMono hxy) _
  have hιa : ι ⟨a, ha⟩ = (2 : Fin 5) := by
    apply Fin.ext
    change q.val + (2 - q.val) = 2
    omega
  let f : M → M := fun x ↦ if hx : x ∈ S then R.values (ι ⟨x, hx⟩) else b
  have hfx (x : M) (hx : x ∈ S) : f x = R.values (ι ⟨x, hx⟩) := dite_eq_left hx
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hfx x ((hS x).mpr hx), hfx y ((hS y).mpr hy)]
    exact R.values_strictMono (hι hxy)
  · intro x hx
    rw [hfx x ((hS x).mpr hx)]
    exact R.values_mem _
  · rw [hfx a ha, hιa]
    rfl

theorem exists_pattern_extension {Y Y₀ A : Set M} (hsub : Y₀ ⊆ Y)
    (hroom : HasTwoSidedRoom Y Y₀) (s r : Pair M) (hs : s.In Y) (hr : r.In Y)
    (hAs : ∀ x ∈ A, x = s.left ∨ x = s.right)
    (hAr : ∀ x ∈ A, x = r.left ∨ x = r.right)
    (γ : M → M) (hγ : StrictMonoOn γ A) (hγmem : ∀ x ∈ A, γ x ∈ Y₀) :
    ∃ s' r' : Pair M, s'.In Y ∧ r'.In Y ∧ SamePattern s r s' r' ∧
      (s.left ∈ A → s'.left = γ s.left) ∧
      (s.right ∈ A → s'.right = γ s.right) ∧
      (r.left ∈ A → r'.left = γ r.left) ∧
      (r.right ∈ A → r'.right = γ r.right) := by
  classical
  by_cases hboth : s.left ∈ A ∧ s.right ∈ A
  · have her : s = r := s.eq_of_endpoints_subset r (hAr s.left hboth.1) (hAr s.right hboth.2)
    subst r
    let s' : Pair M := ⟨γ s.left, γ s.right, hγ hboth.1 hboth.2 s.increasing⟩
    have hs' : s'.In Y := ⟨hsub (hγmem _ hboth.1), hsub (hγmem _ hboth.2)⟩
    exact ⟨s', s', hs', hs', SamePattern.diagonal s s',
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · by_cases hnon : A.Nonempty
    · obtain ⟨a, ha⟩ := hnon
      have hsingle : ∀ x ∈ A, x = a := by
        intro x hx
        rcases hAs a ha with ha' | ha' <;> rcases hAs x hx with hx' | hx'
        · exact hx'.trans ha'.symm
        · exact (hboth ⟨ha' ▸ ha, hx' ▸ hx⟩).elim
        · exact (hboth ⟨hx' ▸ hx, ha' ▸ ha⟩).elim
        · exact hx'.trans ha'.symm
      obtain ⟨R⟩ := hroom (γ a) (hγmem a ha)
      obtain ⟨f, hf, hfm, hfa⟩ := exists_move_common_vertex s r (hAs a ha) (hAr a ha) R
      have hsSup : s.In (PairSupport s r) := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      have hrSup : r.In (PairSupport s r) :=
        ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
      let s' := s.mapOn hsSup f hf
      let r' := r.mapOn hrSup f hf
      have he (x : M) (hx : x ∈ A) : f x = γ x := by
        rw [hsingle x hx]
        exact hfa
      exact ⟨s', r', ⟨hfm _ hsSup.1, hfm _ hsSup.2⟩,
        ⟨hfm _ hrSup.1, hfm _ hrSup.2⟩, SamePattern.of_mapOn s r hsSup hrSup f hf,
        he s.left, he s.right, he r.left, he r.right⟩
    · have hnone : ∀ x, x ∉ A := fun x hx ↦ hnon ⟨x, hx⟩
      exact ⟨s, r, hs, hr, SamePattern.refl s r,
        fun h ↦ (hnone _ h).elim, fun h ↦ (hnone _ h).elim,
        fun h ↦ (hnone _ h).elim, fun h ↦ (hnone _ h).elim⟩

end Pigeonhole_Principle.Thinning
