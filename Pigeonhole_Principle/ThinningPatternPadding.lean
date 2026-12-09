module

public import Pigeonhole_Principle.ThinningPatternExtension

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M]

theorem points_mem_support (s r : Pair M) (i : Fin 4) :
    points s r i ∈ PairSupport s r := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem mem_support_iff (s r : Pair M) (x : M) :
    x ∈ PairSupport s r ↔ ∃ i : Fin 4, points s r i = x := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩
    exact points_mem_support s r i

theorem points_mem {Y : Set M} (s r : Pair M) (hs : s.In Y) (hr : r.In Y) (i : Fin 4) :
    points s r i ∈ Y := by
  fin_cases i
  · exact hs.1
  · exact hs.2
  · exact hr.1
  · exact hr.2

theorem SamePattern.exists_support_map {s r s' r' : Pair M} (h : SamePattern s r s' r') :
    ∃ f : M → M, StrictMonoOn f (PairSupport s r) ∧
      ∀ i : Fin 4, f (points s r i) = points s' r' i := by
  classical
  have hex : ∀ x : {x // x ∈ PairSupport s r}, ∃ i : Fin 4, points s r i = x.val :=
    fun x ↦ (mem_support_iff s r x.val).mp x.property
  choose idx hidx using hex
  let f : M → M := fun x ↦ if hx : x ∈ PairSupport s r then
    points s' r' (idx ⟨x, hx⟩) else s'.left
  have hpoints (i : Fin 4) : f (points s r i) = points s' r' i := by
    dsimp only [f]
    rw [dite_eq_left (points_mem_support s r i)]
    exact (h.equality _ i).mp (hidx _)
  refine ⟨f, ?_, hpoints⟩
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := (mem_support_iff s r x).mp hx
  obtain ⟨j, rfl⟩ := (mem_support_iff s r y).mp hy
  rw [hpoints i, hpoints j]
  exact (h i j).mp hxy

def padFour {n : ℕ} (g : Fin n → M) (z₀ z₁ : M) (i : Fin 4) : M :=
  if hi : i.val < n then g ⟨i.val, hi⟩ else if i.val = n then z₀ else z₁

theorem padFour_strictMono {n : ℕ} (hn₂ : 2 ≤ n) (_hn₄ : n ≤ 4)
    {g : Fin n → M} (hg : StrictMono g) {z₀ z₁ : M} (hz : z₀ < z₁)
    (hgz : ∀ i, g i < z₀) : StrictMono (padFour g z₀ z₁) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simpa only [padFour, dite_eq_left hi, dite_eq_left hj] using hg (show
        (⟨i.val, hi⟩ : Fin n) < ⟨j.val, hj⟩ from hij')
    · rw [padFour, dite_eq_left hi, padFour, dite_eq_right hj]
      split_ifs
      · exact hgz _
      · exact (hgz _).trans hz
  · have hj : ¬j.val < n := by omega
    have hei : i.val = n := by have hj4 := j.isLt; omega
    have hej : j.val ≠ n := by omega
    simpa only [padFour, dite_eq_right hi, dite_eq_right hj,
      ite_eq_left hei, ite_eq_right hej] using hz

omit [LinearOrder M] in
theorem padFour_mem {n : ℕ} {Z : Set M} (g : Fin n → M) (z₀ z₁ : M)
    (hg : ∀ i, g i ∈ Z) (hz₀ : z₀ ∈ Z) (hz₁ : z₁ ∈ Z) (i : Fin 4) :
    padFour g z₀ z₁ i ∈ Z := by
  dsimp only [padFour]
  split_ifs
  · exact hg _
  · exact hz₀
  · exact hz₁

omit [LinearOrder M] in
theorem padFour_at {n : ℕ} (hn : n ≤ 4) (g : Fin n → M) (z₀ z₁ : M) (i : Fin n) :
    padFour g z₀ z₁ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = g i := by
  simp only [padFour, dite_eq_left i.isLt]

theorem exists_joint_four_tuple {Y Z : Set M} (hYZ : Y ⊆ Z)
    {z₀ z₁ : M} (hz₀ : z₀ ∈ Z) (hz₁ : z₁ ∈ Z) (hz : z₀ < z₁)
    (hyz : ∀ x ∈ Y, x < z₀) {s r s' r' : Pair M}
    (hs : s.In Y) (hr : r.In Y) (hs' : s'.In Y) (hr' : r'.In Y)
    (h : SamePattern s r s' r') :
    ∃ v w : Fin 4 → M, StrictMono v ∧ StrictMono w ∧
      (∀ i, v i ∈ Z) ∧ (∀ i, w i ∈ Z) ∧
      ∃ κ : Fin 4 → Fin 4, (∀ i, v (κ i) = points s r i) ∧
        (∀ i, w (κ i) = points s' r' i) := by
  classical
  obtain ⟨f, hf, hfp⟩ := h.exists_support_map
  let S : Finset M := {s.left, s.right, r.left, r.right}
  have hS (x : M) : x ∈ S ↔ x ∈ PairSupport s r := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, PairSupport, Set.mem_ofPred_eq]
  have hn₂ : 2 ≤ S.card := by
    have he : ({s.left, s.right} : Finset M).card = 2 := by simp [s.increasing.ne]
    rw [← he]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact (hS x).mpr (hx.elim Or.inl (fun hx ↦ Or.inr (Or.inl hx)))
  have hn₄ : S.card ≤ 4 := Finset.card_le_four
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let g : Fin S.card → M := fun i ↦ (e i).val
  let g' : Fin S.card → M := fun i ↦ f (g i)
  have hgmem (i : Fin S.card) : g i ∈ Y := by
    obtain ⟨j, hj⟩ := (mem_support_iff s r (g i)).mp ((hS _).mp (e i).property)
    exact hj ▸ points_mem s r hs hr j
  have hg'mem (i : Fin S.card) : g' i ∈ Y := by
    obtain ⟨j, hj⟩ := (mem_support_iff s r (g i)).mp ((hS _).mp (e i).property)
    dsimp only [g']
    rw [← hj, hfp]
    exact points_mem s' r' hs' hr' j
  have hgm : StrictMono g := e.strictMono
  have hg'm : StrictMono g' := fun i j hij ↦
    hf ((hS _).mp (e i).property) ((hS _).mp (e j).property) (hgm hij)
  let v := padFour g z₀ z₁
  let w := padFour g' z₀ z₁
  let q (i : Fin 4) : Fin S.card := e.symm ⟨points s r i, (hS _).mpr (points_mem_support s r i)⟩
  let κ (i : Fin 4) : Fin 4 := ⟨(q i).val, lt_of_lt_of_le (q i).isLt hn₄⟩
  have hq (i : Fin 4) : g (q i) = points s r i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨v, w, padFour_strictMono hn₂ hn₄ hgm hz (fun i ↦ hyz _ (hgmem i)),
    padFour_strictMono hn₂ hn₄ hg'm hz (fun i ↦ hyz _ (hg'mem i)),
    (fun i ↦ padFour_mem g z₀ z₁ (fun j ↦ hYZ (hgmem j)) hz₀ hz₁ i),
    (fun i ↦ padFour_mem g' z₀ z₁ (fun j ↦ hYZ (hg'mem j)) hz₀ hz₁ i), κ, ?_, ?_⟩
  · intro i
    exact (padFour_at hn₄ g z₀ z₁ (q i)).trans (hq i)
  · intro i
    exact (padFour_at hn₄ g' z₀ z₁ (q i)).trans
      ((congrArg f (hq i)).trans (hfp i))

end Pigeonhole_Principle.Thinning
