module

public import Pigeonhole_Principle.ThinningCliqueAnchors

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M] {Λ : Type*}

structure TransferContext (F : Λ → Pair M → Fin 3 → M) (Y Y₀ S : Set M) where
  homogeneous : PatternHomogeneous (component F) Y
  baseline : TripleIn Y
  subset : Y₀ ⊆ Y
  gaps : HasRightGaps Y Y₀
  room : HasTwoSidedRoom Y Y₀
  clique : TripleImageClique F Y₀ S
  source : TripleIn S
  target : FourIn Y₀

def ValueTransfer (F : Λ → Pair M → Fin 3 → M) {Y : Set M} (T : TripleIn Y)
    (Y₀ Z : Set M) (γ : M → M) (v w : M) : Prop :=
  ∃ α s r, s.In Y₀ ∧ r.In Z ∧ component F α s = v ∧
    component F α r = w ∧ Admissible (component F) T γ α s r

namespace TransferContext

variable {F : Λ → Pair M → Fin 3 → M} {Y Y₀ S : Set M}

abbrev anchors (C : TransferContext F Y Y₀ S) : Set M :=
  CliqueAnchors F C.baseline Y₀ S

theorem anchors_subset (C : TransferContext F Y Y₀ S) : C.anchors ⊆ Y₀ :=
  cliqueAnchors_subset C.baseline

theorem anchors_noThree (C : TransferContext F Y Y₀ S) : NoThree C.anchors :=
  cliqueAnchors_noThree C.homogeneous C.baseline C.subset C.gaps C.clique C.source

theorem occurrence_anchors (C : TransferContext F Y Y₀ S)
    {α : Λ × Fin 3} {s : Pair M} (hs : s.In Y₀) (hv : component F α s ∈ S) :
    Anchor (component F) C.baseline α s ⊆ C.anchors :=
  fun _ ha ↦ ⟨α, s, hs, hv, ha⟩

theorem transfer_total (C : TransferContext F Y Y₀ S) (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    {v : M} (hv : v ∈ S) :
    ∃ w, ValueTransfer F C.baseline Y₀ C.target.support A.forward v w := by
  obtain ⟨α, s, hs, he⟩ := C.clique.exists_occurrence C.source hv
  have hD := C.occurrence_anchors hs (he ▸ hv)
  obtain ⟨r, hr, h₀, h₁⟩ := C.target.exists_pair_preserving A.forward A.forward_mono hrange s
    (RelevantFirst (component F) C.baseline α)
    (RelevantSecond (component F) C.baseline α)
    (fun h ↦ hD (Or.inl ⟨h, rfl⟩)) (fun h ↦ hD (Or.inr ⟨h, rfl⟩))
  exact ⟨component F α r, α, s, r, hs, hr, he, rfl, h₀, h₁⟩

theorem transfer_eq_iff (C : TransferContext F Y Y₀ S) (A : AnchorMotion Y₀ C.anchors)
    {v w v' w' : M} (hv : v ∈ S) (hw : w ∈ S)
    (hrv : ValueTransfer F C.baseline Y₀ C.target.support A.forward v v')
    (hrw : ValueTransfer F C.baseline Y₀ C.target.support A.forward w w') :
    v = w ↔ v' = w' := by
  obtain ⟨α, s, s', hs, hs', hvs, hvs', hadmS⟩ := hrv
  obtain ⟨β, r, r', hr, hr', hwr, hwr', hadmR⟩ := hrw
  have he := A.values_eq_iff C.anchors_subset C.homogeneous C.baseline
    C.subset C.gaps C.room α β s r s' r' hs hr
    ⟨C.target.support_subset hs'.1, C.target.support_subset hs'.2⟩
    ⟨C.target.support_subset hr'.1, C.target.support_subset hr'.2⟩
    (C.occurrence_anchors hs (hvs ▸ hv))
    (C.occurrence_anchors hr (hwr ▸ hw)) hadmS hadmR
  simpa only [hvs, hvs', hwr, hwr'] using he

theorem transfer_triple (C : TransferContext F Y Y₀ S) (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (U : TripleIn S) :
    ∃ ℓ r, r.In C.target.support ∧
      ∀ c, ValueTransfer F C.baseline Y₀ C.target.support A.forward
        (U.values c) (F ℓ r c) := by
  obtain ⟨ℓ, s, hs, hF⟩ := C.clique U
  have hD : ∀ c, Anchor (component F) C.baseline (ℓ, c) s ⊆ C.anchors := by
    intro c
    exact C.occurrence_anchors hs (show F ℓ s c ∈ S from (hF c) ▸ U.values_mem c)
  obtain ⟨r, hr, h₀, h₁⟩ := C.target.exists_pair_preserving A.forward A.forward_mono hrange s
    (∃ c : Fin 3, RelevantFirst (component F) C.baseline (ℓ, c))
    (∃ c : Fin 3, RelevantSecond (component F) C.baseline (ℓ, c))
    (fun ⟨c, hc⟩ ↦ hD c (Or.inl ⟨hc, rfl⟩))
    (fun ⟨c, hc⟩ ↦ hD c (Or.inr ⟨hc, rfl⟩))
  refine ⟨ℓ, r, hr, fun c ↦ ⟨(ℓ, c), s, r, hs, hr, hF c, rfl, ?_, ?_⟩⟩
  · exact fun hc ↦ h₀ ⟨c, hc⟩
  · exact fun hc ↦ h₁ ⟨c, hc⟩

theorem exists_motion (C : TransferContext F Y Y₀ S) :
    ∃ a b, a ≤ b ∧ (∀ x ∈ C.anchors, x = a ∨ x = b) :=
  C.anchors_noThree.exists_two_cover C.target.first

def motion (C : TransferContext F Y Y₀ S) (a b : M) (hab : a ≤ b)
    (hcover : ∀ x ∈ C.anchors, x = a ∨ x = b) : AnchorMotion Y₀ C.anchors :=
  twoAnchorMotion a b C.target.middle₁ C.target.middle₂ hab C.target.middle_lt
    C.target.middle₁_mem C.target.middle₂_mem hcover

theorem motion_range (C : TransferContext F Y Y₀ S) (a b : M) (hab : a ≤ b)
    (hcover : ∀ x ∈ C.anchors, x = a ∨ x = b) :
    ∀ x ∈ C.anchors, (C.motion a b hab hcover).forward x = C.target.middle₁ ∨
      (C.motion a b hab hcover).forward x = C.target.middle₂ := by
  intro x _hx
  dsimp [motion, twoAnchorMotion, twoPointMap]
  split_ifs <;> simp

end TransferContext

end Pigeonhole_Principle.Thinning
