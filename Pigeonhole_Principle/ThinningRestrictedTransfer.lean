module

public import Pigeonhole_Principle.CliqueTransfer

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} {Λ : Type*}

section Order

variable [LinearOrder M]

def RestrictedTripleImageClique (F : Λ → Pair M → Fin 3 → M)
    (D : Λ → Prop) (Y S : Set M) : Prop :=
  ∀ U : TripleIn S, ∃ ℓ, D ℓ ∧ ∃ s, s.In Y ∧ ∀ c, F ℓ s c = U.values c

theorem RestrictedTripleImageClique.toFull {F : Λ → Pair M → Fin 3 → M}
    {D : Λ → Prop} {Y S : Set M} (h : RestrictedTripleImageClique F D Y S) :
    TripleImageClique F Y S := by
  intro U
  obtain ⟨ℓ, _hD, s, hs, he⟩ := h U
  exact ⟨ℓ, s, hs, he⟩

namespace TransferContext

variable {F : Λ → Pair M → Fin 3 → M} {Y Y₀ S : Set M}

theorem transfer_edge (C : TransferContext F Y Y₀ S) (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (ℓ : Λ) (s : Pair M) (hs : s.In Y₀) (hvalues : ∀ c, F ℓ s c ∈ S) :
    ∃ r, r.In C.target.support ∧
      ∀ c, ValueTransfer F C.baseline Y₀ C.target.support A.forward (F ℓ s c) (F ℓ r c) := by
  have hD : ∀ c, Anchor (component F) C.baseline (ℓ, c) s ⊆ C.anchors :=
    fun c ↦ C.occurrence_anchors hs (hvalues c)
  obtain ⟨r, hr, h₀, h₁⟩ := C.target.exists_pair_preserving A.forward A.forward_mono hrange s
    (∃ c : Fin 3, RelevantFirst (component F) C.baseline (ℓ, c))
    (∃ c : Fin 3, RelevantSecond (component F) C.baseline (ℓ, c))
    (fun ⟨c, hc⟩ ↦ hD c (Or.inl ⟨hc, rfl⟩))
    (fun ⟨c, hc⟩ ↦ hD c (Or.inr ⟨hc, rfl⟩))
  refine ⟨r, hr, fun c ↦ ⟨(ℓ, c), s, r, hs, hr, rfl, rfl, ?_, ?_⟩⟩
  · exact fun hc ↦ h₀ ⟨c, hc⟩
  · exact fun hc ↦ h₁ ⟨c, hc⟩

theorem transfer_restricted_clique (C : TransferContext F Y Y₀ S)
    (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (hinc : IncreasingTripleMaps F C.target.support) (f : M → M)
    (hf : ∀ v ∈ S, ValueTransfer F C.baseline Y₀ C.target.support A.forward v (f v))
    (D : Λ → Prop) (hclique : RestrictedTripleImageClique F D Y₀ S) :
    RestrictedTripleImageClique F D C.target.support (f '' S) := by
  have hmono := C.transfer_function_strictMono A hrange hinc f hf
  intro U
  obtain ⟨x, hx, hfx⟩ := U.first_mem
  obtain ⟨y, hy, hfy⟩ := U.middle_mem
  obtain ⟨z, hz, hfz⟩ := U.last_mem
  have hxy : x < y := (hmono.lt_iff_lt hx hy).mp
    (by simpa only [hfx, hfy] using U.first_lt_middle)
  have hyz : y < z := (hmono.lt_iff_lt hy hz).mp
    (by simpa only [hfy, hfz] using U.middle_lt_last)
  let V : TripleIn S := ⟨x, y, z, hxy, hyz, hx, hy, hz⟩
  obtain ⟨ℓ, hD, s, hs, hF⟩ := hclique V
  have hvalues : ∀ c, F ℓ s c ∈ S := fun c ↦ (hF c) ▸ V.values_mem c
  obtain ⟨r, hr, hR⟩ := C.transfer_edge A hrange ℓ s hs hvalues
  have hfr (c : Fin 3) : F ℓ r c = f (V.values c) := by
    have h := (C.transfer_eq_iff A (hvalues c) (hvalues c)
      (hR c) (hf _ (hvalues c))).mp rfl
    simpa only [hF c] using h
  refine ⟨ℓ, hD, r, hr, fun c ↦ ?_⟩
  rw [hfr c]
  fin_cases c
  · exact hfx
  · exact hfy
  · exact hfz

end TransferContext

end Order

section Arithmetic

open ExpArith

variable [ExpArith M]

theorem transfer_lemma_subfamily (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c))
    (B Y W k d H : M)
    (hspaced : Spaced (maskSet B Y) (maskSet B W))
    (hpattern : PatternHomogeneous (component (boundedComponentFamily G k)) (maskSet B Y))
    (hinc : IncreasingTripleMaps (boundedComponentFamily G k) (maskSet B Y))
    (hbound : ∀ ℓ s, s.In (maskSet B Y) → ∀ c, boundedComponentFamily G k ℓ s c < d)
    (P : FourIn (maskSet B W)) (hcard : 3 ≤ cardMask d H)
    (D : {ℓ : M // ℓ < k} → Prop)
    (hclique : RestrictedTripleImageClique (boundedComponentFamily G k) D
      (maskSet B W) (maskSet d H)) :
    ∃ H' < exp2 d, cardMask d H' = cardMask d H ∧
      RestrictedTripleImageClique (boundedComponentFamily G k) D P.support (maskSet d H') := by
  obtain ⟨TS⟩ := exists_tripleIn_mask hI0 d H hcard
  let T : TripleIn (maskSet B Y) :=
    ⟨P.first, P.middle₁, P.middle₂, P.first_lt, P.middle_lt,
      hspaced.1 P.first_mem, hspaced.1 P.middle₁_mem, hspaced.1 P.middle₂_mem⟩
  let C : TransferContext (boundedComponentFamily G k) (maskSet B Y)
      (maskSet B W) (maskSet d H) :=
    { homogeneous := hpattern, baseline := T, subset := hspaced.1
      gaps := hspaced.rightGaps hI0 B Y, room := hspaced.twoSidedRoom
      clique := hclique.toFull, source := TS, target := P }
  obtain ⟨a, b, hab, hcover⟩ := C.exists_motion
  let A := C.motion a b hab hcover
  have hR : Delta0Definable (fun v : Fin 2 → M ↦
      ValueTransfer (boundedComponentFamily G k) C.baseline (maskSet B W)
        C.target.support A.forward (v 0) (v 1)) :=
    delta0_valueTransfer hI0 G hG B W k T P a
  have htarget : ∀ s : Pair M, s.In P.support → s.In (maskSet B Y) :=
    fun _ hs ↦ ⟨hspaced.1 (P.support_subset hs.1), hspaced.1 (P.support_subset hs.2)⟩
  have hi : IncreasingTripleMaps (boundedComponentFamily G k) P.support :=
    fun ℓ s hs ↦ hinc ℓ s (htarget s hs)
  obtain ⟨e, _he, H', hH', hcard', _hc', hmap, himage⟩ :=
    exists_coded_transfer hI0 d H C A (C.motion_range a b hab hcover) hi
      (fun ℓ s hs c ↦ hbound ℓ s (htarget s hs) c) hR
  have hset : maskSet d H' = (seqAt d e) '' maskSet d H := by
    ext z
    constructor
    · rintro ⟨hz, hHz⟩
      obtain ⟨x, hx, hHx, he⟩ := (himage z hz).mp hHz
      exact ⟨x, ⟨hx, hHx⟩, he⟩
    · rintro ⟨x, ⟨hx, hHx⟩, rfl⟩
      exact ⟨(hmap x hx hHx).1, (himage _ (hmap x hx hHx).1).mpr ⟨x, hx, hHx, rfl⟩⟩
  refine ⟨H', hH', hcard', ?_⟩
  rw [hset]
  exact C.transfer_restricted_clique A (C.motion_range a b hab hcover) hi (seqAt d e)
    (fun x hx ↦ (hmap x hx.1 hx.2).2) D hclique

end Arithmetic

end Pigeonhole_Principle.Thinning
