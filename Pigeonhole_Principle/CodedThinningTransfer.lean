module

public import Pigeonhole_Principle.ThinningCliqueTransfer
public import Pigeonhole_Principle.InjectiveCodedImages

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {Λ : Type*}

def maskSet (B H : M) : Set M := {x | x < B ∧ bitM H x = 1}

theorem exists_tripleIn_mask (hI0 : ModelsISigma 0 M ∅) (B H : M)
    (hcard : 3 ≤ cardMask B H) : Nonempty (TripleIn (maskSet B H)) := by
  obtain ⟨c, _hc, he, hi⟩ := exists_coded_enumeration hI0 B H 3 hcard
  have h0 : (0 : M) < 3 := by norm_num
  have h1 : (1 : M) < 3 := by norm_num
  have h2 : (2 : M) < 3 := by norm_num
  exact ⟨⟨seqAt B c 0, seqAt B c 1, seqAt B c 2,
    hi 0 1 zero_lt_one h1, hi 1 2 one_lt_two h2,
    ⟨(he 0 h0).1, (he 0 h0).2.1⟩,
    ⟨(he 1 h1).1, (he 1 h1).2.1⟩,
    ⟨(he 2 h2).1, (he 2 h2).2.1⟩⟩⟩

theorem exists_coded_transfer (hI0 : ModelsISigma 0 M ∅)
    {F : Λ → Pair M → Fin 3 → M} {Y Y₀ : Set M} (d H : M)
    (C : TransferContext F Y Y₀ (maskSet d H)) (A : AnchorMotion Y₀ C.anchors)
    (hrange : ∀ x ∈ C.anchors,
      A.forward x = C.target.middle₁ ∨ A.forward x = C.target.middle₂)
    (hinc : IncreasingTripleMaps F C.target.support)
    (hbound : ∀ ℓ r, r.In C.target.support → ∀ c, F ℓ r c < d)
    (hR : Delta0Definable (fun v : Fin 2 → M ↦
      ValueTransfer F C.baseline Y₀ C.target.support A.forward (v 0) (v 1))) :
    ∃ e < exp2 (d * d), ∃ H' < exp2 d,
      cardMask d H' = cardMask d H ∧
      TripleImageClique F C.target.support (maskSet d H') ∧
      (∀ x < d, bitM H x = 1 → seqAt d e x < d ∧
        ValueTransfer F C.baseline Y₀ C.target.support A.forward x (seqAt d e x)) ∧
      (∀ z < d, bitM H' z = 1 ↔ ∃ x < d, bitM H x = 1 ∧ seqAt d e x = z) := by
  classical
  have hbit : Delta0Definable (fun v : Fin 2 → M ↦ bitM H (v 0) = 1) :=
    (Delta0Function.bit hI0 (.const H) (.var 0)).eq (.const 1)
  have hgraph := (hbit.and hR).or
    (hbit.not.and ((Delta0Function.var (1 : Fin 2)).eq (.const 0)))
  have htotal : ∀ x < d, ∃ y < exp2 d,
      (bitM H x = 1 ∧ ValueTransfer F C.baseline Y₀ C.target.support A.forward x y) ∨
        (bitM H x ≠ 1 ∧ y = 0) := by
    intro x hx
    by_cases hHx : bitM H x = 1
    · obtain ⟨y, hy⟩ := C.transfer_total A hrange (show x ∈ maskSet d H from ⟨hx, hHx⟩)
      obtain ⟨α, s, r, hs, hr, hxs, hyr, hadm⟩ := hy
      have hyb : y < d := hyr ▸ hbound α.1 r hr α.2
      exact ⟨y, lt_trans hyb (lt_exp2 d),
        Or.inl ⟨hHx, α, s, r, hs, hr, hxs, hyr, hadm⟩⟩
    · exact ⟨0, exp2_pos d, Or.inr ⟨hHx, rfl⟩⟩
  obtain ⟨e, he, hes⟩ := hgraph.exists_seq_code hI0 d d htotal
  let f : M → M := seqAt d e
  have hfR : ∀ x ∈ maskSet d H,
      ValueTransfer F C.baseline Y₀ C.target.support A.forward x (f x) := by
    intro x hx
    rcases hes x hx.1 with h | h
    · exact h.2
    · exact (h.1 hx.2).elim
  have hfb : ∀ x < d, bitM H x = 1 → f x < d := by
    intro x hx hHx
    obtain ⟨α, _s, r, _hs, hr, _he, hfr, _hadm⟩ := hfR x ⟨hx, hHx⟩
    exact hfr ▸ hbound α.1 r hr α.2
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    Delta0Function.seq hI0 (.const d) (.const e) (.var 0)
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM H (v 1) = 1 ∧ f (v 1) = v 0) :=
    ((Delta0Function.bit hI0 (.const H) (.var 1)).eq (.const 1)).and
      ((Delta0Function.seq hI0 (.const d) (.const e) (.var 1)).eq (.var 0))
  obtain ⟨H', hH', hHs⟩ := (hp.bounded_ex (.const d)).exists_bitmask hI0 d
  have hinj := C.transfer_function_injective A f hfR
  have hcard := cardMask_definable_injective_image hI0 d H d H' f hf hfb
    (fun x hx hHx y hy hHy ↦ hinj ⟨hx, hHx⟩ ⟨hy, hHy⟩)
    (fun z hz ↦ hHs z hz)
  have hset : maskSet d H' = f '' maskSet d H := by
    ext z
    constructor
    · rintro ⟨hz, hHz⟩
      obtain ⟨x, hx, hHx, hfx⟩ := (hHs z hz).mp hHz
      exact ⟨x, ⟨hx, hHx⟩, hfx⟩
    · rintro ⟨x, ⟨hx, hHx⟩, rfl⟩
      exact ⟨hfb x hx hHx, (hHs _ (hfb x hx hHx)).mpr ⟨x, hx, hHx, rfl⟩⟩
  refine ⟨e, he, H', hH', hcard, ?_, ?_, fun z hz ↦ hHs z hz⟩
  · rw [hset]
    exact C.transfer_function_clique A hrange hinc f hfR
  · exact fun x hx hHx ↦ ⟨hfb x hx hHx, hfR x ⟨hx, hHx⟩⟩

end Pigeonhole_Principle.Thinning
