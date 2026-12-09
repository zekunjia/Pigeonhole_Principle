module

public import Pigeonhole_Principle.CodedSetOperations
public import Pigeonhole_Principle.FinitePartition
public import Pigeonhole_Principle.CodedChoice
public import Pigeonhole_Principle.Hypergraph
public import Pigeonhole_Principle.ProfileBounds
public import Pigeonhole_Principle.ProfileRefinement
public import Pigeonhole_Principle.StemDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_append_increasing (hI0 : ModelsISigma 0 M ∅)
    (B s α p : M) (hα : α < exp2 (B * s)) (hp : p < B)
    (hbound : ∀ j < s, seqAt B α j < B)
    (hinc : ∀ j l : M, j < l → l < s → seqAt B α j < seqAt B α l)
    (hpAbove : ∀ j < s, seqAt B α j < p) :
    ∃ β < exp2 (B * (s + 1)), seqAt B β s = p ∧
      (∀ j < s, seqAt B β j = seqAt B α j) ∧
      (∀ j < s + 1, seqAt B β j < B) ∧
      (∀ j l : M, j < l → l < s + 1 → seqAt B β j < seqAt B β l) := by
  have hpExp : p < exp2 B := lt_trans hp (lt_exp2 B)
  obtain ⟨hβ, hnew, hold⟩ := seqAt_append hI0 hα hpExp
  refine ⟨α + exp2 (B * s) * p, hβ, hnew, hold, ?_, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hjs | hjs
    · rw [hold j hjs]
      exact hbound j hjs
    · rw [hjs, hnew]
      exact hp
  · intro j l hjl hl
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hl) with hls | hls
    · rw [hold j (lt_trans hjl hls), hold l hls]
      exact hinc j l hjl hls
    · subst l
      rw [hold j hjl, hnew]
      exact hpAbove j hjl

theorem GoodStem.append_after_refinement {r : ℕ}
    {F : (Fin (r + 1) → M) → M} {B α s A β D p : M}
    (hgood : GoodStem r F B α s A)
    (hp : p < B) (hpA : bitM A p = 1)
    (hnew : seqAt B β s = p)
    (hold : ∀ j < s, seqAt B β j = seqAt B α j)
    (hsub : MaskSubset B D A)
    (hgreater : ∀ x < B, bitM D x = 1 → p < x)
    (hprofile : ∀ v : Fin r → M, (∀ j, v j < s + 1) →
      ∀ x < B, ∀ y < B, bitM D x = 1 → bitM D y = 1 →
        F (Fin.snoc (fun j ↦ seqAt B β (v j)) x) =
          F (Fin.snoc (fun j ↦ seqAt B β (v j)) y)) :
    GoodStem r F B β (s + 1) D := by
  obtain ⟨hbound, hinc, habove, hstable⟩ := hgood
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hjs | hjs
    · rw [hold j hjs]
      exact hbound j hjs
    · rw [hjs, hnew]
      exact hp
  · intro j _hj l hl hjl
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hl) with hls | hls
    · rw [hold j (lt_trans hjl hls), hold l hls]
      exact hinc j (lt_trans hjl hls) l hls hjl
    · subst l
      rw [hold j hjl, hnew]
      exact habove j hjl p hp hpA
  · intro j hj x hx hDx
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hjs | hjs
    · rw [hold j hjs]
      exact habove j hjs x hx (hsub x hx hDx)
    · rw [hjs, hnew]
      exact hgreater x hx hDx
  · intro v hv x hx y hy hfutureX hfutureY
    by_cases hvOld : ∀ j, v j < s
    · have hprefix : (fun j ↦ seqAt B β (v j)) = (fun j ↦ seqAt B α (v j)) :=
        funext (fun j ↦ hold (v j) (hvOld j))
      have hfuture (z : M) (hz : z < B)
          (hf : StemFuture B β (s + 1) D v z) : StemFuture B α s A v z := by
        rcases hf with ⟨t, ht, hvt, htz⟩ | hDz
        · rcases lt_or_eq_of_le (lt_add_one_iff.mp ht) with hts | hts
          · exact Or.inl ⟨t, hts, hvt, (hold t hts).symm.trans htz⟩
          · right
            have hpz : p = z := by simpa only [hts, hnew] using htz
            simpa only [← hpz] using hpA
        · exact Or.inr (hsub z hz hDz)
      rw [hprefix]
      exact hstable v hvOld x hx y hy (hfuture x hx hfutureX) (hfuture y hy hfutureY)
    · have hres (z : M) (hf : StemFuture B β (s + 1) D v z) : bitM D z = 1 := by
        rcases hf with ⟨t, ht, hvt, _htz⟩ | hDz
        · exact (hvOld (fun j ↦ lt_of_lt_of_le (hvt j) (lt_add_one_iff.mp ht))).elim
        · exact hDz
      exact hprofile v hv x hx y hy (hres x hfutureX) (hres y hfutureY)

theorem goodStem_zero {r : ℕ} (hr : 0 < r)
    (F : (Fin (r + 1) → M) → M) (B A : M) : GoodStem r F B 0 0 A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (not_lt_of_ge zero_le hj).elim
  · intro j hj
    exact (not_lt_of_ge zero_le hj).elim
  · intro j hj
    exact (not_lt_of_ge zero_le hj).elim
  · intro v hv
    exact (not_lt_of_ge zero_le (hv ⟨0, hr⟩)).elim

theorem stemExists_zero (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    (F : (Fin (r + 1) → M) → M) (Q k : M) :
    StemExists r F (exp2 (profileExponent r Q k * Q)) Q k 0 := by
  intro t _ht hQt
  have htQ : t = Q := by simpa only [zero_add] using hQt
  obtain ⟨A, hA, hcard, _hbits⟩ :=
    exists_full_mask hI0 (exp2 (profileExponent r Q k * Q))
  refine ⟨0, exp2_pos _, A, hA, exp2_pos _, ?_,
    goodStem_zero hr F _ A⟩
  rw [htQ, hcard]

theorem StemExists.step_of_profile_refinement (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {F : (Fin (r + 1) → M) → M} {B Q k s : M}
    (hrefine : ∀ (β u D a : M), u ≤ Q →
      profileBound r Q k * a ≤ cardMask B D →
      ∃ H < exp2 B, cardMask B H = a ∧ MaskSubset B H D ∧
        ∀ v : Fin r → M, (∀ j, v j < u) →
          ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 →
            F (Fin.snoc (fun j ↦ seqAt B β (v j)) x) =
              F (Fin.snoc (fun j ↦ seqAt B β (v j)) y))
    (hs : StemExists r F B Q k s) : StemExists r F B Q k (s + 1) := by
  intro t _ht hsum
  have hsQ : s + 1 ≤ Q := by
    rw [← hsum]
    exact le_add_of_nonneg_right zero_le
  have hsum' : s + (t + 1) = Q := by
    simpa only [add_assoc, add_comm, add_left_comm] using hsum
  have htQ : t + 1 ≤ Q := by
    rw [← hsum']
    exact le_add_of_nonneg_left zero_le
  obtain ⟨α, _hαQ, A, hA, hα, hsize, hgood⟩ := hs (t + 1) htQ hsum'
  obtain ⟨p, hp, hpA, D, _hD, hdel, hDbits⟩ :=
    exists_delete_least_bit hI0 B A hA (lt_of_lt_of_le (exp2_pos _) hsize)
  have hsizeD : profileBound r Q k * exp2 (profileExponent r Q k * t) ≤
      cardMask B D := profile_delete_size hsize hdel
  obtain ⟨β, hβ, hnew, hold, _hβbound, _hβinc⟩ := exists_append_increasing
    hI0 B s α p hα hp hgood.1
      (fun j l hjl hl ↦ hgood.2.1 j (lt_trans hjl hl) l hl hjl)
      (fun j hj ↦ hgood.2.2.1 j hj p hp hpA)
  obtain ⟨H, hH, hcardH, hsubHD, hprofile⟩ :=
    hrefine β (s + 1) D (exp2 (profileExponent r Q k * t)) hsQ hsizeD
  have hsubHA : MaskSubset B H A := by
    intro x hx hHx
    exact ((hDbits x hx).mp (hsubHD x hx hHx)).1
  have hgreater : ∀ x < B, bitM H x = 1 → p < x := by
    intro x hx hHx
    exact ((hDbits x hx).mp (hsubHD x hx hHx)).2
  refine ⟨β, lt_of_lt_of_le hβ
    (exp2_mono (mul_le_mul_of_nonneg_left hsQ zero_le)),
    H, hH, hβ, hcardH.ge, ?_⟩
  exact hgood.append_after_refinement hp hpA hnew hold hsubHA hgreater hprofile

theorem StemExists.step (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F)
    {B Q k s : M} (hcolor : ∀ v, F v < k) (hk : 0 < k)
    (hs : StemExists r F B Q k s) : StemExists r F B Q k (s + 1) :=
  StemExists.step_of_profile_refinement hI0
    (fun β u D a hu hsize ↦ exists_profile_refinement hI0 hF hcolor
      B Q β u D a hk hu hsize) hs

theorem GoodStem.endHomogeneous {r : ℕ}
    {F : (Fin (r + 1) → M) → M} {B α q A : M}
    (hgood : GoodStem r F B α (q + 1) A)
    (v : Fin r → M) (hv : ∀ j, v j < q)
    (t : M) (ht : t < q + 1) (hvt : ∀ j, v j < t) :
    F (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α t)) =
      F (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α q)) := by
  have hq : q < q + 1 := ExpArith.lt_add_one q
  exact hgood.2.2.2 v (fun j ↦ lt_trans (hv j) hq)
    _ (hgood.1 t ht) _ (hgood.1 q hq)
    (Or.inl ⟨t, ht, hvt, rfl⟩) (Or.inl ⟨q, hq, hv, rfl⟩)

theorem exists_goodStem (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F)
    {k : M} (hcolor : ∀ v, F v < k) (hk : 0 < k) (Q : M) :
    let B := exp2 (profileExponent r Q k * Q)
    ∃ α < exp2 (B * Q), ∃ A < exp2 B, GoodStem r F B α Q A := by
  let B := exp2 (profileExponent r Q k * Q)
  have hall : ∀ s, StemExists r F B Q k s :=
    (delta0_stemExists hI0 hF B Q k).induction hI0
      (stemExists_zero hI0 hr F Q k)
      (fun _ hs ↦ StemExists.step hI0 hF hcolor hk hs)
  obtain ⟨α, hα, A, hA, _hα', _hcard, hgood⟩ :=
    hall Q 0 zero_le (add_zero Q)
  exact ⟨α, hα, A, hA, hgood⟩

end Pigeonhole_Principle
