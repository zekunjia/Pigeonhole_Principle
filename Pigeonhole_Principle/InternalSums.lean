module

public import Pigeonhole_Principle.CodedWeightSums
public import Pigeonhole_Principle.CodedSetOperations

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def IsInternalSum (B : M) (f F : M → M) : Prop :=
  F 0 = 0 ∧ ∀ x < B, F (x + 1) = F x + f x

theorem exists_internal_sum_family {n : ℕ} {f : (Fin (n + 1) → M) → M}
    (hI0 : ModelsISigma 0 M ∅) (hf : Delta0Function f) (B K : M)
    (hbound : ∀ (v : Fin n → M) x, x < B → f (Fin.snoc v x) < exp2 K) :
    ∃ F : (Fin (n + 1) → M) → M, Delta0Function F ∧
      (∀ w, F w ≤ weightCopyBound B K) ∧
      ∀ v : Fin n → M,
        IsInternalSum B (fun x ↦ f (Fin.snoc v x)) (fun x ↦ F (Fin.snoc v x)) := by
  obtain ⟨r, _, hrb, hrs⟩ := hf.exists_tabulation hI0 K B hbound
  obtain ⟨A, _, _, hA⟩ := exists_full_mask hI0 B
  have hfowner : Delta0Function (fun w : Fin (n + 2) → M ↦
      f (Fin.snoc (fun j ↦ w j.castSucc.castSucc) (mUnpair1 (w (Fin.last (n + 1)))))) :=
    hf.snoc_comp (fun j w ↦ w j.castSucc.castSucc)
      (fun j ↦ .var j.castSucc.castSucc)
      (Delta0Function.unpairLeft hI0 (.var (Fin.last (n + 1))))
  have howner := Delta0Function.unpairLeft hI0 (.var (Fin.last (n + 1)))
  have hlabel := Delta0Function.unpairRight hI0 (.var (Fin.last (n + 1)))
  have hpred : Delta0Definable (fun w : Fin (n + 2) → M ↦
      mUnpair1 (w (Fin.last (n + 1))) < B ∧
      mUnpair2 (w (Fin.last (n + 1))) <
        f (Fin.snoc (fun j ↦ w j.castSucc.castSucc) (mUnpair1 (w (Fin.last (n + 1))))) ∧
      mUnpair1 (w (Fin.last (n + 1))) < w (Fin.last n).castSucc) :=
    (howner.lt (.const B)).and ((hlabel.lt hfowner).and (howner.lt (.var (Fin.last n).castSucc)))
  obtain ⟨g, hg, hgb, hgs⟩ := hpred.exists_bitmask_function hI0 (weightCopyBound B K)
  let F : (Fin (n + 1) → M) → M := fun w ↦ cardMask (weightCopyBound B K) (g w)
  refine ⟨F, Delta0Function.card hI0 (.const _) hg, fun w ↦ cardMask_le hI0 _ _, ?_⟩
  intro v
  let μ : CodedWeight B A := CodedWeight.ofRow hI0 B A K (r v) (hrb v)
  have hprefix (x : M) : μ.IsPrefix x (g (Fin.snoc v x)) := by
    refine ⟨hgb _, fun p hp ↦ ?_⟩
    rw [hgs (Fin.snoc v x) p hp]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [μ.copies_spec p hp]
    change (mUnpair1 p < B ∧ mUnpair2 p < f (Fin.snoc v (mUnpair1 p)) ∧ mUnpair1 p < x) ↔
      (mUnpair1 p < B ∧ bitM A (mUnpair1 p) = 1 ∧ mUnpair2 p < seqAt K (r v) (mUnpair1 p)) ∧
        mUnpair1 p < x
    constructor
    · rintro ⟨hx, hj, hpx⟩
      exact ⟨⟨hx, hA _ hx, by rwa [hrs v _ hx]⟩, hpx⟩
    · rintro ⟨⟨hx, _, hj⟩, hpx⟩
      exact ⟨hx, by rwa [hrs v _ hx] at hj, hpx⟩
  refine ⟨μ.prefix_zero_card hI0 (hprefix 0), fun x hx ↦ ?_⟩
  have hs := μ.prefix_succ_card hI0 hx (hprefix x) (hprefix (x + 1))
  change F (Fin.snoc v (x + 1)) = F (Fin.snoc v x) + bitM A x * seqAt K (r v) x at hs
  simpa only [hA x hx, one_mul, hrs v x hx] using hs

theorem IsInternalSum.exists_code (hI0 : ModelsISigma 0 M ∅)
    {B : M} {f F : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hs : IsInternalSum B f F) (K : M) (hb : ∀ x ≤ B, F x < exp2 K) :
    ∃ c < exp2 (K * (B + 1)), seqAt K c 0 = 0 ∧
      (∀ x < B, seqAt K c (x + 1) = seqAt K c x + f x) ∧
      ∀ x ≤ B, seqAt K c x = F x := by
  obtain ⟨c, hc, hcs⟩ := hF.exists_seq_code hI0 K (B + 1)
    (fun x hx ↦ hb x (lt_add_one_iff.mp hx))
  have heq (x : M) (hx : x ≤ B) : seqAt K c x = F x := hcs x (lt_add_one_iff.mpr hx)
  exact ⟨c, hc, (heq 0 zero_le).trans hs.1,
    fun x hx ↦ by rw [heq (x + 1) (add_one_le_iff.mpr hx), heq x hx.le, hs.2 x hx], heq⟩

theorem IsInternalSum.congr (hI0 : ModelsISigma 0 M ∅) {B : M}
    {f g F G : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hs : IsInternalSum B f F) (ht : IsInternalSum B g G)
    (heq : ∀ x < B, f x = g x) : ∀ x ≤ B, F x = G x := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ B → F (v 0) = G (v 0)) :=
    ((Delta0Function.var 0).le (.const B)).imp (hF.eq hG)
  have hz : (0 : M) ≤ B → F 0 = G 0 := fun _ ↦ hs.1.trans ht.1.symm
  have hstep (x : M) (hx : x ≤ B → F x = G x) (hxB : x + 1 ≤ B) :
      F (x + 1) = G (x + 1) := by
    have hlt := add_one_le_iff.mp hxB
    rw [hs.2 x hlt, ht.2 x hlt, hx hlt.le, heq x hlt]
  exact fun x hx ↦ hd.induction hI0 hz hstep x hx

theorem IsInternalSum.mono (hI0 : ModelsISigma 0 M ∅) {B : M}
    {f g F G : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hs : IsInternalSum B f F) (ht : IsInternalSum B g G)
    (hle : ∀ x < B, f x ≤ g x) : ∀ x ≤ B, F x ≤ G x := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ B → F (v 0) ≤ G (v 0)) :=
    ((Delta0Function.var 0).le (.const B)).imp (hF.le hG)
  have hz : (0 : M) ≤ B → F 0 ≤ G 0 := by simp only [hs.1, ht.1, le_refl, implies_true]
  have hstep (x : M) (hx : x ≤ B → F x ≤ G x) (hxB : x + 1 ≤ B) :
      F (x + 1) ≤ G (x + 1) := by
    have hlt := add_one_le_iff.mp hxB
    rw [hs.2 x hlt, ht.2 x hlt]
    exact add_le_add (hx hlt.le) (hle x hlt)
  exact fun x hx ↦ hd.induction hI0 hz hstep x hx

theorem IsInternalSum.add {B : M} {f g F G : M → M}
    (hs : IsInternalSum B f F) (ht : IsInternalSum B g G) :
    IsInternalSum B (fun x ↦ f x + g x) (fun x ↦ F x + G x) := by
  refine ⟨by dsimp only; rw [hs.1, ht.1, zero_add], fun x hx ↦ ?_⟩
  dsimp only
  rw [hs.2 x hx, ht.2 x hx]
  ac_rfl

theorem IsInternalSum.mul_left {B : M} {f F : M → M}
    (hs : IsInternalSum B f F) (c : M) :
    IsInternalSum B (fun x ↦ c * f x) (fun x ↦ c * F x) := by
  exact ⟨by dsimp only; rw [hs.1, mul_zero], fun x hx ↦ by dsimp only; rw [hs.2 x hx, mul_add]⟩

theorem IsInternalSum.constant (B c : M) :
    IsInternalSum B (fun _ ↦ c) (fun x ↦ x * c) :=
  ⟨zero_mul c, fun _ _ ↦ by dsimp only; rw [add_mul, one_mul]⟩

theorem IsInternalSum.zero (B : M) :
    IsInternalSum B (fun _ ↦ (0 : M)) (fun _ ↦ (0 : M)) :=
  ⟨rfl, fun _ _ ↦ (zero_add 0).symm⟩

theorem IsInternalSum.card (hI0 : ModelsISigma 0 M ∅) (B A : M) :
    IsInternalSum B (fun x ↦ bitM A x) (fun x ↦ cardMask x A) :=
  ⟨le_antisymm (cardMask_le hI0 0 A) zero_le, fun x _ ↦ cardMask_succ hI0 x A⟩

structure InternalSumFamily {n : ℕ} (B : M) (f : (Fin (n + 1) → M) → M) where
  sum : (Fin (n + 1) → M) → M
  definable : Delta0Function sum
  bound : M
  le_bound : ∀ v, sum v ≤ bound
  spec : ∀ v : Fin n → M,
    IsInternalSum B (fun x ↦ f (Fin.snoc v x)) (fun x ↦ sum (Fin.snoc v x))

noncomputable def InternalSumFamily.ofBound {n : ℕ}
    {f : (Fin (n + 1) → M) → M} (hI0 : ModelsISigma 0 M ∅)
    (hf : Delta0Function f) (B K : M)
    (hbound : ∀ (v : Fin n → M) x, x < B → f (Fin.snoc v x) < exp2 K) :
    InternalSumFamily B f := by
  classical
  let h := exists_internal_sum_family hI0 hf B K hbound
  exact ⟨Classical.choose h, (Classical.choose_spec h).1, weightCopyBound B K,
    (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩

theorem InternalSumFamily.spec_binary {B : M} {f : (Fin 2 → M) → M}
    (F : InternalSumFamily B f) (i : M) :
    IsInternalSum B (fun x ↦ f ![i, x]) (fun x ↦ F.sum ![i, x]) := by
  have hv (x : M) : Fin.snoc ![i] x = ![i, x] := by
    ext j
    fin_cases j <;> rfl
  simpa only [hv] using F.spec ![i]

theorem Delta0Function.binary_comp {n : ℕ} {F : (Fin 2 → M) → M}
    (hF : Delta0Function F) {g h : (Fin n → M) → M}
    (hg : Delta0Function g) (hh : Delta0Function h) :
    Delta0Function (fun v ↦ F ![g v, h v]) := by
  refine (hF.comp ![g, h] (by intro i; fin_cases i <;> assumption)).congr (fun v ↦ ?_)
  congr 1
  ext i
  fin_cases i <;> rfl

end Pigeonhole_Principle
