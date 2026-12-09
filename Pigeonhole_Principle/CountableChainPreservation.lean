module

public import Pigeonhole_Principle.CountableChainLogic
public import Pigeonhole_Principle.Cuts
public import Pigeonhole_Principle.ConcentrationTransfer

@[expose] public section

namespace Pigeonhole_Principle

universe u

def IsCofinalMap {M N : Type u} [LE N] (e : M → N) : Prop :=
  ∀ y : N, ∃ x : M, y ≤ e x

theorem IsCofinalMap.refl {M : Type u} [Preorder M] : IsCofinalMap (id : M → M) :=
  fun x ↦ ⟨x, le_rfl⟩

theorem IsCofinalMap.comp {M N P : Type u} [Preorder N] [Preorder P]
    {e : M → N} {f : N → P} (he : IsCofinalMap e) (hf : IsCofinalMap f)
    (hm : Monotone f) : IsCofinalMap (f ∘ e) := by
  intro z
  obtain ⟨y, hy⟩ := hf z
  obtain ⟨x, hx⟩ := he y
  exact ⟨x, hy.trans (hm hx)⟩

namespace WitnessSystem

variable {n k : ℕ} {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]
  {e : M → N} {f : N → P}

theorem map_comp (S : WitnessSystem n M) (he : IsSigmaElementary k e)
    (hf : IsSigmaElementary k f) :
    (S.map he).map hf = S.map (hf.comp he) := by
  cases S
  rfl

theorem map_congr (S : WitnessSystem n M) {g : M → N}
    (he : IsSigmaElementary k e) (hg : IsSigmaElementary k g) (h : e = g) :
    S.map he = S.map hg := by
  cases h
  rfl

theorem map_id (S : WitnessSystem n M) : S.map (IsSigmaElementary.refl k) = S := by
  cases S
  rfl

end WitnessSystem

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)

theorem of_cofinal (hC : ∀ i j (h : i ≤ j), IsCofinalMap (C.transition i j h))
    (i : ℕ) : IsCofinalMap (C.of i) := by
  intro x
  obtain ⟨j, hij, y, rfl⟩ := C.exists_of_above i x
  obtain ⟨a, ha⟩ := hC i j hij y
  refine ⟨a, ?_⟩
  rw [← C.of_transition i j hij a, C.of_le_of]
  exact ha

theorem leavesCutUnfilled_limit (I : Set (C.Model 0))
    (hI : ∀ j, LeavesCutUnfilled (C.transition 0 j (Nat.zero_le j)) I) :
    LeavesCutUnfilled (C.of 0) I := by
  intro x
  obtain ⟨j, y, rfl⟩ := C.exists_of x
  rcases hI j y with ⟨a, ha, hya⟩ | ⟨b, hb, hby⟩
  · refine Or.inl ⟨a, ha, ?_⟩
    rw [← C.of_transition 0 j (Nat.zero_le j) a, C.of_le_of]
    exact hya
  · refine Or.inr ⟨b, hb, ?_⟩
    rw [← C.of_transition 0 j (Nat.zero_le j) b, C.of_le_of]
    exact hby

theorem map_transition_limit {r : ℕ} (i j : ℕ) (h : i ≤ j)
    (S : WitnessSystem r (C.Model i)) :
    (S.map (C.elementary i j h)).map (C.of_elementary j) = S.map (C.of_elementary i) := by
  rw [S.map_comp]
  apply S.map_congr
  funext x
  exact C.of_transition i j h x

variable {n : ℕ} (D : ArithmeticChain.{u} (n + 2))

theorem rowConcentrated_limit
    (hI : ∀ i, ModelsFirstOrderISigma (n + 1) (D.Model i))
    (i : ℕ) (S : WitnessSystem (n + 1) (D.Model i))
    (hconc : ∀ j (h : i ≤ j), (S.map (D.elementary i j h)).RowConcentrated) :
    (S.map (D.of_elementary i)).RowConcentrated := by
  have hK : ModelsFirstOrderISigma (n + 1) D.Limit := D.limit_modelsISigma (Nat.le_succ (n + 1)) hI
  have hK0 : ModelsISigma 0 D.Limit ∅ := (modelsFirstOrderISigma_iff 0 D.Limit).mp hK.zero
  intro K c hc L d hd hpos q hq
  obtain ⟨j, hij, v, hv⟩ := D.exists_tuple_above i ![K, c, L, d]
  have hv0 : D.of j (v 0) = K := congrFun hv 0
  have hv1 : D.of j (v 1) = c := congrFun hv 1
  have hv2 : D.of j (v 2) = L := congrFun hv 2
  have hv3 : D.of j (v 3) = d := congrFun hv 3
  let T := S.map (D.elementary i j hij)
  have heq : T.map (D.of_elementary j) = S.map (D.of_elementary i) :=
    D.map_transition_limit i j hij S
  have hj0 : ModelsISigma 0 (D.Model j) ∅ := (modelsFirstOrderISigma_iff 0 (D.Model j)).mp (ModelsFirstOrderISigma.zero (hI j))
  have hc' : v 1 < ExpArith.exp2 (v 0 * T.bound) := by
    apply IsSigmaElementary.rowCodeBound_iff (D.of_elementary j) T.bound (v 0) (v 1) |>.mpr
    rw [hv0, hv1]
    simpa only [← heq, WitnessSystem.map_bound] using hc
  have hd' : CodedRowSum T.bound T.code (v 0) (v 1) (v 2) (v 3) := by
    apply (IsSigmaElementary.codedRowSum_iff (D.of_elementary j) hj0 hK0 T.bound T.code
      (v 0) (v 1) (v 2) (v 3)).mpr
    rw [hv0, hv1, hv2, hv3]
    simpa only [← heq, WitnessSystem.map_bound, WitnessSystem.map_code] using hd
  have hp' : 0 < ExpArith.seqAt (v 2) (v 3) T.bound := by
    apply (IsSigmaElementary.rowSumPositive_iff (D.of_elementary j) hj0 hK0 (v 2) (v 3) T.bound).mpr
    rw [hv2, hv3]
    simpa only [← heq, WitnessSystem.map_bound] using hpos
  have hs : T.RowConcentrationAt q (v 0) (v 1) (v 2) (v 3) :=
    hconc j hij (v 0) (v 1) hc' (v 2) (v 3) hd' hp' q hq
  have ht := (T.rowConcentrationAt_map_iff (D.of_elementary j) (hI j) hK q
    (v 0) (v 1) (v 2) (v 3)).mp hs
  rw [heq, hv0, hv1, hv2, hv3] at ht
  exact ht

end ArithmeticChain

end Pigeonhole_Principle
