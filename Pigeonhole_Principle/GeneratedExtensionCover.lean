module

public import Pigeonhole_Principle.CodedSkolemCover
public import Pigeonhole_Principle.CountableElementaryEndExtension
public import Pigeonhole_Principle.SeparatorDefinitions

@[expose] public section

namespace Pigeonhole_Principle.CodedSkolemCover

open ExpArith Randomness

universe u
variable {M N : Type u} [ExpArith M] [ExpArith N]

structure CodedCover (e : M → N) (j : N) where
  domainCode : ℕ → N
  graphCode : ℕ → N
  oldBound : ℕ → M
  below : ∀ n, e (oldBound n) < separatorRange j
  domain : ∀ n x, bitM (domainCode n) x = 1 ↔ ∃ y, bitM (graphCode n) (mPair x y) = 1
  bounds : ∀ n x y, bitM (graphCode n) (mPair x y) = 1 →
    x < separatorDomain j ∧ y < e (oldBound n)
  functional : ∀ n x y z, bitM (graphCode n) (mPair x y) = 1 →
    bitM (graphCode n) (mPair x z) = 1 → y = z
  injective : ∀ n x z y, bitM (graphCode n) (mPair x y) = 1 →
    bitM (graphCode n) (mPair z y) = 1 → x = z
  persists : ∀ n x y, bitM (graphCode n) (mPair x y) = 1 →
    bitM (graphCode (n+1)) (mPair x y) = 1
  covers : ∀ x < separatorDomain j, ∃ n, bitM (domainCode n) x = 1

theorem coded_cover_of_skolem_presentation {e : M → N} (he : IsFirstOrderElementary e)
    (hPA : ModelsFirstOrderPA N) (j : N) (above : ∀ a : M, e a < j)
    (F : ℕ → N → N) (definable : ∀ i, FirstOrderFunction (fun w : Fin 1 → N ↦ F i (w 0)))
    (generated : ∀ x < separatorDomain j, ∃ i, ∃ a : M, F i (e a) = x)
    (cofinal : ∃ seq : ℕ → M, ∀ a, ∃ k, a < seq k) :
    Nonempty (CodedCover e j) := by
  classical
  have he0 : IsSigmaElementary 0 e := he.sigma 0
  obtain ⟨seq, hseq⟩ := cofinal
  obtain ⟨pairs, onto⟩ := exists_surjective_nat (ℕ × ℕ)
  let b (n : ℕ) := seq (pairs n).2
  let f (n : ℕ) := F (pairs n).1
  have hcover (x : N) (hx : x < separatorDomain j) :
      ∃ n, ∃ t < (e ∘ b) n, f n t = x := by
    obtain ⟨i, a, ha⟩ := generated x hx
    obtain ⟨k, hk⟩ := hseq a
    obtain ⟨n, hn⟩ := onto (i,k)
    refine ⟨n, e a, ?_, ?_⟩
    · simpa only [Function.comp_apply, b, hn] using (he0.lt_iff _ _).mp hk
    · simpa only [f, hn] using ha
  obtain ⟨C, G, hdom, hb, hfun, hinj, hext, hcov⟩ :=
    exists_coded_cover_of_skolem_ranges hPA (separatorDomain j) f
      (fun n ↦ definable (pairs n).1) (e ∘ b) hcover
  have starts (n : ℕ) : e (blockStart b n) = blockStart (e ∘ b) n := by
    induction n with
    | zero => exact he0.map_zero
    | succ n ih => rw [blockStart, he0.map_add, ih]; rfl
  exact ⟨⟨C, G, blockStart b, fun n ↦ (above _).trans (lt_exp2 j), hdom,
    fun n x y h ↦ by simpa only [starts] using hb n x y h,
    hfun, hinj, hext, hcov⟩⟩

theorem exists_countable_extension_with_coded_cover [Countable M] (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N) (j : N), IsFirstOrderElementary e ∧ Countable N ∧
        ModelsFirstOrderPA N ∧ (∀ (a : M) (y : N), y ≤ e a → ∃ b, e b = y) ∧
        (∀ a, e a < j) ∧ Nonempty (CodedCover e j) := by
  classical
  obtain ⟨N, arith, e, he, count, hN, initial, j, above⟩ :=
    exists_countable_proper_elementary_end_extension hPA
  let _ := arith
  let _ := count
  obtain ⟨elems, onto⟩ := exists_surjective_nat N
  obtain ⟨old, oldOnto⟩ := exists_surjective_nat M
  refine ⟨N, arith, e, j, he, count, hN, initial, above,
    coded_cover_of_skolem_presentation he hN j above (fun i _ ↦ elems i)
      (fun i ↦ FirstOrderFunction.const (elems i)) ?_ ?_⟩
  · intro x _
    obtain ⟨i, hi⟩ := onto x
    exact ⟨i, 0, hi⟩
  · exact ⟨old, fun a ↦ by
      obtain ⟨k, hk⟩ := oldOnto (a+1)
      exact ⟨k, hk ▸ ExpArith.lt_add_one a⟩⟩

end Pigeonhole_Principle.CodedSkolemCover
