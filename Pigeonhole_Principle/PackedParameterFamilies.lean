module

public import Pigeonhole_Principle.ArithDefinability
public import Pigeonhole_Principle.PartitionPairCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

omit [ExpArith M] in
theorem append_four {p : ℕ} (v : Fin p → M) (x y z w : M) :
    Fin.append v ![x, y, z, w] =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z) w := by
  have h : ![x, y, z, w] = Fin.snoc (Fin.snoc ![x, y] z) w := by
    ext i
    fin_cases i <;> simp
  rw [h, Fin.append_snoc, Fin.append_snoc, append_two]

noncomputable def packedParameters {p : ℕ} (q : M) : Fin p → M :=
  tupleDecode (mUnpair1 q) (mUnpair2 q)

theorem exists_packedParameters (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (v : Fin p → M) : ∃ q : M, packedParameters q = v := by
  let K : M := (∑ i, v i) + 1
  have hv : ∀ i, v i < exp2 K := by
    intro i
    have hle : v i ≤ ∑ j, v j := Finset.single_le_sum
      (fun _ _ ↦ (zero_le : (0 : M) ≤ _)) (Finset.mem_univ i)
    exact lt_trans (lt_of_le_of_lt hle (ExpArith.lt_add_one _)) (lt_exp2 K)
  refine ⟨mPair K (tupleCode K v), ?_⟩
  simp only [packedParameters, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact tupleDecode_tupleCode hI0 K v hv

theorem Delta0Function.packedParameter {p q : ℕ}
    (hI0 : ModelsISigma 0 M ∅) {f : (Fin q → M) → M}
    (hf : Delta0Function f) (i : Fin p) :
    Delta0Function (fun w ↦ packedParameters (f w) i) :=
  Delta0Function.tupleDecode hI0 (.unpairLeft hI0 hf) (.unpairRight hI0 hf) i

theorem PiDefinable.pack_family {n p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {R : (Fin p → M) → M → M → Prop}
    (hR : PiDefinable n (fun w : Fin (p + 2) → M ↦
      R (fun i ↦ w i.castSucc.castSucc) (w (Fin.last p).castSucc) (w (Fin.last (p + 1))))) :
    PiDefinable n (fun w : Fin 3 → M ↦ R (packedParameters (w 0)) (w 1) (w 2)) := by
  let fs : Fin (p + 2) → (Fin 3 → M) → M :=
    Fin.snoc (Fin.snoc (fun i w ↦ packedParameters (w 0) i) (fun w ↦ w 1)) (fun w ↦ w 2)
  have hfs : ∀ i, Delta0Function (fs i) := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [fs, Fin.snoc_last] using
        (Delta0Function.var (2 : Fin 3) : Delta0Function (fun w : Fin 3 → M ↦ w 2))
    | cast i => cases i using Fin.lastCases with
      | last => simpa only [fs, Fin.snoc_castSucc, Fin.snoc_last] using
          (Delta0Function.var (1 : Fin 3) : Delta0Function (fun w : Fin 3 → M ↦ w 1))
      | cast i => simpa only [fs, Fin.snoc_castSucc] using
          (Delta0Function.packedParameter hI0 (Delta0Function.var (0 : Fin 3)) i)
  exact (hR.comp fs hfs).congr (fun w ↦ by
    dsimp only [fs]
    simp only [Fin.snoc_last, Fin.snoc_castSucc])

end Pigeonhole_Principle
