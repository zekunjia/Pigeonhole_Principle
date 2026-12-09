module

public import Pigeonhole_Principle.ThinningProductFamilies
public import Pigeonhole_Principle.PackedRowTransfer

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*}

section Order

variable [LinearOrder M]

def FourIn.values {S : Set M} (P : FourIn S) : Fin 4 → M :=
  ![P.first, P.middle₁, P.middle₂, P.last]

theorem FourIn.values_strictMono {S : Set M} (P : FourIn S) : StrictMono P.values := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j
  · exact P.first_lt
  · exact P.middle_lt
  · exact P.last_lt

def FourIn.pairs {S : Set M} (P : FourIn S) : Fin 6 → Pair M :=
  ![⟨P.first, P.middle₁, P.first_lt⟩,
    ⟨P.first, P.middle₂, P.first_lt.trans P.middle_lt⟩,
    ⟨P.first, P.last, P.first_lt.trans (P.middle_lt.trans P.last_lt)⟩,
    ⟨P.middle₁, P.middle₂, P.middle_lt⟩,
    ⟨P.middle₁, P.last, P.middle_lt.trans P.last_lt⟩,
    ⟨P.middle₂, P.last, P.last_lt⟩]

theorem FourIn.pairs_mem {S : Set M} (P : FourIn S) (j : Fin 6) :
    (P.pairs j).In P.support := by
  fin_cases j <;> simp [pairs, Pair.In, support]

theorem FourIn.pairs_cover {S : Set M} (P : FourIn S) (p : Pair M) (hp : p.In P.support) :
    ∃ j : Fin 6, P.pairs j = p := by
  have hm (x : M) (hx : x ∈ P.support) : ∃ i : Fin 4, P.values i = x := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨i, hi⟩ := hm p.left hp.1
  obtain ⟨j, hj⟩ := hm p.right hp.2
  have hij : i < j := P.values_strictMono.lt_iff_lt.mp (by rw [hi, hj]; exact p.increasing)
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ⟨0, Pair.ext hi hj⟩
  · exact ⟨1, Pair.ext hi hj⟩
  · exact ⟨2, Pair.ext hi hj⟩
  · exact ⟨3, Pair.ext hi hj⟩
  · exact ⟨4, Pair.ext hi hj⟩
  · exact ⟨5, Pair.ext hi hj⟩

end Order

section Arithmetic

open ExpArith

variable [ExpArith M]

theorem FourIn.exists_pair_code (hI0 : ModelsISigma 0 M ∅) {B W : M}
    (P : FourIn (maskSet B W)) :
    ∃ e < exp2 (pairIndexBound B * 6), ∀ j : Fin 6,
      seqAt (pairIndexBound B) e (j.val : M) = mPair (P.pairs j).left (P.pairs j).right := by
  let v : Fin 6 → M := fun j ↦ mPair (P.pairs j).left (P.pairs j).right
  have hb (j : Fin 6) : v j < exp2 (pairIndexBound B) := by
    have hs := P.pairs_mem j
    exact (mPair_lt_pairIndexBound hI0 (P.support_subset hs.1).1.le
      (P.support_subset hs.2).1.le).trans (lt_exp2 _)
  exact ⟨tupleCode (pairIndexBound B) v,
    by simpa only [Nat.cast_ofNat] using tupleCode_lt hI0 (pairIndexBound B) v hb,
    seqAt_tupleCode hI0 (pairIndexBound B) v hb⟩

end Arithmetic

end Pigeonhole_Principle.Thinning
