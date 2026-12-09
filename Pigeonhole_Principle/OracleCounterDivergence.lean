module

public import Pigeonhole_Principle.OracleCounterAssembler
public import Pigeonhole_Principle.OracleCounterDeterminism

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {M : Type*} [ExpArith M] {r : ℕ} {Z : Set M}

def ActivePrefixes (Z : Set M) (R : Routine r) (v : Fin r → M) : Prop :=
  ∀ N : M, ∃ c : Configuration r R.size M, ∃ t : M,
    ActiveSegment Z R.program ⟨R.entry, v⟩ c t ∧ N ≤ traceLength t

theorem ActivePrefixes.not_halts (hI0 : ModelsISigma 0 M ∅)
    {R : Routine r} {v : Fin r → M} (h : ActivePrefixes Z R v) (w : Fin r → M) :
    ¬ Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩ := by
  rintro ⟨t, ht⟩
  obtain ⟨c, u, hu, hlong⟩ := h (traceLength t + 1)
  have hshort := hu.length_le_of_halted hI0 ht rfl
  exact (not_le_of_gt (ExpArith.lt_add_one (traceLength t))) (hlong.trans hshort)

theorem ActivePrefixes.seq_left (hI : ModelsOracleISigma 1 M Z)
    {A : Routine r} (B : Routine r) {v : Fin r → M} (h : ActivePrefixes Z A v) :
    ActivePrefixes Z (A.seq B) v := by
  intro N
  obtain ⟨c, t, ht, hlong⟩ := h N
  obtain ⟨u, hlen, hu⟩ := ht.relocate hI (leftMap A B) (seq_fits_left A B)
  exact ⟨c.relocate (leftMap A B), u, hu, hlong.trans_eq hlen.symm⟩

theorem ActivePrefixes.seq_right (hI : ModelsOracleISigma 1 M Z)
    {A B : Routine r} {v w : Fin r → M} (hA : Runs Z A v w)
    (hB : ActivePrefixes Z B w) : ActivePrefixes Z (A.seq B) v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨t, ht⟩ := hA
  obtain ⟨u, _, hu⟩ := ht.relocate hI (leftMap A B) (seq_fits_left A B)
  intro N
  obtain ⟨c, t', ht', hlong⟩ := hB N
  obtain ⟨u', hlen', hu'⟩ := ht'.relocate hI (rightMap A.size B.size) (seq_fits_right A B)
  obtain ⟨s, hslen, hs⟩ := hu.append hI0 hu'
  refine ⟨c.relocate (rightMap A.size B.size), s, hs, ?_⟩
  rw [hslen]
  exact (hlong.trans_eq hlen'.symm).trans le_add_self

end Pigeonhole_Principle.OracleCounter.Routine
