module

public import Pigeonhole_Principle.OracleCounterRoutineLoops
public import Pigeonhole_Principle.OracleCounterLongIteration

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

@[reducible] def repeatUntil (flag : Fin r) (B : Routine r) : Routine r where
  size := 1 + B.size
  program := Fin.addCases (fun _ : Fin 1 ↦ .dec flag 0 (whileMap B B.entry))
    (fun q ↦ (B.program q).mapControls (whileMap B))
  entry := whileMap B B.entry

theorem repeatUntil_header (flag : Fin r) (B : Routine r) :
    (repeatUntil flag B).program ⟨0, by change 0 < 1 + B.size; omega⟩ =
      .dec flag 0 (whileMap B B.entry) := rfl

theorem repeatUntil_fits (flag : Fin r) (B : Routine r) :
    Fits B.program (repeatUntil flag B).program (whileMap B) := by
  intro q
  exact ⟨Fin.natAdd 1 q, rfl, by simp [repeatUntil, Fin.addCases_right]⟩

theorem whileMap_ne_zero (B : Routine r) (q : Fin (B.size + 1)) : whileMap B q ≠ 0 := by
  cases q using Fin.cases with
  | zero => exact controlOne_ne_zero (by omega)
  | succ q =>
      change (Fin.natAdd 1 q).succ ≠ 0
      exact Fin.succ_ne_zero _

theorem repeatUntil_entry_ne_zero (flag : Fin r) (B : Routine r) :
    (repeatUntil flag B).entry ≠ 0 := whileMap_ne_zero B B.entry

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem repeatUntil_zero_step (flag : Fin r) (B : Routine r)
    (v : Fin r → M) (hv : v flag = 0) :
    Step Z (repeatUntil flag B).program ⟨1, v⟩ ⟨whileMap B B.entry, v⟩ := by
  classical
  change (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M) =
    next Z (repeatUntil flag B).program ⟨1, v⟩
  rw [while_one_eq B, next_succ, repeatUntil_header]
  simp [execute, hv]

theorem repeatUntil_nonzero_step (flag : Fin r) (B : Routine r)
    (v : Fin r → M) (hv : v flag ≠ 0) :
    Step Z (repeatUntil flag B).program ⟨1, v⟩
      ⟨0, Function.update v flag (subM (v flag) 1)⟩ := by
  classical
  change (⟨0, Function.update v flag (subM (v flag) 1)⟩ : Configuration r (1 + B.size) M) =
    next Z (repeatUntil flag B).program ⟨1, v⟩
  rw [while_one_eq B, next_succ, repeatUntil_header]
  simp [execute, hv]

theorem runs_repeatUntil_body (hI : ModelsOracleISigma 1 M Z) (flag : Fin r)
    {B : Routine r} {v w : Fin r → M} (hB : Runs Z B v w) :
    ActiveReaches Z (repeatUntil flag B).program ⟨whileMap B B.entry, v⟩ ⟨1, w⟩ :=
  hB.relocate hI (whileMap B) (repeatUntil_fits flag B)

theorem repeatUntil_reject_iteration (hI : ModelsOracleISigma 1 M Z) (flag : Fin r)
    {B : Routine r} {v w : Fin r → M} (hB : Runs Z B v w) (hw : w flag = 0) :
    ∃ t : M, Segment Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨whileMap B B.entry, w⟩ t ∧ 1 ≤ traceLength t := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨t, ht, _⟩ := runs_repeatUntil_body hI flag hB
  obtain ⟨u, hlen, hu⟩ := exists_segment_single_exact hI0 (repeatUntil_zero_step flag B w hw)
  obtain ⟨s, hslen, hs⟩ := ht.append hI0 hu
  exact ⟨s, hs, by rw [hslen, hlen]; exact le_add_self⟩

theorem repeatUntil_prefix (hI : ModelsOracleISigma 1 M Z) (flag : Fin r) (B : Routine r)
    {I : (Fin 2 → M) → Prop} (hId : OracleDelta0Definable Z I) (N : M) (v : Fin r → M)
    (hstart : I ![0, encode (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M)])
    (hshape : ∀ j ≤ N, ∀ b, I ![j, b] → ∃ w : Fin r → M,
      b = encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M))
    (hbody : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] →
      ∃ w' : Fin r → M, Runs Z B w w' ∧ w' flag = 0 ∧
        I ![j + 1, encode (⟨whileMap B B.entry, w'⟩ : Configuration r (1 + B.size) M)]) :
    ∃ w t, ActiveSegment Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨whileMap B B.entry, w⟩ t ∧ N ≤ traceLength t ∧
      I ![N, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨b, t, ht, hlong, hb⟩ := iterate_long_rawSegments hI hId
    (P := (repeatUntil flag B).program)
    (encode (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M)) N hstart (by
      intro j hj b hb
      obtain ⟨w, rfl⟩ := hshape j hj.le b hb
      obtain ⟨w', hrun, hflag, hw'⟩ := hbody j hj w hb
      obtain ⟨u, hu, hlong⟩ := repeatUntil_reject_iteration hI flag hrun hflag
      exact ⟨encode (⟨whileMap B B.entry, w'⟩ : Configuration r (1 + B.size) M),
        u, hu, hlong, hw'⟩)
  obtain ⟨w, rfl⟩ := hshape N le_rfl b hb
  have hseg : Segment Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨whileMap B B.entry, w⟩ t := ht
  have hactive : ActiveSegment Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨whileMap B B.entry, w⟩ t :=
    ⟨ht, fun j hj ↦ hseg.active_of_final_nonzero hI0 (whileMap_ne_zero B B.entry) j hj.le⟩
  exact ⟨w, t, hactive, hlong, hb⟩

theorem runs_repeatUntil_of_first_success (hI : ModelsOracleISigma 1 M Z)
    (flag : Fin r) (B : Routine r) {I : (Fin 2 → M) → Prop}
    (hId : OracleDelta0Definable Z I) (N : M) (v : Fin r → M)
    (hstart : I ![0, encode (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M)])
    (hshape : ∀ j ≤ N, ∀ b, I ![j, b] → ∃ w : Fin r → M,
      b = encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M))
    (hreject : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] →
      ∃ w' : Fin r → M, Runs Z B w w' ∧ w' flag = 0 ∧
        I ![j + 1, encode (⟨whileMap B B.entry, w'⟩ : Configuration r (1 + B.size) M)])
    {Q : (Fin r → M) → Prop}
    (haccept : ∀ w : Fin r → M,
      I ![N, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] →
      ∃ w' : Fin r → M, Runs Z B w w' ∧ w' flag ≠ 0 ∧
        Q (Function.update w' flag (subM (w' flag) 1))) :
    ∃ w, Runs Z (repeatUntil flag B) v w ∧ Q w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨w, t, ht, _, hw⟩ := repeatUntil_prefix hI flag B hId N v hstart hshape hreject
  obtain ⟨w', hrun, hflag, hQ⟩ := haccept w hw
  have hfirst : ActiveReaches Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨whileMap B B.entry, w⟩ := ⟨t, ht⟩
  have hsecond := runs_repeatUntil_body hI flag hrun
  have hthird := ActiveReaches.single (Z := Z) hI0
    (controlOne_ne_zero (n := 1 + B.size) (by omega))
    (repeatUntil_nonzero_step (Z := Z) flag B w' hflag)
  exact ⟨_, (hfirst.trans hI0 hsecond).trans hI0 hthird, hQ⟩

theorem not_reaches_repeatUntil_of_rejects (hI : ModelsOracleISigma 1 M Z)
    (flag : Fin r) (B : Routine r) {I : (Fin 2 → M) → Prop}
    (hId : OracleDelta0Definable Z I) (v : Fin r → M)
    (hstart : I ![0, encode (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M)])
    (hshape : ∀ j b, I ![j, b] → ∃ w : Fin r → M,
      b = encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M))
    (hreject : ∀ j, ∀ w : Fin r → M,
      I ![j, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] →
      ∃ w' : Fin r → M, Runs Z B w w' ∧ w' flag = 0 ∧
        I ![j + 1, encode (⟨whileMap B B.entry, w'⟩ : Configuration r (1 + B.size) M)])
    (w : Fin r → M) :
    ¬ Reaches Z (repeatUntil flag B).program ⟨whileMap B B.entry, v⟩ ⟨0, w⟩ := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  rintro ⟨t, ht⟩
  obtain ⟨w', t', ht', hlong, _⟩ := repeatUntil_prefix hI flag B hId (traceLength t + 1) v
    hstart (fun j _ b hb ↦ hshape j b hb) (fun j _ w hw ↦ hreject j w hw)
  have hshort := ht'.length_le_of_halted hI0 ht rfl
  exact (not_le_of_gt (ExpArith.lt_add_one (traceLength t))) (hlong.trans hshort)

end Pigeonhole_Principle.OracleCounter.Routine
