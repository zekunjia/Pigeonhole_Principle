module

public import Pigeonhole_Principle.OracleCounterTraces
public import Pigeonhole_Principle.OracleHierarchy

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ} {Z : Set M} {P : Program r n}

theorem iterate_rawSegments (hI : ModelsOracleISigma 1 M Z)
    {I : (Fin 2 → M) → Prop} (hIdef : OracleDelta0Definable Z I) (a N : M)
    (hzero : I ![0, a])
    (hstep : ∀ j < N, ∀ b, I ![j, b] →
      ∃ c t, RawSegment Z P b c t ∧ I ![j + 1, c]) :
    ∃ b t, RawSegment Z P a b t ∧ I ![N, b] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hseg : OracleDelta0Definable Z
      (fun v : Fin 3 → M ↦ RawSegment Z P a (v 1) (v 2)) :=
    (rawSegment_definable hI0 Z P).comp
      ![fun _ : Fin 3 → M ↦ a, fun v ↦ v 1, fun v ↦ v 2]
      (by intro i; fin_cases i
          · exact .const a
          · exact .var 1
          · exact .var 2)
  have hinv : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ I ![v 0, v 1]) :=
    (hIdef.reindex ![0, 1]).congr (fun v ↦ by
      have hv : v ∘ ![0, 1] = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hv])
  have hguard : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 0 ≤ N) :=
    .of_delta0 ((Delta0Function.var 0).le (.const N))
  have hmatrix := hguard.imp (hseg.and hinv)
  have hdef : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦
      v 0 ≤ N → ∃ b t, RawSegment Z P a b t ∧ I ![v 0, b]) := by
    have hex := OracleSigmaDefinable.ex (OracleSigmaDefinable.ex
      (OracleArithDefinable.of_delta0 (n := 1) hmatrix))
    refine hex.congr fun v ↦ ?_
    change (∃ b t, v 0 ≤ N → RawSegment Z P a b t ∧ I ![v 0, b]) ↔ _
    constructor
    · rintro ⟨b, t, h⟩ hv
      exact ⟨b, t, h hv⟩
    · intro h
      by_cases hv : v 0 ≤ N
      · obtain ⟨b, t, ht⟩ := h hv
        exact ⟨b, t, fun _ ↦ ht⟩
      · exact ⟨0, 0, fun hh ↦ (hv hh).elim⟩
  have hzero' : (fun v : Fin 1 → M ↦
      v 0 ≤ N → ∃ b t, RawSegment Z P a b t ∧ I ![v 0, b]) ![0] := by
    intro _
    obtain ⟨t, _, ht⟩ := exists_rawSegment_of_path (P := P) (Z := Z) hI0
      (Delta0Function.const a) a 0 (fun _ _ ↦ lt_exp2 _) rfl rfl
      (fun j hj ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ j) hj).elim)
    exact ⟨a, t, ht, hzero⟩
  have hsucc : ∀ j, (j ≤ N → ∃ b t, RawSegment Z P a b t ∧ I ![j, b]) →
      j + 1 ≤ N → ∃ b t, RawSegment Z P a b t ∧ I ![j + 1, b] := by
    intro j hj hjN
    have hjlt : j < N := add_one_le_iff.mp hjN
    obtain ⟨b, t, ht, hb⟩ := hj hjlt.le
    obtain ⟨c, u, hu, hc⟩ := hstep j hjlt b hb
    obtain ⟨w, _, hw⟩ := ht.append hI0 hu
    exact ⟨c, w, hw, hc⟩
  exact hdef.induction hI hzero' hsucc N le_rfl

theorem iterate_segments (hI : ModelsOracleISigma 1 M Z)
    {F : M → Configuration r n M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ encode (F (v 0)))) (N : M)
    (hstep : ∀ j < N, Reaches Z P (F j) (F (j + 1))) :
    Reaches Z P (F 0) (F N) := by
  let I : (Fin 2 → M) → Prop := fun v ↦ encode (F (v 0)) = v 1
  have hId : OracleDelta0Definable Z I :=
    .of_delta0 (hF.1.congr (fun _ ↦ Iff.rfl))
  obtain ⟨b, t, ht, hb⟩ := iterate_rawSegments hI hId (encode (F 0)) N rfl (by
    intro j hj b hb
    change encode (F j) = b at hb
    obtain ⟨t, ht⟩ := hstep j hj
    exact ⟨encode (F (j + 1)), t, by simpa only [Segment, ← hb] using ht, rfl⟩)
  change encode (F N) = b at hb
  refine ⟨t, ?_⟩
  change RawSegment Z P (encode (F 0)) (encode (F N)) t
  rwa [← hb] at ht

theorem encodeRegisters_delta0 (hI0 : ModelsISigma 0 M ∅) {p : ℕ}
    (V : Fin r → (Fin p → M) → M) (hV : ∀ i, Delta0Function (V i)) :
    Delta0Function (fun v ↦ encodeRegisters (fun i ↦ V i v)) := by
  induction r with
  | zero => exact .const 0
  | succ r ih =>
    exact Delta0Function.pair hI0 (hV 0) (ih (fun i ↦ V i.succ) (fun i ↦ hV i.succ))

theorem encode_configuration_delta0 (hI0 : ModelsISigma 0 M ∅) {p : ℕ}
    (q : Fin (n + 1)) (V : Fin r → (Fin p → M) → M)
    (hV : ∀ i, Delta0Function (V i)) :
    Delta0Function (fun v ↦ encode (⟨q, fun i ↦ V i v⟩ : Configuration r n M)) :=
  Delta0Function.pair hI0 (.const (q.val : M)) (encodeRegisters_delta0 hI0 V hV)

end Pigeonhole_Principle.OracleCounter
