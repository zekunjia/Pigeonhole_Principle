module

public import Pigeonhole_Principle.OracleProgramRules
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

theorem recordProgram_definable (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin r → M) → M} (hF : Delta0Function F) :
    Delta0Function (fun v ↦ recordProgram (F v)) := .unpairLeft hI0 hF

theorem recordInput_definable (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin r → M) → M} (hF : Delta0Function F) :
    Delta0Function (fun v ↦ recordInput (F v)) := .unpairLeft hI0 (.unpairRight hI0 hF)

theorem recordOutput_definable (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin r → M) → M} (hF : Delta0Function F) :
    Delta0Function (fun v ↦ recordOutput (F v)) := .unpairRight hI0 (.unpairRight hI0 hF)

theorem value_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 5 → M ↦ Value (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hb : Delta0Definable (fun v : Fin 6 → M ↦ bitM (v 1) (v 5) = 1) :=
    (Delta0Function.bit hI0 (.var 1) (.var 5)).eq (.const 1)
  have hp := (recordProgram_definable hI0 (Delta0Function.var (5 : Fin 6))).eq (.var 2)
  have hx := (recordInput_definable hI0 (Delta0Function.var (5 : Fin 6))).eq (.var 3)
  have hy := (recordOutput_definable hI0 (Delta0Function.var (5 : Fin 6))).eq (.var 4)
  exact (hb.and (hp.and (hx.and hy))).bounded_ex (.var 0)

theorem IsTrace.deterministic (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {B T C U p x y z : M}
    (hT : IsTrace Z B T) (hU : IsTrace Z C U)
    (hy : Value B T p x y) (hz : Value C U p x z) : y = z := by
  have hb1 : Delta0Definable (fun v : Fin 3 → M ↦ bitM T (v 1) = 1) :=
    (Delta0Function.bit hI0 (.const T) (.var 1)).eq (.const 1)
  have hb2 : Delta0Definable (fun v : Fin 3 → M ↦ bitM U (v 2) = 1) :=
    (Delta0Function.bit hI0 (.const U) (.var 2)).eq (.const 1)
  have hp1 := (recordProgram_definable hI0 (Delta0Function.var (1 : Fin 3))).eq (.var 0)
  have hp2 := (recordProgram_definable hI0 (Delta0Function.var (2 : Fin 3))).eq (.var 0)
  have hxin := (recordInput_definable hI0 (Delta0Function.var (1 : Fin 3))).eq
    (recordInput_definable hI0 (.var 2))
  have hout := ((recordOutput_definable hI0 (Delta0Function.var (1 : Fin 3))).eq
    (recordOutput_definable hI0 (.var 2))).not
  have hbad : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ r < B, ∃ s < C, bitM T r = 1 ∧ bitM U s = 1 ∧
        recordProgram r = v 0 ∧ recordProgram s = v 0 ∧
        recordInput r = recordInput s ∧ recordOutput r ≠ recordOutput s) :=
    ((hb1.and (hb2.and (hp1.and (hp2.and (hxin.and hout))))).bounded_ex (.const C)).bounded_ex (.const B)
  by_contra hne
  have hex : ∃ q : M, ∃ r < B, ∃ s < C, bitM T r = 1 ∧ bitM U s = 1 ∧
      recordProgram r = q ∧ recordProgram s = q ∧
      recordInput r = recordInput s ∧ recordOutput r ≠ recordOutput s := by
    obtain ⟨r, hr, hTr, hp, hx, hy⟩ := hy
    obtain ⟨s, hs, hUs, hp', hx', hz⟩ := hz
    refine ⟨p, r, hr, s, hs, hTr, hUs, hp, hp', hx.trans hx'.symm, ?_⟩
    exact fun heq ↦ hne (hy.symm.trans (heq.trans hz))
  obtain ⟨q, ⟨r, hr, s, hs, hTr, hUs, hpr, hps, hxs, houts⟩, hmin⟩ :=
    hbad.exists_least hI0 hex
  change recordProgram r = q at hpr
  change recordProgram s = q at hps
  have huniq : ∀ q' < q, ∀ u a b : M, Value B T q' u a → Value C U q' u b → a = b := by
    intro q' hqq u a b ha hb
    by_contra hab
    obtain ⟨r', hr', hTr', hpr', hxr', har⟩ := ha
    obtain ⟨s', hs', hUs', hps', hxs', hbs⟩ := hb
    apply hmin q' hqq
    exact ⟨r', hr', s', hs', hTr', hUs', hpr', hps', hxr'.trans hxs'.symm,
      fun heq ↦ hab (har.symm.trans (heq.trans hbs))⟩
  have hstep1 : Step Z B (Value B T) q (recordInput r) (recordOutput r) := by
    simpa only [hpr] using hT.2 r hr hTr
  have hstep2 : Step Z C (Value C U) q (recordInput r) (recordOutput s) := by
    simpa only [hps, ← hxs] using hU.2 s hs hUs
  exact houts (hstep1.deterministic hI0 huniq hstep2)

theorem Computes.deterministic (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {p x y z : M} (hy : Computes Z p x y) (hz : Computes Z p x z) : y = z := by
  obtain ⟨B, T, hT, hy⟩ := hy
  obtain ⟨C, U, hU, hz⟩ := hz
  exact hT.deterministic hI0 hU hy hz

end Pigeonhole_Principle.OracleProgram
