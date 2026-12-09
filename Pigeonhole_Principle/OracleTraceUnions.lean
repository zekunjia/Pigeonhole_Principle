module

public import Pigeonhole_Principle.OracleTraceDeterminism

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

theorem Value.mono {B T C U p x y : M} (hBC : B ≤ C)
    (hbits : ∀ r < B, bitM T r = 1 → bitM U r = 1) (h : Value B T p x y) :
    Value C U p x y := by
  obtain ⟨r, hr, hTr, hp, hx, hy⟩ := h
  exact ⟨r, lt_of_lt_of_le hr hBC, hbits r hr hTr, hp, hx, hy⟩

theorem isTrace_empty (Z : Set M) : IsTrace Z 0 0 := by
  refine ⟨exp2_pos 0, ?_⟩
  intro r hr
  exact (not_lt_of_ge zero_le hr).elim

theorem IsTrace.union (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {B T C U : M}
    (hT : IsTrace Z B T) (hU : IsTrace Z C U) :
    ∃ D W : M, IsTrace Z D W ∧
      (∀ p x y : M, Value B T p x y → Value D W p x y) ∧
      (∀ p x y : M, Value C U p x y → Value D W p x y) := by
  let D := B + C
  have hP : Delta0Definable (fun v : Fin 1 → M ↦
      (v 0 < B ∧ bitM T (v 0) = 1) ∨ (v 0 < C ∧ bitM U (v 0) = 1)) :=
    (((Delta0Function.var 0).lt (.const B)).and
      ((Delta0Function.bit hI0 (.const T) (.var 0)).eq (.const 1))).or
      (((Delta0Function.var 0).lt (.const C)).and
        ((Delta0Function.bit hI0 (.const U) (.var 0)).eq (.const 1)))
  obtain ⟨W, hW, hWs⟩ := hP.exists_bitmask hI0 D
  have hBD : B ≤ D := le_self_add
  have hCD : C ≤ D := le_add_self
  have hTV (p x y : M) (h : Value B T p x y) : Value D W p x y :=
    h.mono hBD (fun r hr hTr ↦ (hWs r (lt_of_lt_of_le hr hBD)).mpr (Or.inl ⟨hr, hTr⟩))
  have hUV (p x y : M) (h : Value C U p x y) : Value D W p x y :=
    h.mono hCD (fun r hr hUr ↦ (hWs r (lt_of_lt_of_le hr hCD)).mpr (Or.inr ⟨hr, hUr⟩))
  refine ⟨D, W, ⟨hW, ?_⟩, hTV, hUV⟩
  intro r hr hWr
  rcases (hWs r hr).mp hWr with ⟨hrB, hTr⟩ | ⟨hrC, hUr⟩
  · exact (hT.2 r hrB hTr).mono hBD hTV
  · exact (hU.2 r hrC hUr).mono hCD hUV

theorem IsTrace.adjoin (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {B T p x y : M}
    (hT : IsTrace Z B T) (hstep : Step Z B (Value B T) p x y) : Computes Z p x y := by
  let r₀ := record p x y
  let D := B + r₀ + 1
  have hBD : B ≤ D := le_trans le_self_add le_self_add
  have hrD : r₀ < D := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
  have hP : Delta0Definable (fun v : Fin 1 → M ↦
      (v 0 < B ∧ bitM T (v 0) = 1) ∨ v 0 = r₀) :=
    (((Delta0Function.var 0).lt (.const B)).and
      ((Delta0Function.bit hI0 (.const T) (.var 0)).eq (.const 1))).or
      ((Delta0Function.var 0).eq (.const r₀))
  obtain ⟨W, hW, hWs⟩ := hP.exists_bitmask hI0 D
  have hTV (q u v : M) (h : Value B T q u v) : Value D W q u v :=
    h.mono hBD (fun r hr hTr ↦ (hWs r (lt_of_lt_of_le hr hBD)).mpr (Or.inl ⟨hr, hTr⟩))
  refine ⟨D, W, ⟨hW, ?_⟩, ?_⟩
  · intro r hr hWr
    rcases (hWs r hr).mp hWr with ⟨hrB, hTr⟩ | heq
    · exact (hT.2 r hrB hTr).mono hBD hTV
    · change r = r₀ at heq
      subst r
      simpa only [r₀, record_program hI0, record_input hI0, record_output hI0] using
        hstep.mono hBD hTV
  · exact ⟨r₀, hrD, (hWs r₀ hrD).mpr (Or.inr rfl),
      record_program hI0 _ _ _, record_input hI0 _ _ _, record_output hI0 _ _ _⟩

theorem coded_trace_union (hI0 : ModelsISigma 0 M ∅) {Z : Set M} (K c k : M)
    (htraces : ∀ j < k, IsTrace Z (mUnpair1 (seqAt K c j)) (mUnpair2 (seqAt K c j))) :
    ∃ D W : M, IsTrace Z D W ∧ ∀ j < k, ∀ p x y : M,
      Value (mUnpair1 (seqAt K c j)) (mUnpair2 (seqAt K c j)) p x y → Value D W p x y := by
  let D := exp2 K
  have hB (j : M) : mUnpair1 (seqAt K c j) ≤ D :=
    le_trans (mUnpair1_le hI0 _) (seqAt_lt hI0 K c j).le
  have hP : Delta0Definable (fun v : Fin 1 → M ↦ ∃ j < k,
      v 0 < mUnpair1 (seqAt K c j) ∧ bitM (mUnpair2 (seqAt K c j)) (v 0) = 1) :=
    (((Delta0Function.var 0).lt (.unpairLeft hI0 (.seq hI0 (.const K) (.const c) (.var 1)))).and
      ((Delta0Function.bit hI0 (.unpairRight hI0 (.seq hI0 (.const K) (.const c) (.var 1)))
        (.var 0)).eq (.const 1))).bounded_ex (.const k)
  obtain ⟨W, hW, hWs⟩ := hP.exists_bitmask hI0 D
  have hV (j : M) (hj : j < k) (p x y : M)
      (h : Value (mUnpair1 (seqAt K c j)) (mUnpair2 (seqAt K c j)) p x y) : Value D W p x y :=
    h.mono (hB j) (fun r hr hTr ↦ (hWs r (lt_of_lt_of_le hr (hB j))).mpr ⟨j, hj, hr, hTr⟩)
  refine ⟨D, W, ⟨hW, ?_⟩, hV⟩
  intro r hr hWr
  obtain ⟨j, hj, hrB, hTr⟩ := (hWs r hr).mp hWr
  exact ((htraces j hj).2 r hrB hTr).mono (hB j) (hV j hj)

end Pigeonhole_Principle.OracleProgram
