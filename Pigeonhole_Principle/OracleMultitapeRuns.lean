module

public import Pigeonhole_Principle.OracleMultitapeRoutineCompiler
public import Pigeonhole_Principle.OracleTuringTraces

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

variable {M : Type*} [ExpArith M] {r : ℕ}

noncomputable def machineTable (r : ℕ) (e : M) : CodedProgram (r + 1) M :=
  CodedProgram.decode (mUnpair2 e)

noncomputable def inputRegisters (r : ℕ) (x : M) : Fin (r + 1) → M :=
  Fin.cons x (fun _ ↦ 0)

noncomputable def initial (r : ℕ) (e x : M) : Configuration M (r + 1) M :=
  ⟨mUnpair1 e, registerTapes (inputRegisters r x)⟩

noncomputable def traceWidth (t : M) : M := OracleTuring.traceWidth t
noncomputable def traceLength (t : M) : M := OracleTuring.traceLength t
noncomputable def traceData (t : M) : M := OracleTuring.traceData t
noncomputable def atTime (t j : M) : M := OracleTuring.atTime t j

noncomputable def finalConfiguration (r : ℕ) (t : M) : Configuration M (r + 1) M :=
  decode (atTime t (traceLength t))

def Run (r : ℕ) (Z : Set M) (e x t : M) : Prop :=
  traceData t < exp2 (traceWidth t * (traceLength t + 1)) ∧ atTime t 0 = encode (initial r e x) ∧
    ∀ j < traceLength t, EncodedStep Z (machineTable r e) (atTime t j) (atTime t (j + 1))

def Halted (r : ℕ) (e a : M) : Prop :=
  (machineTable r e).lookup (decode (r := r + 1) a).state
    (fun i ↦ ((decode (r := r + 1) a).tapes i).readSymbol) = .halt

def Halts (r : ℕ) (Z : Set M) (e x y t : M) : Prop :=
  Run r Z e x t ∧ Halted r e (atTime t (traceLength t)) ∧
    (finalConfiguration r t).tapes 0 = unary y

def Computes (r : ℕ) (Z : Set M) (e x y : M) : Prop := ∃ t : M, Halts r Z e x y t

def Total (r : ℕ) (Z : Set M) (e : M) : Prop := ∀ x : M, ∃ y : M, Computes r Z e x y

theorem EncodedStep.deterministic {Z : Set M} {P : CodedProgram r M} {a b c : M}
    (h : EncodedStep Z P a b) (h' : EncodedStep Z P a c) : b = c := h.2.symm.trans h'.2

theorem EncodedStep.target_canonical (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {P : CodedProgram r M} {a b : M} (h : EncodedStep Z P a b) :
    encode (decode (r := r) b) = b := by
  rw [← h.2, decode_encode hI0]

theorem Run.path {Z : Set M} {e x t : M} (h : Run r Z e x t) :
    CodedOraclePath.IsPath (EncodedStep Z (machineTable r e))
      (traceWidth t) (traceData t) (traceLength t) (encode (initial r e x))
      (atTime t (traceLength t)) :=
  ⟨h.1, h.2.1, rfl, h.2.2⟩

theorem Run.canonical_at (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x t : M}
    (h : Run r Z e x t) (j : M) (hj : j ≤ traceLength t) :
    encode (decode (r := r + 1) (atTime t j)) = atTime t j := by
  by_cases hz : j = 0
  · rw [hz, h.2.1, decode_encode hI0]
  · have hp : 0 < j := lt_of_le_of_ne zero_le (Ne.symm hz)
    have h1 : (1 : M) ≤ j := by simpa only [zero_add] using add_one_le_iff.mpr hp
    have he : subM j 1 + 1 = j := subM_add_cancel h1
    have hlt : subM j 1 < traceLength t := (he ▸ ExpArith.lt_add_one (subM j 1)).trans_le hj
    have hs := (h.2.2 (subM j 1) hlt).target_canonical hI0
    simpa only [he] using hs

theorem Halts.self_step (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y t : M}
    (h : Halts r Z e x y t) :
    EncodedStep Z (machineTable r e) (atTime t (traceLength t)) (atTime t (traceLength t)) := by
  have hc := h.1.canonical_at hI0 (traceLength t) le_rfl
  refine ⟨hc, ?_⟩
  rw [next, h.2.1, execute_halt]
  exact hc

theorem Halts.output_eq (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y y' t t' : M}
    (h : Halts r Z e x y t) (h' : Halts r Z e x y' t') : y = y' := by
  have he := h.1.path.endpoints_eq hI0 (fun _ _ _ a b ↦ a.deterministic b) h'.1.path
    (h.self_step hI0) (h'.self_step hI0)
  have ht : (finalConfiguration r t).tapes 0 = (finalConfiguration r t').tapes 0 :=
    congrArg (fun a ↦ (decode (r := r + 1) a).tapes 0) he
  have hu : unary y = unary y' := h.2.2.symm.trans (ht.trans h'.2.2)
  exact marked_injective (congrArg Tape.left hu)

theorem Computes.deterministic (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y y' : M}
    (h : Computes r Z e x y) (h' : Computes r Z e x y') : y = y' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  exact ht.output_eq hI0 ht'

theorem computes_of_path (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y K C N a : M}
    (h : CodedOraclePath.IsPath (EncodedStep Z (machineTable r e)) K C N
      (encode (initial r e x)) a)
    (hhalt : Halted r e a) (hout : (decode (r := r + 1) a).tapes 0 = unary y) :
    Computes r Z e x y := by
  let t := mPair K (mPair N C)
  have hw : traceWidth t = K := by simp [t, traceWidth, OracleTuring.traceWidth, mUnpair1_mPair hI0]
  have hn : traceLength t = N := by
    simp [t, traceLength, OracleTuring.traceLength, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  have hd : traceData t = C := by
    simp [t, traceData, OracleTuring.traceData, mUnpair2_mPair hI0]
  have hat (j : M) : atTime t j = seqAt K C j := by
    change seqAt (traceWidth t) (traceData t) j = _
    rw [hw, hd]
  refine ⟨t, ?_, ?_, ?_⟩
  · exact ⟨by simpa only [hw, hn, hd] using h.1,
      (hat 0).trans h.2.1, fun j hj ↦ by
        rw [hat, hat]
        exact h.2.2.2 j (by simpa only [hn] using hj)⟩
  · simpa only [hn, hat, h.2.2.1] using hhalt
  · simpa only [finalConfiguration, hn, hat, h.2.2.1] using hout

end Pigeonhole_Principle.OracleMultitape
