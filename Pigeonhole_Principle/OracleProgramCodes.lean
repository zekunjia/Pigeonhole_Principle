module

public import Pigeonhole_Principle.UniformBoundedChoice
public import Pigeonhole_Principle.RankSupport

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

abbrev Kind := Fin 16

noncomputable def node (kind : Kind) (a : M) : M := mPair (kind.val : M) a + 1
noncomputable def tag (p : M) : M := mUnpair1 (subM p 1)
noncomputable def data (p : M) : M := mUnpair2 (subM p 1)
noncomputable def left (p : M) : M := mUnpair1 (data p)
noncomputable def right (p : M) : M := mUnpair2 (data p)
noncomputable def literal (a : M) : M := node 0 a
noncomputable def inputCode : M := node 1 0
noncomputable def binary (kind : Kind) (a b : M) : M := node kind (mPair a b)

theorem subM_add_one_eq (a : M) : subM (a + 1) 1 = a :=
  (subM_eq_iff le_add_self).mpr (add_comm 1 a)

theorem node_pos (kind : Kind) (a : M) : 0 < node kind a :=
  lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)

theorem tag_node (hI0 : ModelsISigma 0 M ∅) (kind : Kind) (a : M) :
    tag (node kind a) = (kind.val : M) := by
  rw [tag, node, subM_add_one_eq, mUnpair1_mPair hI0]

theorem data_node (hI0 : ModelsISigma 0 M ∅) (kind : Kind) (a : M) :
    data (node kind a) = a := by
  rw [data, node, subM_add_one_eq, mUnpair2_mPair hI0]

theorem left_binary (hI0 : ModelsISigma 0 M ∅) (kind : Kind) (a b : M) :
    left (binary kind a b) = a := by
  rw [left, binary, data_node hI0, mUnpair1_mPair hI0]

theorem right_binary (hI0 : ModelsISigma 0 M ∅) (kind : Kind) (a b : M) :
    right (binary kind a b) = b := by
  rw [right, binary, data_node hI0, mUnpair2_mPair hI0]

theorem data_lt (hI0 : ModelsISigma 0 M ∅) {p : M} (hp : 0 < p) : data p < p := by
  have h1 : 1 ≤ p := by simpa only [zero_add] using add_one_le_iff.mpr hp
  calc data p ≤ subM p 1 := mUnpair2_le hI0 _
    _ < subM p 1 + 1 := ExpArith.lt_add_one _
    _ = p := subM_add_cancel h1

theorem left_lt (hI0 : ModelsISigma 0 M ∅) {p : M} (hp : 0 < p) : left p < p :=
  lt_of_le_of_lt (mUnpair1_le hI0 _) (data_lt hI0 hp)

theorem right_lt (hI0 : ModelsISigma 0 M ∅) {p : M} (hp : 0 < p) : right p < p :=
  lt_of_le_of_lt (mUnpair2_le hI0 _) (data_lt hI0 hp)

noncomputable def record (p x y : M) : M := mPair p (mPair x y)
noncomputable def recordProgram (r : M) : M := mUnpair1 r
noncomputable def recordInput (r : M) : M := mUnpair1 (mUnpair2 r)
noncomputable def recordOutput (r : M) : M := mUnpair2 (mUnpair2 r)

theorem record_program (hI0 : ModelsISigma 0 M ∅) (p x y : M) : recordProgram (record p x y) = p := by
  simp only [recordProgram, record, mUnpair1_mPair hI0]
theorem record_input (hI0 : ModelsISigma 0 M ∅) (p x y : M) : recordInput (record p x y) = x := by
  simp only [recordInput, record, mUnpair2_mPair hI0, mUnpair1_mPair hI0]
theorem record_output (hI0 : ModelsISigma 0 M ∅) (p x y : M) : recordOutput (record p x y) = y := by
  simp only [recordOutput, record, mUnpair2_mPair hI0]

theorem recordProgram_le (hI0 : ModelsISigma 0 M ∅) (r : M) : recordProgram r ≤ r :=
  mUnpair1_le hI0 r
theorem recordInput_le (hI0 : ModelsISigma 0 M ∅) (r : M) : recordInput r ≤ r :=
  le_trans (mUnpair1_le hI0 _) (mUnpair2_le hI0 r)
theorem recordOutput_le (hI0 : ModelsISigma 0 M ∅) (r : M) : recordOutput r ≤ r :=
  le_trans (mUnpair2_le hI0 _) (mUnpair2_le hI0 r)

def Rule (kind : Kind) (Z : Set M) (B : M) (V : M → M → M → Prop) (p x y : M) : Prop :=
  match kind.val with
  | 0 => y = data p
  | 1 => y = x
  | 2 => ∃ a < B, ∃ b < B, V (left p) x a ∧ V (right p) x b ∧ y = a + b
  | 3 => ∃ a < B, ∃ b < B, V (left p) x a ∧ V (right p) x b ∧ y = a * b
  | 4 => ∃ a < B, V (data p) x a ∧ y = exp2 a
  | 5 => ∃ a < B, V (data p) x a ∧ y = mUnpair1 a
  | 6 => ∃ a < B, V (data p) x a ∧ y = mUnpair2 a
  | 7 => ∃ a < B, ∃ b < B, V (left p) x a ∧ V (right p) x b ∧
      ((y = 1 ∧ a = b) ∨ (y = 0 ∧ a ≠ b))
  | 8 => ∃ a < B, ∃ b < B, V (left p) x a ∧ V (right p) x b ∧
      ((y = 1 ∧ a ≤ b) ∨ (y = 0 ∧ ¬ a ≤ b))
  | 9 => ∃ a < B, V (data p) x a ∧ ((y = 1 ∧ a ∈ Z) ∨ (y = 0 ∧ a ∉ Z))
  | 10 => ∃ a < B, V (data p) x a ∧ ((y = 1 ∧ a = 0) ∨ (y = 0 ∧ a ≠ 0))
  | 11 => ∃ a < B, ∃ b < B, V (left p) x a ∧ V (right p) x b ∧
      ((y = 1 ∧ (a = 0 ∨ b ≠ 0)) ∨ (y = 0 ∧ a ≠ 0 ∧ b = 0))
  | 12 => ∃ b < B, V (left p) x b ∧
      ((y = 1 ∧ ∀ j < b, ∃ a < B, V (right p) (mPair j x) a ∧ a ≠ 0) ∨
        (y = 0 ∧ ∃ j < b, V (right p) (mPair j x) 0))
  | 13 => ∃ b < B, V (left p) x b ∧
      ((y = 1 ∧ ∃ j < b, ∃ a < B, V (right p) (mPair j x) a ∧ a ≠ 0) ∨
        (y = 0 ∧ ∀ j < b, V (right p) (mPair j x) 0))
  | 14 => ∃ a < B, V (right p) x a ∧ V (left p) a y
  | _ => V (data p) (mPair y x) 0 ∧
      ∀ j < y, ∃ a < B, V (data p) (mPair j x) a ∧ a ≠ 0

def Step (Z : Set M) (B : M) (V : M → M → M → Prop) (p x y : M) : Prop :=
  0 < p ∧ ∃ kind : Kind, tag p = (kind.val : M) ∧ Rule kind Z B V p x y

def Value (B T p x y : M) : Prop :=
  ∃ r < B, bitM T r = 1 ∧ recordProgram r = p ∧ recordInput r = x ∧ recordOutput r = y

def IsTrace (Z : Set M) (B T : M) : Prop :=
  T < exp2 B ∧ ∀ r < B, bitM T r = 1 →
    Step Z B (Value B T) (recordProgram r) (recordInput r) (recordOutput r)

def Computes (Z : Set M) (p x y : M) : Prop :=
  ∃ B T : M, IsTrace Z B T ∧ Value B T p x y

theorem Value.output_lt (hI0 : ModelsISigma 0 M ∅) {B T p x y : M}
    (h : Value B T p x y) : y < B := by
  obtain ⟨r, hr, _, _, _, heq⟩ := h
  exact heq ▸ lt_of_le_of_lt (recordOutput_le hI0 r) hr

theorem Value.program_lt (hI0 : ModelsISigma 0 M ∅) {B T p x y : M}
    (h : Value B T p x y) : p < B := by
  obtain ⟨r, hr, _, heq, _, _⟩ := h
  exact heq ▸ lt_of_le_of_lt (recordProgram_le hI0 r) hr

theorem IsTrace.step {Z : Set M} {B T p x y : M}
    (h : IsTrace Z B T) (hv : Value B T p x y) : Step Z B (Value B T) p x y := by
  obtain ⟨r, hr, hTr, hp, hx, hy⟩ := hv
  simpa only [hp, hx, hy] using h.2 r hr hTr

end Pigeonhole_Principle.OracleProgram
