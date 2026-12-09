module

public import Pigeonhole_Principle.OracleTraceUnions

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def truthValue (P : Prop) : M := by
  classical
  exact if P then 1 else 0

theorem truthValue_clause (P : Prop) :
    (truthValue (M := M) P = 1 ∧ P) ∨ (truthValue (M := M) P = 0 ∧ ¬ P) := by
  classical
  by_cases h : P
  · exact Or.inl ⟨by simp [truthValue, h], h⟩
  · exact Or.inr ⟨by simp [truthValue, h], h⟩

@[simp] theorem truthValue_eq_one (P : Prop) : truthValue (M := M) P = 1 ↔ P := by
  classical
  by_cases h : P <;> simp [truthValue, h]

@[simp] theorem truthValue_eq_zero (P : Prop) : truthValue (M := M) P = 0 ↔ ¬ P := by
  classical
  by_cases h : P <;> simp [truthValue, h]

@[simp] theorem truthValue_true : truthValue (M := M) True = 1 := by simp [truthValue]
@[simp] theorem truthValue_false : truthValue (M := M) False = 0 := by simp [truthValue]

theorem computes_literal (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (a x : M) :
    Computes Z (literal a) x a := by
  apply (isTrace_empty Z).adjoin hI0
  refine ⟨node_pos 0 a, 0, tag_node hI0 _ _, ?_⟩
  change a = data (literal a)
  rw [literal, data_node hI0]

theorem computes_input (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x : M) :
    Computes Z inputCode x x := by
  apply (isTrace_empty Z).adjoin hI0
  exact ⟨node_pos 1 0, 1, tag_node hI0 _ _, rfl⟩

theorem Computes.unary_rule (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u y : M} (h : Computes Z a x u) (kind : Kind)
    (hrule : ∀ B T : M, Value B T a x u →
      Rule kind Z B (Value B T) (node kind a) x y) : Computes Z (node kind a) x y := by
  obtain ⟨B, T, hT, hv⟩ := h
  exact hT.adjoin hI0 ⟨node_pos kind a, kind, tag_node hI0 _ _, hrule B T hv⟩

theorem Computes.binary_rule (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v y : M} (ha : Computes Z a x u) (hb : Computes Z b x v) (kind : Kind)
    (hrule : ∀ B T : M, Value B T a x u → Value B T b x v →
      Rule kind Z B (Value B T) (binary kind a b) x y) : Computes Z (binary kind a b) x y := by
  obtain ⟨B, T, hT, hva⟩ := ha
  obtain ⟨C, U, hU, hvb⟩ := hb
  obtain ⟨D, W, hW, hTV, hUV⟩ := hT.union hI0 hU
  exact hW.adjoin hI0 ⟨node_pos kind _, kind, tag_node hI0 _ _,
    hrule D W (hTV _ _ _ hva) (hUV _ _ _ hvb)⟩

theorem Computes.add (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v : M} (ha : Computes Z a x u) (hb : Computes Z b x v) :
    Computes Z (binary 2 a b) x (u + v) := by
  apply ha.binary_rule hI0 hb 2
  intro B T hu hv
  change ∃ a' < B, ∃ b' < B, Value B T (left (binary 2 a b)) x a' ∧
    Value B T (right (binary 2 a b)) x b' ∧ u + v = a' + b'
  rw [left_binary hI0, right_binary hI0]
  exact ⟨u, hu.output_lt hI0, v, hv.output_lt hI0, hu, hv, rfl⟩

theorem Computes.mul (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v : M} (ha : Computes Z a x u) (hb : Computes Z b x v) :
    Computes Z (binary 3 a b) x (u * v) := by
  apply ha.binary_rule hI0 hb 3
  intro B T hu hv
  change ∃ a' < B, ∃ b' < B, Value B T (left (binary 3 a b)) x a' ∧
    Value B T (right (binary 3 a b)) x b' ∧ u * v = a' * b'
  rw [left_binary hI0, right_binary hI0]
  exact ⟨u, hu.output_lt hI0, v, hv.output_lt hI0, hu, hv, rfl⟩

theorem Computes.exp2 (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u : M} (ha : Computes Z a x u) : Computes Z (node 4 a) x (ExpArith.exp2 u) := by
  apply ha.unary_rule hI0 4
  intro B T hu
  change ∃ a' < B, Value B T (data (node 4 a)) x a' ∧ ExpArith.exp2 u = ExpArith.exp2 a'
  rw [data_node hI0]
  exact ⟨u, hu.output_lt hI0, hu, rfl⟩

theorem Computes.unpairLeft (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u : M} (ha : Computes Z a x u) : Computes Z (node 5 a) x (mUnpair1 u) := by
  apply ha.unary_rule hI0 5
  intro B T hu
  change ∃ a' < B, Value B T (data (node 5 a)) x a' ∧ mUnpair1 u = mUnpair1 a'
  rw [data_node hI0]
  exact ⟨u, hu.output_lt hI0, hu, rfl⟩

theorem Computes.unpairRight (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u : M} (ha : Computes Z a x u) : Computes Z (node 6 a) x (mUnpair2 u) := by
  apply ha.unary_rule hI0 6
  intro B T hu
  change ∃ a' < B, Value B T (data (node 6 a)) x a' ∧ mUnpair2 u = mUnpair2 a'
  rw [data_node hI0]
  exact ⟨u, hu.output_lt hI0, hu, rfl⟩

theorem Computes.eq (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v : M} (ha : Computes Z a x u) (hb : Computes Z b x v) :
    Computes Z (binary 7 a b) x (truthValue (u = v)) := by
  apply ha.binary_rule hI0 hb 7
  intro B T hu hv
  simp only [Rule, left_binary hI0, right_binary hI0]
  exact ⟨u, hu.output_lt hI0, v, hv.output_lt hI0, hu, hv, truthValue_clause (u = v)⟩

theorem Computes.le (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v : M} (ha : Computes Z a x u) (hb : Computes Z b x v) :
    Computes Z (binary 8 a b) x (truthValue (u ≤ v)) := by
  apply ha.binary_rule hI0 hb 8
  intro B T hu hv
  simp only [Rule, left_binary hI0, right_binary hI0]
  exact ⟨u, hu.output_lt hI0, v, hv.output_lt hI0, hu, hv, truthValue_clause (u ≤ v)⟩

theorem Computes.oracle (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u : M} (ha : Computes Z a x u) :
    Computes Z (node 9 a) x (truthValue (u ∈ Z)) := by
  apply ha.unary_rule hI0 9
  intro B T hu
  simp only [Rule, data_node hI0]
  exact ⟨u, hu.output_lt hI0, hu, truthValue_clause (u ∈ Z)⟩

theorem Computes.negate (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a x u : M} (ha : Computes Z a x u) :
    Computes Z (node 10 a) x (truthValue (u = 0)) := by
  apply ha.unary_rule hI0 10
  intro B T hu
  simp only [Rule, data_node hI0]
  exact ⟨u, hu.output_lt hI0, hu, truthValue_clause (u = 0)⟩

theorem Computes.implies (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u v : M} (ha : Computes Z a x u) (hb : Computes Z b x v) :
    Computes Z (binary 11 a b) x (truthValue (u = 0 ∨ v ≠ 0)) := by
  apply ha.binary_rule hI0 hb 11
  intro B T hu hv
  simp only [Rule, left_binary hI0, right_binary hI0]
  refine ⟨u, hu.output_lt hI0, v, hv.output_lt hI0, hu, hv, ?_⟩
  simpa only [not_or, not_not] using (truthValue_clause (M := M) (u = 0 ∨ v ≠ 0))

theorem Computes.implies_truth (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x : M} {P Q : Prop}
    (ha : Computes Z a x (truthValue P)) (hb : Computes Z b x (truthValue Q)) :
    Computes Z (binary 11 a b) x (truthValue (P → Q)) := by
  have h := ha.implies hI0 hb
  have heq : (truthValue (M := M) P = 0 ∨ truthValue (M := M) Q ≠ 0) ↔ (P → Q) := by
    simp only [truthValue_eq_zero, ne_eq, not_not]
    tauto
  exact (congrArg (truthValue (M := M)) (propext heq)) ▸ h

theorem Computes.compose (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {a b x u y : M} (hb : Computes Z b x u) (ha : Computes Z a u y) :
    Computes Z (binary 14 a b) x y := by
  obtain ⟨B, T, hT, hvb⟩ := hb
  obtain ⟨C, U, hU, hva⟩ := ha
  obtain ⟨D, W, hW, hTV, hUV⟩ := hT.union hI0 hU
  have hvb' := hTV _ _ _ hvb
  have hva' := hUV _ _ _ hva
  apply hW.adjoin hI0
  refine ⟨node_pos 14 _, 14, tag_node hI0 _ _, ?_⟩
  simp only [Rule, left_binary hI0, right_binary hI0]
  exact ⟨u, hvb'.output_lt hI0, hvb', hva'⟩

end Pigeonhole_Principle.OracleProgram
