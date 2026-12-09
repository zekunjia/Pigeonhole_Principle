module

public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def tupleCode (K : M) {r : ℕ} (v : Fin r → M) : M :=
  ∑ i, exp2 (K * (i.val : M)) * v i

theorem tupleCode_zero (K : M) (v : Fin 0 → M) : tupleCode K v = 0 := by
  simp [tupleCode]

theorem tupleCode_succ (K : M) {r : ℕ} (v : Fin (r + 1) → M) :
    tupleCode K v = tupleCode K (fun i ↦ v i.castSucc) +
      exp2 (K * (r : M)) * v (Fin.last r) := by
  rw [tupleCode, Fin.sum_univ_castSucc]
  rfl

theorem tupleCode_spec (hI0 : ModelsISigma 0 M S) (K : M) {r : ℕ}
    (v : Fin r → M) (hv : ∀ i, v i < exp2 K) :
    tupleCode K v < exp2 (K * (r : M)) ∧
      ∀ i : Fin r, seqAt K (tupleCode K v) (i.val : M) = v i := by
  induction r with
  | zero =>
    refine ⟨?_, fun i ↦ i.elim0⟩
    rw [tupleCode_zero]
    exact exp2_pos _
  | succ r ih =>
    obtain ⟨hc, hd⟩ := ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    obtain ⟨hbound, hlast, hold⟩ := seqAt_append hI0 hc (hv (Fin.last r))
    refine ⟨?_, ?_⟩
    · simpa only [tupleCode_succ, Nat.cast_succ] using hbound
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [tupleCode_succ, Fin.val_last] using hlast
      | cast i =>
        simp only [Fin.val_castSucc]
        rw [tupleCode_succ, hold (i.val : M) (ExpArith.natCast_strictMono i.isLt)]
        exact hd i

theorem tupleCode_lt (hI0 : ModelsISigma 0 M S) (K : M) {r : ℕ}
    (v : Fin r → M) (hv : ∀ i, v i < exp2 K) :
    tupleCode K v < exp2 (K * (r : M)) :=
  (tupleCode_spec hI0 K v hv).1

theorem seqAt_tupleCode (hI0 : ModelsISigma 0 M S) (K : M) {r : ℕ}
    (v : Fin r → M) (hv : ∀ i, v i < exp2 K) (i : Fin r) :
    seqAt K (tupleCode K v) (i.val : M) = v i :=
  (tupleCode_spec hI0 K v hv).2 i

theorem tupleCode_injective (hI0 : ModelsISigma 0 M S) (K : M) {r : ℕ}
    {v w : Fin r → M} (hv : ∀ i, v i < exp2 K) (hw : ∀ i, w i < exp2 K)
    (h : tupleCode K v = tupleCode K w) : v = w := by
  funext i
  rw [← seqAt_tupleCode hI0 K v hv i, h, seqAt_tupleCode hI0 K w hw i]

noncomputable def tupleDecode (K c : M) {r : ℕ} : Fin r → M :=
  fun i ↦ seqAt K c (i.val : M)

theorem tupleDecode_lt (hI0 : ModelsISigma 0 M S) (K c : M) {r : ℕ}
    (i : Fin r) : tupleDecode K c i < exp2 K := seqAt_lt hI0 _ _ _

theorem tupleDecode_tupleCode (hI0 : ModelsISigma 0 M S) (K : M) {r : ℕ}
    (v : Fin r → M) (hv : ∀ i, v i < exp2 K) :
    tupleDecode K (tupleCode K v) = v := by
  funext i
  exact seqAt_tupleCode hI0 K v hv i

theorem tupleCode_tupleDecode_eq_prefix (hI0 : ModelsISigma 0 M S)
    (K c : M) (r : ℕ) :
    tupleCode K (tupleDecode K c (r := r)) = seqPrefix K c (r : M) := by
  induction r with
  | zero => rw [tupleCode_zero, Nat.cast_zero, seqPrefix_zero]
  | succ r ih =>
    rw [tupleCode_succ, Nat.cast_succ, seqPrefix_append hI0]
    change tupleCode K (tupleDecode K c (r := r)) +
      exp2 (K * (r : M)) * seqAt K c (r : M) = _
    rw [ih]

theorem tupleCode_tupleDecode (hI0 : ModelsISigma 0 M S) (K c : M) {r : ℕ}
    (hc : c < exp2 (K * (r : M))) :
    tupleCode K (tupleDecode K c (r := r)) = c := by
  rw [tupleCode_tupleDecode_eq_prefix hI0, seqPrefix_eq_self hc]

theorem exists_tuple_code (hI0 : ModelsISigma 0 M S) (Q : M) {r : ℕ}
    (v : Fin r → M) (hv : ∀ i, v i < Q) :
    ∃ t < exp2 (Q * (r : M)),
      ∀ i : Fin r, seqAt Q t (i.val : M) = v i := by
  have hbound : ∀ i, v i < exp2 Q := fun i ↦ lt_trans (hv i) (lt_exp2 Q)
  exact ⟨tupleCode Q v, tupleCode_lt hI0 Q v hbound,
    seqAt_tupleCode hI0 Q v hbound⟩

theorem forall_tuple_iff_forall_code (hI0 : ModelsISigma 0 M S) (Q : M) {r : ℕ}
    (P : (Fin r → M) → Prop) :
    (∀ v : Fin r → M, (∀ i, v i < Q) → P v) ↔
      ∀ t < exp2 (Q * (r : M)),
        (∀ i : Fin r, tupleDecode Q t i < Q) → P (tupleDecode Q t) := by
  constructor
  · intro h t _ ht
    exact h _ ht
  · intro h v hv
    have hbound : ∀ i, v i < exp2 Q := fun i ↦ lt_trans (hv i) (lt_exp2 Q)
    have heq := tupleDecode_tupleCode hI0 Q v hbound
    have ht := h (tupleCode Q v) (tupleCode_lt hI0 Q v hbound)
    rw [heq] at ht
    exact ht hv

def natTerm {q : ℕ} : ℕ → L2Term q
  | 0 => .zero
  | n + 1 => .add (natTerm n) .one

theorem eval_natTerm {q : ℕ} (n : ℕ) (w : Fin q → M) :
    (natTerm n).eval w = (n : M) := by
  induction n with
  | zero => simp only [natTerm, L2Term.eval_zero, Nat.cast_zero]
  | succ n ih =>
    simp only [natTerm, L2Term.eval_add, L2Term.eval_one, ih, Nat.cast_succ]

def tupleCodeTerm {q : ℕ} (K : L2Term q) : {r : ℕ} → (Fin r → L2Term q) → L2Term q
  | 0, _ => .zero
  | r + 1, v => .add (tupleCodeTerm K (fun i ↦ v i.castSucc))
      (.mul (.exp2 (.mul K (natTerm r))) (v (Fin.last r)))

theorem eval_tupleCodeTerm {q r : ℕ} (K : L2Term q) (v : Fin r → L2Term q)
    (w : Fin q → M) :
    (tupleCodeTerm K v).eval w = tupleCode (K.eval w) (fun i ↦ (v i).eval w) := by
  induction r with
  | zero => rw [tupleCode_zero]; rfl
  | succ r ih =>
    simp only [tupleCodeTerm, L2Term.eval_add, L2Term.eval_mul,
      L2Term.eval_exp2, eval_natTerm, ih, tupleCode_succ]

namespace TermDefinable

theorem tupleCode {p r : ℕ} {K : (Fin p → M) → M}
    {v : Fin r → (Fin p → M) → M} (hK : TermDefinable K)
    (hv : ∀ i, TermDefinable (v i)) :
    TermDefinable (fun w ↦ Pigeonhole_Principle.tupleCode (K w) (fun i ↦ v i w)) := by
  change TermDefinable (fun w ↦ ∑ i, ExpArith.exp2 (K w * (i.val : M)) * v i w)
  exact fin_sum (fun i ↦ ((hK.mul (const (i.val : M))).exp2).mul (hv i))

end TermDefinable

theorem termDefinable_tupleCode (K : M) (r : ℕ) :
    TermDefinable (fun v : Fin r → M ↦ tupleCode K v) :=
  TermDefinable.tupleCode (.const K) (fun i ↦ .var i)

namespace Delta0Function

theorem tupleCode {p r : ℕ} {K : (Fin p → M) → M}
    {v : Fin r → (Fin p → M) → M} (hK : Delta0Function K)
    (hv : ∀ i, Delta0Function (v i)) :
    Delta0Function (fun w ↦ Pigeonhole_Principle.tupleCode (K w) (fun i ↦ v i w)) := by
  have ht : TermDefinable (fun z : Fin (r + 1) → M ↦
      Pigeonhole_Principle.tupleCode (z (Fin.last r)) (fun i ↦ z i.castSucc)) :=
    TermDefinable.tupleCode (.var (Fin.last r)) (fun i ↦ .var i.castSucc)
  let fs : Fin (r + 1) → (Fin p → M) → M := Fin.snoc v K
  have hfs : ∀ i, Delta0Function (fs i) := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [fs, Fin.snoc_last] using hK
    | cast i => simpa only [fs, Fin.snoc_castSucc] using hv i
  exact (ht.delta0Function.comp fs hfs).congr (fun _ ↦ by
    simp only [fs, Fin.snoc_last, Fin.snoc_castSucc])

theorem seqEntry {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {K c i : (Fin p → M) → M} (hK : Delta0Function K)
    (hc : Delta0Function c) (hi : Delta0Function i) :
    Delta0Function (fun w ↦ ExpArith.seqAt (K w) (c w) (i w)) :=
  ((seqAt hI0).comp ![K, c, i] (by intro j; fin_cases j <;> assumption)).congr
    (fun _ ↦ rfl)

theorem tupleDecode {p r : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {K c : (Fin p → M) → M} (hK : Delta0Function K)
    (hc : Delta0Function c) (i : Fin r) :
    Delta0Function (fun w ↦ Pigeonhole_Principle.tupleDecode (K w) (c w) i) :=
  seqEntry hI0 hK hc (.const (i.val : M))

end Delta0Function

namespace Delta0Definable

theorem bounded_alls {n q : ℕ} {P : (Fin (n + q) → M) → Prop}
    {b : (Fin n → M) → M} (hP : Delta0Definable P) (hb : TermDefinable b) :
    Delta0Definable (fun v : Fin n → M ↦
      ∀ w : Fin q → M, (∀ i, w i < b v) → P (Fin.append v w)) :=
  (hP.not.bounded_exs hb).not.congr (fun _ ↦ by simp)

end Delta0Definable

end Pigeonhole_Principle
