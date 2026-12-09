module

public import Pigeonhole_Principle.GroundTermEvaluation
public import Pigeonhole_Principle.DefinableLeastSkolem

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

abbrev Schema := Σ p : ℕ, FOFormula (p+1)

noncomputable def pack : {n : ℕ} → (Fin n → M) → M
  | 0, _ => 0
  | n+1, v => mPair (v 0) (pack (n := n) (v ∘ Fin.succ))

noncomputable def unpack : (n : ℕ) → M → Fin n → M
  | 0, _ => Fin.elim0
  | n+1, a => Fin.cons (mUnpair1 a) (unpack n (mUnpair2 a))

theorem unpack_pack (hI0 : ModelsISigma 0 M ∅) {n : ℕ} (v : Fin n → M) : unpack n (pack v) = v := by
  induction n with
  | zero => exact funext fun j ↦ j.elim0
  | succ n ih =>
    ext j
    cases j using Fin.cases <;> simp [pack,unpack,ih,mUnpair1_mPair hI0,mUnpair2_mPair hI0]

private theorem unpack_definable (hI0 : ModelsISigma 0 M ∅) {n r : ℕ}
    {f : (Fin r → M) → M} (hf : Delta0Function f) (i : Fin n) :
    Delta0Function (fun v ↦ unpack n (f v) i) := by
  induction n generalizing f with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact .unpairLeft hI0 hf
    | succ i => exact ih (.unpairRight hI0 hf) i

noncomputable def counterValue (hPA : ModelsFirstOrderPA M) (σ : Schema) (a : M) : M :=
  leastSkolem hPA σ.2.not (unpack σ.1 a)

private theorem counterValue_definable (hPA : ModelsFirstOrderPA M) (σ : Schema) {r : ℕ}
    {f : (Fin r → M) → M} (hf : Delta0Function f) : FirstOrderFunction (fun v ↦ counterValue hPA σ (f v)) :=
  (leastSkolem_definable hPA σ.2.not).comp (fun i v ↦ unpack σ.1 (f v) i)
    (fun i ↦ .of_delta0 (unpack_definable hPA.isSigma0 hf i))

theorem universal_counter_iff (hPA : ModelsFirstOrderPA M) {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) :
    (∀ t : M, FOHolds ψ (Fin.snoc v t)) ↔ FOHolds ψ (Fin.snoc v (counterValue hPA ⟨m,ψ⟩ (pack v))) := by
  constructor
  · exact fun h ↦ h _
  · intro h t
    by_contra ht
    have neg : FOHolds ψ.not (Fin.snoc v t) := ht
    have bad := (leastSkolem_spec hPA ψ.not v ⟨t,neg⟩).1
    simp only [counterValue,unpack_pack hPA.isSigma0] at h
    exact bad h

theorem predecessor_of_failure (hPA : ModelsFirstOrderPA M) {m : ℕ} (ψ : FOFormula (m+1))
    (v : Fin m → M) (hzero : FOHolds ψ (Fin.snoc v 0)) (t : M) (bad : ¬ FOHolds ψ (Fin.snoc v t)) :
    let z := subM (counterValue hPA ⟨m,ψ⟩ (pack v)) 1
    FOHolds ψ (Fin.snoc v z) ∧ ¬FOHolds ψ (Fin.snoc v (z+1)) := by
  classical
  let c := leastSkolem hPA ψ.not v
  have h := leastSkolem_spec hPA ψ.not v (show ∃ t, FOHolds ψ.not (Fin.snoc v t) from ⟨t,bad⟩)
  have no : ¬ FOHolds ψ (Fin.snoc v c) := h.1
  have ne : c ≠ 0 := fun eq ↦ no (eq ▸ hzero)
  have pos : 0 < c := lt_of_le_of_ne zero_le (Ne.symm ne)
  have hc : 1 ≤ c := by simpa only [zero_add] using add_one_le_iff.mpr pos
  have eq : subM c 1+1 = c := subM_add_cancel hc
  have lt : subM c 1 < c := (ExpArith.lt_add_one _).trans_eq eq
  have yes : FOHolds ψ (Fin.snoc v (subM c 1)) := Classical.byContradiction fun hn ↦ h.2 _ lt hn
  simp only [counterValue,unpack_pack hPA.isSigma0]
  change FOHolds ψ (Fin.snoc v (subM c 1)) ∧ ¬FOHolds ψ (Fin.snoc v (subM c 1+1))
  rwa [eq,and_iff_right yes]

private noncomputable def symbol (hPA : ModelsFirstOrderPA M) (decode : ℕ → Schema) : ℕ → M → M → M
  | 0 => (· + ·)
  | 1 => (· * ·)
  | 2 => fun a _ ↦ exp2 a
  | 3 => mPair
  | k+4 => fun a _ ↦ if k % 2 = 0 then counterValue hPA (decode (k/2)) a
        else subM (counterValue hPA (decode (k/2)) a) 1

private theorem symbol_definable (hPA : ModelsFirstOrderPA M) (decode : ℕ → Schema) (n : ℕ) :
    FirstOrderFunction (fun v : Fin 3 → M ↦ symbol hPA decode n (v 1) (v 2)) := by
  match n with
  | 0 => exact (FirstOrderFunction.var 1).add (.var 2)
  | 1 => exact (FirstOrderFunction.var 1).mul (.var 2)
  | 2 => exact (FirstOrderFunction.var 1).exp2
  | 3 => exact .of_delta0 (.pair hPA.isSigma0 (.var 1) (.var 2))
  | k+4 =>
    by_cases even : k%2 = 0
    · simpa only [symbol,ite_eq_left even] using counterValue_definable hPA (decode (k/2))
        (Delta0Function.var (1 : Fin 3))
    · simpa only [symbol,ite_eq_right even] using (counterValue_definable hPA (decode (k/2))
        (Delta0Function.var (1 : Fin 3))).subM (.const 1)

private noncomputable def lookup (S : ℕ → M → M → M) : ℕ → M → M → M → M
  | 0, _, _, _ => 0
  | n+1, f, a, b => if f = (n:M) then S n a b else lookup S n f a b

private theorem lookup_definable (S : ℕ → M → M → M)
    (hs : ∀ n, FirstOrderFunction (fun v : Fin 3 → M ↦ S n (v 1) (v 2))) (n : ℕ) :
    FirstOrderFunction (fun v : Fin 3 → M ↦ lookup S n (v 0) (v 1) (v 2)) := by
  induction n with
  | zero => exact .const 0
  | succ n ih => exact function_ite (.of_delta0 ((Delta0Function.var 0).eq (.const (n:M)))) (hs n) ih

private theorem lookup_at (S : ℕ → M → M → M) {j n : ℕ} (hj : j < n) (a b : M) :
    lookup S n (j:M) a b = S j a b := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hn | rfl
    · simpa only [lookup,ite_eq_right (Nat.cast_injective.ne hn.ne : (j:M) ≠ n)] using ih hn
    · simp only [lookup,ite_true]

structure Fragment (hPA : ModelsFirstOrderPA M) (K : ℕ) (decode : ℕ → Schema) where
  interpret : M → M → M → M
  evaluation : Evaluation interpret
  add (a b : M) : interpret 0 a b = a+b
  mul (a b : M) : interpret 1 a b = a*b
  exp (a b : M) : interpret 2 a b = exp2 a
  pair (a b : M) : interpret 3 a b = mPair a b
  counter {j : ℕ} (hj : j < K) (a b : M) : interpret ((4 + 2*j : ℕ) : M) a b = counterValue hPA (decode j) a
  predecessor {j : ℕ} (hj : j < K) (a b : M) :
    interpret ((4 + 2*j + 1 : ℕ) : M) a b = subM (counterValue hPA (decode j) a) 1

theorem exists_fragment (hPA : ModelsFirstOrderPA M) (K : ℕ) (decode : ℕ → Schema) :
    Nonempty (Fragment hPA K decode) := by
  let S := symbol hPA decode
  let F := lookup S (4+2*K)
  obtain ⟨E⟩ := exists_evaluation hPA F (lookup_definable S (symbol_definable hPA decode) _)
  refine ⟨⟨F,E,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [Nat.cast_zero,S,symbol,F] using lookup_at (j := 0) S (n := 4+2*K) (by omega)
  · simpa only [Nat.cast_one,S,symbol,F] using lookup_at (j := 1) S (n := 4+2*K) (by omega)
  · simpa only [Nat.cast_ofNat,S,symbol,F] using lookup_at (j := 2) S (n := 4+2*K) (by omega)
  · simpa only [Nat.cast_ofNat,S,symbol,F] using lookup_at (j := 3) S (n := 4+2*K) (by omega)
  · intro j hj a b
    rw [show F ((4+2*j:ℕ):M) a b = S (4+2*j) a b from lookup_at S (by omega) a b,
      Nat.add_comm 4]
    simp [S,symbol]
  · intro j hj a b
    rw [show F ((4+2*j+1:ℕ):M) a b = S (4+2*j+1) a b from lookup_at S (by omega) a b,
      show 4+2*j+1 = (2*j+1)+4 by omega]
    simp [S,symbol,show (2*j+1)/2 = j by omega]

end Pigeonhole_Principle.UniversalSequence.Ground
