module

public import Pigeonhole_Principle.FinitePartition
public import Pigeonhole_Principle.PairSetExtension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def CodedHomogeneousSequence (r : ℕ) (F : (Fin r → M) → M)
    (B a c i : M) : Prop :=
  c < exp2 (B * a) ∧
    (∀ j < a, seqAt B c j < B) ∧
    (∀ j l : M, j < l → l < a → seqAt B c j < seqAt B c l) ∧
    ∀ v : Fin r → M, StrictMono v → (∀ j, v j < a) →
      F (fun j ↦ seqAt B c (v j)) = i

def StemFuture {r : ℕ} (B α s A : M) (v : Fin r → M) (x : M) : Prop :=
  (∃ t < s, (∀ j, v j < t) ∧ seqAt B α t = x) ∨ bitM A x = 1

def GoodStem (r : ℕ) (F : (Fin (r + 1) → M) → M)
    (B α s A : M) : Prop :=
  (∀ j < s, seqAt B α j < B) ∧
    (∀ j < s, ∀ l < s, j < l → seqAt B α j < seqAt B α l) ∧
    (∀ j < s, ∀ x < B, bitM A x = 1 → seqAt B α j < x) ∧
    ∀ v : Fin r → M, (∀ j, v j < s) →
      ∀ x < B, ∀ y < B,
        StemFuture B α s A v x → StemFuture B α s A v y →
        F (Fin.snoc (fun j ↦ seqAt B α (v j)) x) =
          F (Fin.snoc (fun j ↦ seqAt B α (v j)) y)

def profileLength (r : ℕ) (Q : M) : M := exp2 (Q * (r : M))

def profileBound (r : ℕ) (Q k : M) : M := exp2 (k * profileLength r Q)

def profileExponent (r : ℕ) (Q k : M) : M := k * profileLength r Q + 1

def StemExists (r : ℕ) (F : (Fin (r + 1) → M) → M)
    (B Q k s : M) : Prop :=
  ∀ t ≤ Q, s + t = Q →
    ∃ α < exp2 (B * Q), ∃ A < exp2 B,
      α < exp2 (B * s) ∧
      exp2 (profileExponent r Q k * t) ≤ cardMask B A ∧
      GoodStem r F B α s A

def ramseyBound : ℕ → M → M → M
  | 0, a, _ => a
  | 1, a, k => k * a + 1
  | r + 2, a, k =>
      let Q := ramseyBound (r + 1) a k + 1
      exp2 (profileExponent (r + 1) Q k * Q)

end Pigeonhole_Principle
