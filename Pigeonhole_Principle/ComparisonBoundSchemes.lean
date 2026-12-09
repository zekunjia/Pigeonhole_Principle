module

public import Pigeonhole_Principle.ComparisonHomogeneousSequences
public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.ComparisonBoundArithmetic
public import Pigeonhole_Principle.HalfConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace PartitionSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

def RelativeComparisonBound (P : PartitionSystem n M) (c : ℕ) : Prop :=
  ∀ b : M, 1 ≤ b → P.WidthAtMost (b + 1) →
    ∀ K t i : M, i < 2 → ¬ P.HomogeneousSequence K t (b + ceilDivM b (c : M) + 1) i

def SharpComparisonBound (P : PartitionSystem n M) : Prop :=
  ∀ b : M, 1 ≤ b → P.WidthAtMost (b + 1) →
    ∀ K t i : M, i < 2 → ¬ P.HomogeneousSequence K t (b + 2) i

end PartitionSystem

def ModelsRelativeComparisonBound (n c : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ P : PartitionSystem n M, P.Total → P.RelativeComparisonBound c

def ModelsHalfRelativeComparisonBound (n c : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ P : PartitionSystem n M, P.system.HalfConcentrated → P.RelativeComparisonBound c

def ModelsSharpComparisonBound (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ P : PartitionSystem n M, P.Total → P.SharpComparisonBound

def ModelsHalfSharpComparisonBound (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ P : PartitionSystem n M, P.system.HalfConcentrated → P.SharpComparisonBound

end Pigeonhole_Principle
