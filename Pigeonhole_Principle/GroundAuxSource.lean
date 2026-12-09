module

public import Pigeonhole_Principle.GroundLocalFields
public import Pigeonhole_Principle.GroundSkolemTruth

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundMatrix GroundCode
universe u
variable {M : Type u} [ExpArith M]

def srcG (A : ℕ → Type) (key : {n : ℕ} → A n → ℕ) (K : ℕ) (m raw : M) : Prop :=
  ∃ (n : ℕ) (t : A n), n < K ∧ key t < K ∧ m = (n:M) ∧ raw = (key t:M)

def srcV (K : ℕ) (m raw e g : M) : Prop :=
  ∃ (n : ℕ) (t : L2Term n), n < K ∧ termKey t < K ∧ m = (n:M) ∧ raw = (termKey t:M) ∧
    groundTerm (fun i => rowAt e (i.val:M)) t = g

def srcT (X : Set M) (K : ℕ) (raw e : M) : Prop :=
  ∃ (n : ℕ) (φ : FOFormula n), n < K ∧ formulaKey φ < K ∧ raw = (formulaKey φ:M) ∧
    sat X (canonicalCounter formulaKey) φ (fun i => rowAt e (i.val:M))

noncomputable def source (X : Set M) (K : ℕ) : Set M := {q |
  let tag := mUnpair1 q
  let s := mUnpair1 (mUnpair2 q)
  let t := mUnpair2 (mUnpair2 q)
  ((tag = 0 ∨ tag = 1) ∧ q ∈ X) ∨
    (tag = 2 ∧ srcG L2Term termKey K s t) ∨
    (tag = 3 ∧ srcG FOFormula formulaKey K s t) ∨
    (tag = 4 ∧ srcV K (mUnpair1 s) (mUnpair2 s) (mUnpair1 t) (mUnpair2 t)) ∨
    (tag = 5 ∧ srcT X K s t)}

variable (h0 : ModelsISigma 0 M ∅) (X : Set M) (K : ℕ)
include h0

theorem source_zero (a b : M) : atom 0 a b ∈ source X K ↔ atom 0 a b ∈ X := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0]

theorem source_one (a b : M) : atom 1 a b ∈ source X K ↔ atom 1 a b ∈ X := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0]

theorem source_GT (m raw : M) : GT (source X K) m raw ↔
    ∃ (n : ℕ) (t : L2Term n), n < K ∧ termKey t < K ∧ m = (n:M) ∧ raw = (termKey t:M) := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0,srcG]

theorem source_GF (m raw : M) : GF (source X K) m raw ↔
    ∃ (n : ℕ) (φ : FOFormula n), n < K ∧ formulaKey φ < K ∧ m = (n:M) ∧ raw = (formulaKey φ:M) := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0,srcG]

theorem source_VT (m raw e g : M) : VT (source X K) m raw e g ↔
    ∃ (n : ℕ) (t : L2Term n), n < K ∧ termKey t < K ∧ m = (n:M) ∧ raw = (termKey t:M) ∧
      groundTerm (fun i => rowAt e (i.val:M)) t = g := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0,srcV]

theorem source_TF (raw e : M) : TF (source X K) raw e ↔
    ∃ (n : ℕ) (φ : FOFormula n), n < K ∧ formulaKey φ < K ∧ raw = (formulaKey φ:M) ∧
      sat X (canonicalCounter formulaKey) φ (fun i => rowAt e (i.val:M)) := by
  change ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
  norm_num [atom,mUnpair1_mPair h0,mUnpair2_mPair h0,srcT]

end Pigeonhole_Principle.UniversalSequence.GroundAux
