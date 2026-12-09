module

public import Pigeonhole_Principle.FunctionClosure

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open ExpArith

universe u

def TermValuesBelow {M : Type*} [ExpArith M] {m : ℕ} :
    L2Term m → (Fin m → M) → M → Prop
  | .var i, v, B => v i < B
  | .zero, _, B => 0 < B
  | .one, _, B => 1 < B
  | .add s t, v, B => s.eval v + t.eval v < B ∧ TermValuesBelow s v B ∧ TermValuesBelow t v B
  | .mul s t, v, B => s.eval v * t.eval v < B ∧ TermValuesBelow s v B ∧ TermValuesBelow t v B
  | .exp2 t, v, B => exp2 (t.eval v) < B ∧ TermValuesBelow t v B

namespace TermValuesBelow

variable {M : Type*} [ExpArith M] {m : ℕ} {v : Fin m → M} {B C : M}

theorem eval_lt {t : L2Term m} (h : TermValuesBelow t v B) : t.eval v < B := by
  cases t with
  | var i | zero | one => exact h
  | add s t | mul s t | exp2 t => exact h.1

theorem mono {t : L2Term m} (h : TermValuesBelow t v B) (hBC : B ≤ C) :
    TermValuesBelow t v C := by
  induction t with
  | var i | zero | one => exact h.trans_le hBC
  | add s t ihs iht => exact ⟨h.1.trans_le hBC, ihs h.2.1, iht h.2.2⟩
  | mul s t ihs iht => exact ⟨h.1.trans_le hBC, ihs h.2.1, iht h.2.2⟩
  | exp2 t ih => exact ⟨h.1.trans_le hBC, ih h.2⟩

end TermValuesBelow

def joinMajorants {m : ℕ} (s t : L2Term m) : L2Term m := .add (.add s t) .one

theorem left_lt_joinMajorants {M : Type*} [ExpArith M] {m : ℕ}
    (s t : L2Term m) (v : Fin m → M) : s.eval v < (joinMajorants s t).eval v :=
  lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)

theorem right_lt_joinMajorants {M : Type*} [ExpArith M] {m : ℕ}
    (s t : L2Term m) (v : Fin m → M) : t.eval v < (joinMajorants s t).eval v :=
  lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)

def termMajorant {m : ℕ} : L2Term m → L2Term m
  | .var i => .add (.var i) .one
  | .zero => .one
  | .one => .add .one .one
  | .add s t => joinMajorants (.add s t) (joinMajorants (termMajorant s) (termMajorant t))
  | .mul s t => joinMajorants (.mul s t) (joinMajorants (termMajorant s) (termMajorant t))
  | .exp2 t => joinMajorants (.exp2 t) (termMajorant t)

theorem termValuesBelow_majorant {M : Type*} [ExpArith M] {m : ℕ}
    (t : L2Term m) (v : Fin m → M) : TermValuesBelow t v ((termMajorant t).eval v) := by
  induction t with
  | var i => exact ExpArith.lt_add_one _
  | zero => exact zero_lt_one
  | one => exact ExpArith.lt_add_one _
  | add s t ihs iht =>
      refine ⟨left_lt_joinMajorants (.add s t) _ v, ihs.mono ?_, iht.mono ?_⟩
      · exact (left_lt_joinMajorants (termMajorant s) (termMajorant t) v).le.trans
          (right_lt_joinMajorants (.add s t) _ v).le
      · exact (right_lt_joinMajorants (termMajorant s) (termMajorant t) v).le.trans
          (right_lt_joinMajorants (.add s t) _ v).le
  | mul s t ihs iht =>
      refine ⟨left_lt_joinMajorants (.mul s t) _ v, ihs.mono ?_, iht.mono ?_⟩
      · exact (left_lt_joinMajorants (termMajorant s) (termMajorant t) v).le.trans
          (right_lt_joinMajorants (.mul s t) _ v).le
      · exact (right_lt_joinMajorants (termMajorant s) (termMajorant t) v).le.trans
          (right_lt_joinMajorants (.mul s t) _ v).le
  | exp2 t ih =>
      exact ⟨left_lt_joinMajorants (.exp2 t) _ v,
        ih.mono (right_lt_joinMajorants (.exp2 t) _ v).le⟩

theorem termValuesBelow_of_majorant_le {M : Type*} [ExpArith M] {m : ℕ}
    (t : L2Term m) (v : Fin m → M) {B : M} (hB : (termMajorant t).eval v ≤ B) :
    TermValuesBelow t v B := (termValuesBelow_majorant t v).mono hB

inductive BoundedSyntax : ℕ → ℕ → Type
  | falsum {m k : ℕ} : BoundedSyntax m k
  | eq {m k : ℕ} (s t : L2Term m) : BoundedSyntax m k
  | le {m k : ℕ} (s t : L2Term m) : BoundedSyntax m k
  | mem {m k : ℕ} (j : Fin k) (t : L2Term m) : BoundedSyntax m k
  | imp {m k : ℕ} (φ ψ : BoundedSyntax m k) : BoundedSyntax m k
  | bdAllLe {m k : ℕ} (b : L2Term m) (φ : BoundedSyntax (m + 1) k) : BoundedSyntax m k
  | bdExLe {m k : ℕ} (b : L2Term m) (φ : BoundedSyntax (m + 1) k) : BoundedSyntax m k

namespace BoundedSyntax

def formula : {m k : ℕ} → BoundedSyntax m k → L2Formula m k
  | _, _, .falsum => .falsum
  | _, _, .eq s t => .eq s t
  | _, _, .le s t => .le s t
  | _, _, .mem j t => .mem j t
  | _, _, .imp φ ψ => .imp φ.formula ψ.formula
  | _, _, .bdAllLe b φ => .bdAllLe b φ.formula
  | _, _, .bdExLe b φ => .bdExLe b φ.formula

theorem isSigma0 {m k : ℕ} (φ : BoundedSyntax m k) : φ.formula.IsSigma0 := by
  induction φ with
  | falsum => exact .falsum
  | eq s t => exact .eq s t
  | le s t => exact .le s t
  | mem j t => exact .mem j t
  | imp φ ψ ihφ ihψ => exact .imp ihφ ihψ
  | bdAllLe b φ ih => exact .bdAllLe b ih
  | bdExLe b φ ih => exact .bdExLe b ih

def Within {M : Type*} [ExpArith M] :
    {m k : ℕ} → BoundedSyntax m k → (Fin m → M) → M → Prop
  | _, _, .falsum, _, _ => True
  | _, _, .eq s t, v, B => TermValuesBelow s v B ∧ TermValuesBelow t v B
  | _, _, .le s t, v, B => TermValuesBelow s v B ∧ TermValuesBelow t v B
  | _, _, .mem _ t, v, B => TermValuesBelow t v B
  | _, _, .imp φ ψ, v, B => φ.Within v B ∧ ψ.Within v B
  | _, _, .bdAllLe b φ, v, B =>
      TermValuesBelow b v B ∧ ∀ x, x ≤ b.eval v → φ.Within (Fin.snoc v x) B
  | _, _, .bdExLe b φ, v, B =>
      TermValuesBelow b v B ∧ ∀ x, x ≤ b.eval v → φ.Within (Fin.snoc v x) B

theorem Within.mono {M : Type*} [ExpArith M] {m k : ℕ} {φ : BoundedSyntax m k}
    {v : Fin m → M} {B C : M} (h : φ.Within v B) (hBC : B ≤ C) : φ.Within v C := by
  induction φ with
  | falsum => trivial
  | eq s t | le s t => exact ⟨h.1.mono hBC, h.2.mono hBC⟩
  | mem j t => exact TermValuesBelow.mono h hBC
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | bdAllLe b φ ih => exact ⟨h.1.mono hBC, fun x hx ↦ ih (h.2 x hx)⟩
  | bdExLe b φ ih => exact ⟨h.1.mono hBC, fun x hx ↦ ih (h.2 x hx)⟩

def majorant : {m k : ℕ} → BoundedSyntax m k → L2Term m
  | _, _, .falsum => .one
  | _, _, .eq s t => joinMajorants (termMajorant s) (termMajorant t)
  | _, _, .le s t => joinMajorants (termMajorant s) (termMajorant t)
  | _, _, .mem _ t => termMajorant t
  | _, _, .imp φ ψ => joinMajorants φ.majorant ψ.majorant
  | _, _, .bdAllLe b φ =>
      joinMajorants (termMajorant b) (φ.majorant.subst (Fin.snoc L2Term.var b))
  | _, _, .bdExLe b φ =>
      joinMajorants (termMajorant b) (φ.majorant.subst (Fin.snoc L2Term.var b))

theorem substitute_bound_le {M : Type*} [ExpArith M] {m : ℕ}
    (t : L2Term (m + 1)) (b : L2Term m) (v : Fin m → M) {x : M} (hx : x ≤ b.eval v) :
    t.eval (Fin.snoc v x) ≤ (t.subst (Fin.snoc L2Term.var b)).eval v := by
  rw [L2Term.eval_subst]
  apply term_eval_mono
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hx
  | cast i => simp

theorem within_majorant {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : BoundedSyntax m k) (v : Fin m → M) : φ.Within v (φ.majorant.eval v) := by
  induction φ with
  | falsum => trivial
  | eq s t | le s t =>
      exact ⟨(termValuesBelow_majorant s v).mono (left_lt_joinMajorants _ _ _).le,
        (termValuesBelow_majorant t v).mono (right_lt_joinMajorants _ _ _).le⟩
  | mem j t => exact termValuesBelow_majorant t v
  | imp φ ψ ihφ ihψ =>
      exact ⟨(ihφ v).mono (left_lt_joinMajorants _ _ _).le,
        (ihψ v).mono (right_lt_joinMajorants _ _ _).le⟩
  | bdAllLe b φ ih =>
      refine ⟨(termValuesBelow_majorant b v).mono (left_lt_joinMajorants _ _ _).le, ?_⟩
      intro x hx
      exact (ih (Fin.snoc v x)).mono
        ((substitute_bound_le φ.majorant b v hx).trans (right_lt_joinMajorants _ _ _).le)
  | bdExLe b φ ih =>
      refine ⟨(termValuesBelow_majorant b v).mono (left_lt_joinMajorants _ _ _).le, ?_⟩
      intro x hx
      exact (ih (Fin.snoc v x)).mono
        ((substitute_bound_le φ.majorant b v hx).trans (right_lt_joinMajorants _ _ _).le)

theorem within_of_majorant_le {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : BoundedSyntax m k) (v : Fin m → M) {B : M} (hB : φ.majorant.eval v ≤ B) :
    φ.Within v B := (φ.within_majorant v).mono hB

theorem within_and_majorantValues {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : BoundedSyntax m k) (v : Fin m → M) :
    φ.Within v ((termMajorant φ.majorant).eval v) ∧
      TermValuesBelow φ.majorant v ((termMajorant φ.majorant).eval v) := by
  have h := termValuesBelow_majorant φ.majorant v
  exact ⟨φ.within_of_majorant_le v h.eval_lt.le, h⟩

theorem bounded_variable_lt {M : Type*} [ExpArith M] {m : ℕ}
    {b : L2Term m} {v : Fin m → M} {B x : M}
    (hb : TermValuesBelow b v B) (hx : x ≤ b.eval v) : x < B := hx.trans_lt hb.eval_lt

end BoundedSyntax

theorem exists_boundedSyntax {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0) :
    ∃ s : BoundedSyntax m k, s.formula = φ := by
  induction hφ with
  | falsum => exact ⟨.falsum, rfl⟩
  | eq s t => exact ⟨.eq s t, rfl⟩
  | le s t => exact ⟨.le s t, rfl⟩
  | mem j t => exact ⟨.mem j t, rfl⟩
  | imp _ _ ihφ ihψ =>
      obtain ⟨s, rfl⟩ := ihφ
      obtain ⟨t, rfl⟩ := ihψ
      exact ⟨.imp s t, rfl⟩
  | bdAllLe b _ ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨.bdAllLe b s, rfl⟩
  | bdExLe b _ ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨.bdExLe b s, rfl⟩

def BoundedEvaluationWithin {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (B : M) : Prop :=
  ∃ s : BoundedSyntax m k, s.formula = φ ∧ s.Within v B

theorem boundedEvaluationWithin_exists_majorant {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) :
    ∃ B : L2Term m, ∀ {M : Type u} [ExpArith M] (v : Fin m → M),
      BoundedEvaluationWithin φ v (B.eval v) := by
  obtain ⟨s, rfl⟩ := exists_boundedSyntax hφ
  exact ⟨s.majorant, fun v ↦ ⟨s, rfl, s.within_majorant v⟩⟩

theorem BoundedEvaluationWithin.mono {M : Type*} [ExpArith M] {m k : ℕ}
    {φ : L2Formula m k} {v : Fin m → M} {B C : M}
    (h : BoundedEvaluationWithin φ v B) (hBC : B ≤ C) : BoundedEvaluationWithin φ v C := by
  obtain ⟨s, hs, hbound⟩ := h
  exact ⟨s, hs, hbound.mono hBC⟩

end Pigeonhole_Principle.OrdinaryArithmetic
