module

public import Pigeonhole_Principle.OracleCounterNumeric
public import Pigeonhole_Principle.UniformBoundedTabulation

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M]

noncomputable def CodedProgram.encode (P : CodedProgram r M) : M :=
  mPair P.length (mPair P.width P.code)

noncomputable def CodedProgram.decode (e : M) : CodedProgram r M :=
  ⟨mUnpair1 e, mUnpair1 (mUnpair2 e), mUnpair2 (mUnpair2 e)⟩

theorem CodedProgram.decode_encode (hI0 : ModelsISigma 0 M ∅) (P : CodedProgram r M) :
    CodedProgram.decode P.encode = P := by
  cases P
  simp [CodedProgram.encode, CodedProgram.decode, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

structure UniformCodedProgram (r p : ℕ) where
  length : UniformBoundedFunction.{u} p
  width : UniformBoundedFunction.{u} p
  code : UniformBoundedFunction.{u} p

namespace UniformCodedProgram

def eval (P : UniformCodedProgram.{u} r p) (v : Fin p → M) : CodedProgram r M :=
  ⟨P.length.eval v, P.width.eval v, P.code.eval v⟩

noncomputable def encoded (P : UniformCodedProgram.{u} r p) : UniformBoundedFunction.{u} p :=
  P.length.pair (P.width.pair P.code)

@[simp] theorem eval_encoded (P : UniformCodedProgram.{u} r p) (v : Fin p → M) :
    P.encoded.eval v = (P.eval v).encode := rfl

def tableWidth (F : UniformBoundedFunction.{u} (p + 1)) (L : UniformBoundedFunction.{u} p) :
    UniformBoundedFunction.{u} p :=
  .term (F.bound.subst (Fin.snoc L2Term.var L.bound))

theorem tableWidth_bound (F : UniformBoundedFunction.{u} (p + 1))
    (L : UniformBoundedFunction.{u} p) (hI0 : ModelsISigma 0 M ∅)
    (v : Fin p → M) (x : M) (hx : x < L.eval v) :
    F.eval (Fin.snoc v x) < exp2 ((tableWidth F L).eval v) := by
  have henv : (fun i ↦ (Fin.snoc (α := fun _ ↦ L2Term p) L2Term.var L.bound i).eval v) =
      Fin.snoc v (L.bound.eval v) := by
    ext i
    cases i using Fin.lastCases <;> simp
  have hw : (tableWidth F L).eval v = F.bound.eval (Fin.snoc v (L.bound.eval v)) := by
    simp only [tableWidth, UniformBoundedFunction.eval_term, L2Term.eval_subst, henv]
  rw [hw]
  apply lt_of_lt_of_le (F.lt_bound hI0 (Fin.snoc v x))
  apply le_trans (term_eval_mono F.bound ?_) (ExpArith.lt_exp2 _).le
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using (hx.trans (L.lt_bound hI0 v)).le
  | cast i => simp only [Fin.snoc_castSucc]; exact le_rfl

noncomputable def ofTable (r : ℕ) (F : UniformBoundedFunction.{u} (p + 1))
    (L : UniformBoundedFunction.{u} p) : UniformCodedProgram.{u} r p where
  length := L
  width := tableWidth F L
  code := (UniformBoundedFunction.exists_tabulation F (tableWidth F L) L
    (fun {_} _ hI0 v x hx ↦ tableWidth_bound F L hI0 v x hx)).choose

theorem ofTable_spec (F : UniformBoundedFunction.{u} (p + 1)) (L : UniformBoundedFunction.{u} p)
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) :
    let P := (ofTable r F L).eval v
    P.length = L.eval v ∧ P.code < exp2 (P.width * P.length) ∧
      ∀ x < P.length, seqAt P.width P.code x = F.eval (Fin.snoc v x) := by
  have h := (UniformBoundedFunction.exists_tabulation F (tableWidth F L) L
    (fun {_} _ hI0 v x hx ↦ tableWidth_bound F L hI0 v x hx)).choose_spec hI0 v
  exact ⟨rfl, h⟩

theorem ofTable_lookup (F : UniformBoundedFunction.{u} (p + 1)) (L : UniformBoundedFunction.{u} p)
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (pc : M)
    (hp : 0 < pc) (hpn : pc ≤ L.eval v) :
    ((ofTable r F L).eval v).lookup pc = decodeInstruction (F.eval (Fin.snoc v (subM pc 1))) := by
  have hpred : subM pc 1 < L.eval v := by
    have h1 : (1 : M) ≤ pc := by simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hp
    have he : subM pc 1 + 1 = pc := subM_add_cancel h1
    exact (he ▸ ExpArith.lt_add_one (subM pc 1)).trans_le hpn
  have hs := (ofTable_spec (r := r) F L hI0 v).2.2 (subM pc 1) hpred
  have hpall : 0 < pc ∧ pc ≤ ((ofTable r F L).eval v).length := ⟨hp, hpn⟩
  unfold CodedProgram.lookup
  rw [ite_eq_left hpall]
  exact congrArg decodeInstruction hs

end UniformCodedProgram

noncomputable def encodeInstructionFunction {p r : ℕ}
    (cmd : Instruction (UniformBoundedFunction.{u} p) r) : UniformBoundedFunction.{u} p :=
  match cmd with
  | .halt => (UniformBoundedFunction.const 0).pair ((UniformBoundedFunction.const 0).pair ((UniformBoundedFunction.const 0).pair (.const 0)))
  | .inc i q => (UniformBoundedFunction.const 1).pair ((UniformBoundedFunction.const i.val).pair (q.pair (.const 0)))
  | .dec i q q0 => (UniformBoundedFunction.const 2).pair ((UniformBoundedFunction.const i.val).pair (q.pair q0))
  | .query i q q0 => (UniformBoundedFunction.const 3).pair ((UniformBoundedFunction.const i.val).pair (q.pair q0))

@[simp] theorem eval_encodeInstructionFunction {p r : ℕ}
    (cmd : Instruction (UniformBoundedFunction.{u} p) r) (v : Fin p → M) :
    (encodeInstructionFunction cmd).eval v =
      encodeInstruction (cmd.mapControls (fun F ↦ F.eval v)) := by
  cases cmd <;> simp [encodeInstructionFunction, encodeInstruction, Instruction.mapControls]

end Pigeonhole_Principle.OracleCounter
