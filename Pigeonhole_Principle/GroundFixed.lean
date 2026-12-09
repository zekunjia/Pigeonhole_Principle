module

public import Pigeonhole_Principle.GroundMatrices
public import Pigeonhole_Principle.GroundSkolemTruth
public import Pigeonhole_Principle.GroundEndExtension

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundFixed

open ExpArith Ground GroundMatrix FirstOrderProof

universe u
variable {M : Type u} [ExpArith M]

noncomputable def usage : {m : ℕ} → FOFormula m → (Fin m → M) → M
  | _,.falsum,_ => 0
  | _,.eq t s,v => atom 0 (groundTerm v t) (groundTerm v s)+1
  | _,.le t s,v => atom 1 (groundTerm v t) (groundTerm v s)+1
  | _,.mem i _,_ => i.elim0
  | _,.imp φ ψ,v => usage φ v + usage ψ v
  | _,.all ψ,v => usage ψ (Fin.snoc v (canonicalCounter GroundCode.formulaKey ψ v))

theorem use_eq {p m : ℕ} (mask : F.{u} p) (φ : FOFormula m) (env : Fin m → F.{u} p) (v : Fin p → M) :
    (compile mask φ env).use.eval v = usage φ (fun i ↦ (env i).eval v) := by
  cases φ with
  | falsum | eq | le => simp [compile,Test.atom,term_eval,usage]
  | mem i _ => exact i.elim0
  | imp φ ψ => simp [compile,Test.imp,usage,use_eq mask φ env v,use_eq mask ψ env v]
  | all ψ =>
    rw [compile,usage,use_eq]
    apply congrArg (usage ψ)
    ext i; cases i using Fin.lastCases <;> simp [witness_eval]
termination_by sizeOf φ

def laws : List ArithmeticAxiom := [.zeroNeOne,.addZero,.addComm,.addAssoc,.mulZero,.mulOne,
  .mulComm,.mulAssoc,.distrib,.leRefl,.leTrans,.leAntisymm,.leTotal,.zeroLe,.addLe,.addLt,.mulLt,
  .addWitness,.successor,.expZero,.expSucc,.expAdd,.expMono,.expGrowth]

theorem in_laws (a : ArithmeticAxiom) : a ∈ laws := by cases a <;> simp [laws]

noncomputable def mask {p : ℕ} (n a : F.{u} p) : F.{u} p := BinaryString.Uniform.mk n a

noncomputable def lawTest (a : ArithmeticAxiom) : Test.{u} 5 :=
  compile (mask (.var 3) (.var 4)) (arithmeticAxiomSentence a) Fin.elim0

noncomputable def prescribed (δ : FOFormula 2) : Test.{u} 5 :=
  compile (mask (.var 3) (.var 4)) δ ![litF (.var 0),litF (.var 1)]

namespace Generic

noncomputable def signed (σ : FOFormula 1) : Test.{u} 6 :=
  compile (mask (.var 3) (.var 4)) σ ![litF (.var 5)]

noncomputable def guardTest {p : ℕ} (t : Test.{u} p) (B : F.{u} p) : P.{u} p :=
  (UniformBoundedPredicate.le t.use B).imp t.check

noncomputable def lawChecks : List ArithmeticAxiom → P.{u} 5
  | [] => .eq (.const 0) (.const 0)
  | a::as => (guardTest (lawTest a) (.var 3)).and (lawChecks as)

private theorem lawChecks_eval (as : List ArithmeticAxiom) (v : Fin 5 → M) :
    (lawChecks.{u} as).eval v ↔ ∀ a ∈ as, (lawTest a).use.eval v ≤ v 3 → (lawTest a).check.eval v := by
  induction as with
  | nil => simp [lawChecks]
  | cons a as ih => simp [lawChecks,guardTest,ih]

noncomputable def signedTest (σ : FOFormula 1) : UniformOraclePredicate.{u} 5 :=
  let bit := UniformOraclePredicate.oracleMem (UniformBoundedFunction.var (5 : Fin 6))
  let val := UniformOraclePredicate.arithmetic (signed.{u} σ).check
  let guard := UniformOraclePredicate.arithmetic (UniformBoundedPredicate.le (signed σ).use (.var 3))
  (guard.imp ((bit.imp val).and (val.imp bit))).allBound (.var 3)

noncomputable def check (σ : FOFormula 1) (δ : FOFormula 2) : UniformOraclePredicate.{u} 5 :=
  ((UniformOraclePredicate.arithmetic (lawChecks laws)).and
    (.arithmetic (guardTest (prescribed δ) (.var 3)))).and (signedTest σ)

private theorem check_iff (σ : FOFormula 1) (δ : FOFormula 2) (Z : Set M) (v : Fin 5 → M) :
    (check σ δ).eval Z v ↔
      (∀ a, (lawTest a).use.eval v ≤ v 3 → (lawTest a).check.eval v) ∧
      ((prescribed δ).use.eval v ≤ v 3 → (prescribed δ).check.eval v) ∧
      ∀ q < v 3, (signed σ).use.eval (Fin.snoc v q) ≤ v 3 → (q ∈ Z ↔ (signed σ).check.eval (Fin.snoc v q)) := by
  simp only [check,UniformOraclePredicate.eval_and,UniformOraclePredicate.eval_arithmetic,lawChecks_eval,
    guardTest,UniformBoundedPredicate.eval_imp,UniformBoundedPredicate.eval_le,UniformBoundedFunction.eval_var,
    signedTest,UniformOraclePredicate.eval_allBound,UniformOraclePredicate.eval_imp,UniformOraclePredicate.eval_oracleMem]
  simp only [show (5 : Fin 6) = Fin.last 5 from rfl,Fin.snoc_last,
    show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,Fin.snoc_castSucc,in_laws,forall_const]
  simp only [and_assoc,iff_def]

structure Satisfies (σ : FOFormula 1) (δ : FOFormula 2) (Z X : Set M) (e list : M) : Prop where
  laws (a : ArithmeticAxiom) : sat X (canonicalCounter GroundCode.formulaKey) (arithmeticAxiomSentence a) Fin.elim0
  target : sat X (canonicalCounter GroundCode.formulaKey) δ ![lit e,lit list]
  signed (q : M) : q ∈ Z ↔ sat X (canonicalCounter GroundCode.formulaKey) σ ![lit q]

private theorem law_use (v : Fin 5 → M) (a : ArithmeticAxiom) :
    (lawTest a).use.eval v = usage (arithmeticAxiomSentence a) (Fin.elim0 : Fin 0 → M) := by
  rw [lawTest,use_eq]
  exact congrArg _ (funext fun i ↦ i.elim0)

private theorem desired_args (v : Fin 5 → M) : (fun i ↦ ((![litF (.var 0),litF (.var 1)] : Fin 2 → F 5) i).eval v) =
    ![lit (v 0),lit (v 1)] := by ext i; fin_cases i <;> simp

private theorem desired_use (v : Fin 5 → M) (δ : FOFormula 2) :
    (prescribed δ).use.eval v = usage δ ![lit (v 0),lit (v 1)] := by rw [prescribed,use_eq,desired_args]

private theorem jump_args (v : Fin 6 → M) : (fun i ↦ ((![litF (.var 5)] : Fin 1 → F 6) i).eval v) = ![lit (v 5)] := by
  ext i; fin_cases i; simp

private theorem jump_use (σ : FOFormula 1) (v : Fin 5 → M) (q : M) : (signed σ).use.eval (Fin.snoc v q) = usage σ ![lit q] := by
  rw [signed,use_eq,jump_args]; rfl

private theorem law_ok (v : Fin 5 → M) (a : ArithmeticAxiom) (X : Set M)
    (h : Agree X (BinaryString.mk (v 3) (v 4)) ((lawTest a).use.eval v)) :
    (lawTest a).check.eval v ↔ sat X (canonicalCounter GroundCode.formulaKey) (arithmeticAxiomSentence a) Fin.elim0 := by
  have hv : (fun i : Fin 0 ↦ ((Fin.elim0 : Fin 0 → F 5) i).eval v) = Fin.elim0 := funext fun j ↦ j.elim0
  simpa only [lawTest,hv] using compile_iff (mask (.var 3) (.var 4)) X (arithmeticAxiomSentence a) Fin.elim0 v h

private theorem desired_ok (v : Fin 5 → M) (δ : FOFormula 2) (X : Set M)
    (h : Agree X (BinaryString.mk (v 3) (v 4)) ((prescribed δ).use.eval v)) :
    (prescribed δ).check.eval v ↔ sat X (canonicalCounter GroundCode.formulaKey) δ ![lit (v 0),lit (v 1)] := by
  simpa only [prescribed,desired_args] using compile_iff (mask (.var 3) (.var 4)) X δ ![litF (.var 0),litF (.var 1)] v h

private theorem unary_ok (φ : FOFormula 1) (v : Fin 5 → M) (q : M) (X : Set M)
    (h : Agree X (BinaryString.mk (v 3) (v 4))
      ((compile (mask (.var 3) (.var 4)) φ ![litF (.var 5)]).use.eval (Fin.snoc v q))) :
    (compile (mask (.var 3) (.var 4)) φ ![litF (.var 5)]).check.eval (Fin.snoc v q) ↔
      sat X (canonicalCounter GroundCode.formulaKey) φ ![lit q] := by
  have r := compile_iff (mask (.var 3) (.var 4)) X φ ![litF (.var 5)] (Fin.snoc v q) h
  rw [jump_args] at r
  exact r

private theorem jump_ok (σ : FOFormula 1) (v : Fin 5 → M) (q : M) (X : Set M)
    (h : Agree X (BinaryString.mk (v 3) (v 4)) ((signed σ).use.eval (Fin.snoc v q))) :
    (signed σ).check.eval (Fin.snoc v q) ↔ sat X (canonicalCounter GroundCode.formulaKey) σ ![lit q] :=
  unary_ok σ v q X h

theorem Satisfies.check_prefix {σ : FOFormula 1} {δ : FOFormula 2} {Z X : Set M} {e list : M}
    (h : Satisfies σ δ Z X e list) (k b A : M) (agree : Agree X (BinaryString.mk b A) b) :
    (check σ δ).eval Z ![e,list,k,b,A] := by
  let v := ![e,list,k,b,A]
  refine (check_iff σ δ Z v).mpr ⟨fun a ha ↦ (law_ok v a X (agree.mono ha)).mpr (h.laws a),
    fun ht ↦ (desired_ok v δ X (agree.mono ht)).mpr h.target,?_⟩
  intro q _ hq
  exact (h.signed q).trans (jump_ok σ v q X (agree.mono hq)).symm

theorem satisfies_of_approximations {σ : FOFormula 1} {δ : FOFormula 2} {Z X : Set M} {e list k : M}
    (approx : ∀ n B : M, ∃ b A : M, B ≤ b ∧ n ≤ b ∧
      (check σ δ).eval Z ![e,list,k,b,A] ∧ Agree X (BinaryString.mk b A) n) : Satisfies σ δ Z X e list := by
  constructor
  · intro a
    let n := usage (arithmeticAxiomSentence a) (Fin.elim0 : Fin 0 → M)
    obtain ⟨b,A,_,hn,h,eq⟩ := approx n 0
    let v := ![e,list,k,b,A]
    have hx : (lawTest a).use.eval v = n := law_use v a
    exact (law_ok v a X (hx ▸ eq)).mp (((check_iff σ δ Z v).mp h).1 a (hx ▸ hn))
  · let n := usage δ ![lit e,lit list]
    obtain ⟨b,A,_,hn,h,eq⟩ := approx n 0
    let v := ![e,list,k,b,A]
    have hx : (prescribed δ).use.eval v = n := desired_use v δ
    exact (desired_ok v δ X (hx ▸ eq)).mp (((check_iff σ δ Z v).mp h).2.1 (hx ▸ hn))
  · intro q
    let n := usage σ ![lit q]
    obtain ⟨b,A,hq,hn,h,eq⟩ := approx n (q+1)
    let v := ![e,list,k,b,A]
    have hx : (signed σ).use.eval (Fin.snoc v q) = n := jump_use σ v q
    have hqb : q < b := add_one_le_iff.mp hq
    exact (((check_iff σ δ Z v).mp h).2.2 q hqb (hx ▸ hn)).trans (jump_ok σ v q X (hx ▸ eq))

end Generic

noncomputable abbrev check (δ : FOFormula 2) : UniformOraclePredicate.{u} 5 := Generic.check.{u} signedJumpFormula.{u} δ
abbrev Satisfies (δ : FOFormula 2) (Z X : Set M) (e list : M) :=
  Generic.Satisfies signedJumpFormula.{u} δ Z X e list

theorem Satisfies.check_prefix {δ : FOFormula 2} {Z X : Set M} {e list : M}
    (s : Satisfies δ Z X e list) (k b a : M) (h : Agree X (BinaryString.mk b a) b) :
    (check δ).eval Z ![e,list,k,b,a] :=
  Generic.Satisfies.check_prefix (σ := signedJumpFormula.{u}) (δ := δ) (Z := Z) (X := X) (e := e) (list := list) s k b a h

theorem satisfies_of_approximations {δ : FOFormula 2} {Z X : Set M} {e list k : M}
    (approx : ∀ n B : M, ∃ b a : M, B ≤ b ∧ n ≤ b ∧
      (check δ).eval Z ![e,list,k,b,a] ∧ Agree X (BinaryString.mk b a) n) : Satisfies δ Z X e list :=
  Generic.satisfies_of_approximations (σ := signedJumpFormula.{u}) (δ := δ) (Z := Z) (X := X) (e := e) (list := list) (k := k) approx

end Pigeonhole_Principle.UniversalSequence.GroundFixed
