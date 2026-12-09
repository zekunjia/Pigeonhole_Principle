module

public import Pigeonhole_Principle.GroundMatrices
public import Pigeonhole_Principle.GroundCompactness
public import Pigeonhole_Principle.GroundConsistencySearch

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundMatrix

universe u
abbrev O (p : ℕ) := UniformOraclePredicate.{u} p
variable {M : Type u} [ExpArith M] {p : ℕ}

noncomputable def member (tag : ℕ) (a b : F p) : O p :=
  .oracleMem (atomF (.const tag) a b)
noncomputable def goodT (m raw : F p) : O p := member 2 m raw
noncomputable def goodF (m raw : F p) : O p := member 3 m raw
noncomputable def valT (m raw env g : F p) : O p := member 4 (m.pair raw) (env.pair g)
noncomputable def truthF (raw env : F p) : O p := member 5 raw env
noncomputable def same (l r : O p) : O p := (l.imp r).and (r.imp l)
noncomputable def eq (l r : F p) : O p := .arithmetic (.eq l r)
noncomputable def lt (l r : F p) : O p := .arithmetic (.lt l r)
noncomputable def num (n : ℕ) : F p := .const n
noncomputable def inc (f : F p) : F p := f.add (num 1)
noncomputable def node (n : ℕ) (a : F p) : F p := inc ((num n).pair a)
noncomputable def formNode (m : F p) (n : ℕ) (a : F p) : F p := node n (m.pair a)
noncomputable def row (r i : F p) : F p := .rowAt r i
noncomputable def liftF (f : F p) : F (p+1) := f.comp (fun j => .var j.castSucc)

noncomputable def extendsEnv (m env newEnv val : F p) : O p :=
  (eq (row newEnv m) val).and
    ((eq (row (liftF newEnv) (.var (Fin.last p))) (row (liftF env) (.var (Fin.last p)))).allBound m)

noncomputable def packed (m env root proof : F p) : O p :=
  ((eq (row proof (num 0)) root).and (eq (row proof m) (litF (num 0)))).and
    ((eq (row (liftF proof) (.var (Fin.last p)))
       (appF (num 3) (row (liftF env) (.var (Fin.last p)))
         (row (liftF proof) (inc (.var (Fin.last p)))))).allBound m)

noncomputable def addCode (x y : F p) : F p := node 3 (x.pair y)
noncomputable def mulCode (x y : F p) : F p := node 4 (x.pair y)
noncomputable def expCode (x : F p) : F p := node 5 x
noncomputable def skolem (raw args : F p) (pred : Bool) : F p :=
  let op := (num 4).add ((num 2).mul raw)
  appF (if pred then inc op else op) args (litF (num 0))

noncomputable def introT (k m c : F p) (ifGood : O p) (env g : F p) (ifVal : O p) : O p :=
  ((lt m k).and (lt c k)).imp ((ifGood.imp (goodT m c)).and (ifVal.imp (valT m c env g)))

noncomputable def introF (k m c : F p) (ifGood ifTruth : O p) : O p :=
  ((lt m k).and (lt c k)).imp ((ifGood.imp (goodF m c)).and ifTruth)

noncomputable def top : O p := eq (num 0) (num 0)

noncomputable def requirements : List (O.{u} 12) :=
  let k : F 12 := .var 0
  let m : F 12 := .var 1
  let x : F 12 := .var 2
  let y : F 12 := .var 3
  let e : F 12 := .var 4
  let a : F 12 := .var 5
  let b : F 12 := .var 6
  let w : F 12 := .var 7
  let t : F 12 := .var 8
  let g : F 12 := .var 9
  let proof : F 12 := .var 10
  let arg : F 12 := .var 11
  let binaryTerm (tag op : ℕ) :=
    let c := node tag (x.pair y)
    introT k m c ((goodT m x).and (goodT m y)) e (appF (num op) a b)
      ((valT m x e a).and (valT m y e b))
  let compare (tag atomTag : ℕ) :=
    let c := formNode m tag (x.pair y)
    introF k m c ((goodT m x).and (goodT m y))
      (((valT m x e a).and (valT m y e b)).imp (same (truthF c e) (member atomTag a b)))
  let ci := formNode m 3 (x.pair y)
  let ca := formNode m 4 x
  let child := goodF (inc m) x
  let valid := ((lt (inc m) k).and (lt x k)).and child
  let cargs := packed m e g proof
  let atWitness := extendsEnv m e w (skolem x g false)
  let atArb := extendsEnv m e t arg
  let zeroEnv := extendsEnv m e a (litF (num 0))
  let predEnv := extendsEnv m e w (skolem x g true)
  let succEnv := extendsEnv m e b (appF (num 0) (skolem x g true) (litF (num 1)))
  [
    introT k m (node 0 x) (lt x m) e (row e x) (lt x m),
    introT k m (node 1 (num 0)) top e (litF (num 0)) top,
    introT k m (node 2 (num 0)) top e (litF (num 1)) top,
    binaryTerm 3 0, binaryTerm 4 1,
    introT k m (expCode x) (goodT m x) e (appF (num 2) a (litF (num 0))) (valT m x e a),
    introF k m (formNode m 0 (num 0)) top (truthF (formNode m 0 (num 0)) e).not,
    compare 1 0, compare 2 1,
    introF k m ci ((goodF m x).and (goodF m y))
      (((goodF m x).and (goodF m y)).imp (same (truthF ci e) ((truthF x e).imp (truthF y e)))),
    introF k m ca child
      (((child.and cargs).and atWitness).imp (same (truthF ca e) (truthF x w))),
    (((valid.and cargs).and atWitness).and atArb).imp ((truthF x w).imp (truthF x t)),
    (((((valid.and cargs).and zeroEnv).and atArb).and predEnv).and succEnv).imp
      (((truthF x a).and (truthF x t).not).imp ((truthF x w).and (truthF x b).not))
  ]

noncomputable def conjoin {r : ℕ} : List (O.{u} r) → O.{u} r
  | [] => top
  | h::t => h.and (conjoin t)

theorem conjoin_iff {r : ℕ} (l : List (O.{u} r)) (X : Set M) (v : Fin r → M) :
    (conjoin l).eval X v ↔ ∀ Q ∈ l, Q.eval X v := by
  induction l with
  | nil => simp [conjoin,top,eq,num]
  | cons h t ih => simp [conjoin,ih]

noncomputable def indices {r : ℕ} (p : F r) : (j : ℕ) → F r
  | 0 => p.unpairLeft
  | j+1 => indices p.unpairRight j

noncomputable def values : Fin 12 → F.{u} 2 :=
  Fin.cons (.var 0) (fun j => indices (.var 1) j.val)

noncomputable def rule : O.{u} 2 := (conjoin requirements).comp values

noncomputable def encodeVals : {n : ℕ} → (Fin n → M) → M
  | 0,_ => 0
  | _+1,v => mPair (v 0) (encodeVals (Fin.tail v))

theorem indices_eval {n r : ℕ} (hI0 : ModelsISigma 0 M ∅) (v : Fin n → M) (j : Fin n)
    (a : F r) (x : Fin r → M) (he : a.eval x = encodeVals v) : (indices a j.val).eval x = v j := by
  induction n generalizing r with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp [indices, he, encodeVals, mUnpair1_mPair hI0]
    | succ j =>
      change (indices a.unpairRight j.val).eval x = (Fin.tail v) j
      apply ih
      simp [he,encodeVals,mUnpair2_mPair hI0]

def Laws (k : M) (X : Set M) : Prop :=
  ∀ v : Fin 12 → M, v 0 = k → ∀ Q ∈ requirements.{u}, Q.eval X v

theorem laws_iff (hI0 : ModelsISigma 0 M ∅) (k : M) (X : Set M) :
    Laws k X ↔ ∀ r : M, rule.{u}.eval X ![k,r] := by
  constructor
  · intro h r
    rw [rule,UniformOraclePredicate.eval_comp,conjoin_iff]
    exact h _ rfl
  · intro h v hv
    have t := h (encodeVals (Fin.tail v))
    rw [rule,UniformOraclePredicate.eval_comp,conjoin_iff] at t
    have allVals : (fun i => (values.{u} i).eval ![k,encodeVals (Fin.tail v)]) = v := by
      ext i
      cases i using Fin.cases with
      | zero => exact hv.symm
      | succ j => exact indices_eval hI0 (Fin.tail v) j _ _ rfl
    rwa [allVals] at t

end Pigeonhole_Principle.UniversalSequence.GroundAux
