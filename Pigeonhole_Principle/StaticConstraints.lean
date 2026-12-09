module

public import Pigeonhole_Principle.GroundMatrices
public import Pigeonhole_Principle.GroundEndExtension
public import Pigeonhole_Principle.GroundCompactness

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground.Static

open ExpArith GroundMatrix
universe u
variable {M : Type u} [ExpArith M]

inductive Rule (n : ℕ) where
  | query (f : F.{u} n)
  | arithmetic (a : P.{u} n)
  | imp (a b : Rule n)
  | and (a b : Rule n)
  | not (a : Rule n)

namespace Rule
variable {n r : ℕ}

def Holds (X : Set M) (v : Fin n → M) : Rule.{u} n → Prop
  | .query f => f.eval v ∈ X
  | .arithmetic p => p.eval v
  | .imp a b => a.Holds X v → b.Holds X v
  | .and a b => a.Holds X v ∧ b.Holds X v
  | .not a => ¬ a.Holds X v

noncomputable def use : Rule.{u} n → F.{u} n
  | .query f => f.add (.const 1)
  | .arithmetic _ => .const 0
  | .imp a b | .and a b => a.use.add b.use
  | .not a => a.use

noncomputable def checkAt (mask : F r) (v : Fin n → F r) : Rule.{u} n → P.{u} r
  | .query f => .eq (BinaryString.Uniform.bit mask (f.comp v)) (.const 1)
  | .arithmetic p => p.comp v
  | .imp a b => (a.checkAt mask v).imp (b.checkAt mask v)
  | .and a b => (a.checkAt mask v).and (b.checkAt mask v)
  | .not a => (a.checkAt mask v).not

theorem checkAt_iff (C : Rule.{u} n) (mask : F r) (v : Fin n → F r) (x : Fin r → M) (X : Set M)
    (agree : Agree X (mask.eval x) (C.use.eval (fun i ↦ (v i).eval x))) :
    (C.checkAt mask v).eval x ↔ C.Holds X (fun i ↦ (v i).eval x) := by
  induction C with
  | query f =>
    simp only [checkAt,UniformBoundedPredicate.eval_eq,BinaryString.Uniform.eval_bit,
      UniformBoundedFunction.eval_comp,UniformBoundedFunction.eval_const,Nat.cast_one,Holds]
    exact agree _ (by simp [use])
  | arithmetic p => rfl
  | imp a b ha hb => exact imp_congr (ha (agree.mono le_self_add)) (hb (agree.mono le_add_self))
  | and a b ha hb => exact and_congr (ha (agree.mono le_self_add)) (hb (agree.mono le_add_self))
  | not a ha => exact not_congr (ha agree)

theorem congr (C : Rule.{u} n) (v : Fin n → M) (X Y : Set M)
    (h : ∀ i < C.use.eval v, i ∈ X ↔ i ∈ Y) : C.Holds X v ↔ C.Holds Y v := by
  induction C with
  | query f => exact h _ (by simp [use])
  | arithmetic p => rfl
  | imp a b ha hb =>
    exact imp_congr (ha fun i hi ↦ h i (hi.trans_le le_self_add)) (hb fun i hi ↦ h i (hi.trans_le le_add_self))
  | and a b ha hb =>
    exact and_congr (ha fun i hi ↦ h i (hi.trans_le le_self_add)) (hb fun i hi ↦ h i (hi.trans_le le_add_self))
  | not a ha => exact not_congr (ha h)

end Rule

noncomputable def eqQ (s t : F.{u} 5) : Rule 5 := .query (atomF (.const 0) s t)
noncomputable def leQ (s t : F.{u} 5) : Rule 5 := .query (atomF (.const 1) s t)

noncomputable def rule : Rule.{u} 5 :=
  let f : F 5 := .var 0
  let s : F 5 := .var 1
  let t : F 5 := .var 2
  let v : F 5 := .var 3
  let z : F 5 := .var 4
  let ab := (eqQ s t).and (eqQ v z)
  (eqQ s s).and <| ((eqQ s t).imp (eqQ t s)).and <|
    ((eqQ s t).imp ((eqQ t v).imp (eqQ s v))).and <|
    (ab.imp (eqQ (appF f s v) (appF f t z))).and <|
    (ab.imp ((leQ s v).imp (leQ t z))).and <|
    (eqQ (litF (s.add t)) (appF (.const 0) (litF s) (litF t))).and <|
    (eqQ (litF (s.mul t)) (appF (.const 1) (litF s) (litF t))).and <|
    (eqQ (litF s.exp2) (appF (.const 2) (litF s) (litF (.const 0)))).and <|
    ((Rule.arithmetic (.le s t)).imp (leQ (litF s) (litF t))).and
      ((leQ (litF s) (litF t)).imp (.arithmetic (.le s t)))

noncomputable def check : P.{u} 2 :=
  let vars : Fin 5 → F.{u} 7 := ![.var 2,.var 3,.var 4,.var 5,.var 6]
  let mask : F.{u} 7 := BinaryString.Uniform.mk (.var 0) (.var 1)
  let body := (UniformBoundedPredicate.le (rule.use.comp vars) (.var 0)).imp (rule.checkAt mask vars)
  ((((body.allBound (.var 0)).allBound (.var 0)).allBound (.var 0)).allBound (.var 0)).allBound (.var 0)

theorem check_iff (b a : M) :
    check.eval ![b,a] ↔ ∀ (v : Fin 5 → M), (∀ i,v i < b) → rule.use.eval v ≤ b →
      rule.Holds {i : M | BinaryString.bit (BinaryString.mk b a) i = 1} v := by
  let vars : Fin 5 → F.{u} 7 := ![.var 2,.var 3,.var 4,.var 5,.var 6]
  let mask : F.{u} 7 := BinaryString.Uniform.mk (.var 0) (.var 1)
  let X := {i : M | BinaryString.bit (BinaryString.mk b a) i = 1}
  have row (f s t v z : M) :
      let x := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![b,a] f) s) t) v) z
      ((rule.use.comp vars).eval x ≤ b → (rule.checkAt mask vars).eval x) ↔
        (rule.use.eval ![f,s,t,v,z] ≤ b → rule.Holds X ![f,s,t,v,z]) := by
    intro x
    have args : (fun i ↦ (vars i).eval x) = ![f,s,t,v,z] := by ext i; fin_cases i <;> rfl
    rw [UniformBoundedFunction.eval_comp,args]
    apply imp_congr_right
    intro _
    exact (rule.checkAt_iff mask vars x X (fun _ _ ↦ Iff.rfl)).trans (args ▸ Iff.rfl)
  change (∀ f < b, ∀ s < b, ∀ t < b, ∀ v < b, ∀ z < b, _) ↔ _
  constructor
  · intro h v bound
    have vec : ![v 0,v 1,v 2,v 3,v 4] = v := by ext j; fin_cases j <;> rfl
    exact vec ▸ (row ..).mp (h _ (bound 0) _ (bound 1) _ (bound 2) _ (bound 3) _ (bound 4))
  · intro h f hf s hs t ht v hv z hz
    apply (row f s t v z).mpr
    exact h _ (by intro i; fin_cases i <;> assumption)

structure Facts (X : Set M) : Prop where
  refl (s : M) : atom 0 s s ∈ X
  symm {s t : M} : atom 0 s t ∈ X → atom 0 t s ∈ X
  trans {s t v : M} : atom 0 s t ∈ X → atom 0 t v ∈ X → atom 0 s v ∈ X
  appCong (f : M) {s t v z : M} : atom 0 s t ∈ X → atom 0 v z ∈ X →
    atom 0 (app f s v) (app f t z) ∈ X
  leCong {s t v z : M} : atom 0 s t ∈ X → atom 0 v z ∈ X → atom 1 s v ∈ X → atom 1 t z ∈ X
  numeral : NumeralDiagram X

private theorem rule_iff (X : Set M) (f s t v z : M) :
    rule.Holds X ![f,s,t,v,z] ↔
      atom 0 s s ∈ X ∧ (atom 0 s t ∈ X → atom 0 t s ∈ X) ∧
      (atom 0 s t ∈ X → atom 0 t v ∈ X → atom 0 s v ∈ X) ∧
      (atom 0 s t ∈ X ∧ atom 0 v z ∈ X → atom 0 (app f s v) (app f t z) ∈ X) ∧
      (atom 0 s t ∈ X ∧ atom 0 v z ∈ X → atom 1 s v ∈ X → atom 1 t z ∈ X) ∧
      atom 0 (lit (s+t)) (app 0 (lit s) (lit t)) ∈ X ∧
      atom 0 (lit (s*t)) (app 1 (lit s) (lit t)) ∈ X ∧
      atom 0 (lit (exp2 s)) (app 2 (lit s) (lit 0)) ∈ X ∧
      (s ≤ t → atom 1 (lit s) (lit t) ∈ X) ∧ (atom 1 (lit s) (lit t) ∈ X → s ≤ t) := by
  simp [rule,eqQ,leQ,Rule.Holds]

theorem facts_iff (X : Set M) : (∀ v : Fin 5 → M, rule.Holds X v) ↔ Facts X := by
  constructor
  · intro h
    have row (f s t v z : M) := (rule_iff X f s t v z).mp (h _)
    exact ⟨fun s ↦ (row 0 s 0 0 0).1,fun {s t} ↦ (row 0 s t 0 0).2.1,
      fun {s t v} ↦ (row 0 s t v 0).2.2.1,
      fun f {s t v z} h₁ h₂ ↦ (row f s t v z).2.2.2.1 ⟨h₁,h₂⟩,
      fun {s t v z} h₁ h₂ ↦ (row 0 s t v z).2.2.2.2.1 ⟨h₁,h₂⟩,
      ⟨fun s t ↦ (row 0 s t 0 0).2.2.2.2.2.1,
       fun s t ↦ (row 0 s t 0 0).2.2.2.2.2.2.1,
       fun s ↦ (row 0 s 0 0 0).2.2.2.2.2.2.2.1,
       fun s t ↦ ⟨(row 0 s t 0 0).2.2.2.2.2.2.2.2.1,(row 0 s t 0 0).2.2.2.2.2.2.2.2.2⟩⟩⟩
  · intro h v
    have vec : ![v 0,v 1,v 2,v 3,v 4] = v := by ext j; fin_cases j <;> rfl
    rw [← vec]
    exact (rule_iff ..).mpr ⟨h.refl _,h.symm,h.trans,fun e ↦ h.appCong _ e.1 e.2,
      fun e ↦ h.leCong e.1 e.2,h.numeral.add ..,h.numeral.mul ..,h.numeral.exp _,
      (h.numeral.le ..).mp,(h.numeral.le ..).mpr⟩

theorem facts_of_interpretation (X : Set M) (E : M → M) (F : M → M → M → M)
    (eqBit : ∀ s t, atom 0 s t ∈ X ↔ E s = E t)
    (leBit : ∀ s t, atom 1 s t ∈ X ↔ E s ≤ E t)
    (hlit : ∀ s, E (lit s) = s) (happ : ∀ f s t, E (app f s t) = F f (E s) (E t))
    (ha : ∀ s t, F 0 s t = s+t) (hm : ∀ s t, F 1 s t = s*t)
    (hp : ∀ s, F 2 s 0 = exp2 s) : Facts X := by
  refine ⟨fun s ↦ (eqBit ..).mpr rfl,fun h ↦ (eqBit ..).mpr ((eqBit ..).mp h).symm,
    fun h k ↦ (eqBit ..).mpr (((eqBit ..).mp h).trans ((eqBit ..).mp k)),?_,?_,?_⟩
  · intro f s t v z hs hv
    exact (eqBit ..).mpr (by rw [happ,happ,(eqBit ..).mp hs,(eqBit ..).mp hv])
  · intro s t v z hs hv h
    apply (leBit ..).mpr
    rw [← (eqBit ..).mp hs,← (eqBit ..).mp hv]
    exact (leBit ..).mp h
  · constructor
    · intro s t; exact (eqBit ..).mpr (by rw [hlit,happ,hlit,hlit,ha])
    · intro s t; exact (eqBit ..).mpr (by rw [hlit,happ,hlit,hlit,hm])
    · intro s; exact (eqBit ..).mpr (by rw [hlit,happ,hlit,hlit,hp])
    · intro s t; rw [leBit,hlit,hlit]

theorem check_of_agreement (b a : M) (X : Set M) (facts : Facts X)
    (agreement : Agree X (BinaryString.mk b a) b) : check.eval ![b,a] := by
  apply (check_iff b a).mpr
  intro v _ use
  exact (rule.congr v X _ (fun _ hi ↦ (agreement _ (hi.trans_le use)).symm)).mp ((facts_iff X).mpr facts v)

theorem facts_of_approximations (X : Set M)
    (approximations : ∀ n B : M, ∃ b a, B ≤ b ∧ check.eval ![b,a] ∧ Agree X (BinaryString.mk b a) n) :
    Facts X := by
  apply (facts_iff X).mp
  intro v
  let n : M := rule.use.eval v
  let total : M := ∑ i, v i
  let B := max n (total+1)
  obtain ⟨b,a,hb,test,agreement⟩ := approximations n B
  have low (i : Fin 5) : v i < b := by
    have hl : v i ≤ total := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    exact (hl.trans_lt (ExpArith.lt_add_one _)).trans_le ((le_max_right ..).trans hb)
  have row := (check_iff b a).mp test v low ((le_max_left ..).trans hb)
  exact (rule.congr v {i | BinaryString.bit (BinaryString.mk b a) i = 1} X agreement).mp row

theorem Facts.coherent {X : Set M} (f : Facts X) (w : Counter M)
    (inst : ∀ {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) (t : M),
      sat X w ψ (Fin.snoc v (w ψ v)) → sat X w ψ (Fin.snoc v t)) : Coherent X w :=
  ⟨f.refl,f.symm,f.trans,f.appCong,f.leCong,inst⟩

end Pigeonhole_Principle.UniversalSequence.Ground.Static
