module

public import Pigeonhole_Principle.GroundLocalFields

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundMatrix

universe u
variable {M : Type u} [ExpArith M]

private theorem extends_iff {p : ℕ} (m e w v : F.{u} p) (X : Set M) (u : Fin p → M) :
    (extendsEnv m e w v).eval X u ↔ Ext (m.eval u) (e.eval u) (w.eval u) (v.eval u) := by
  simp [extendsEnv,Ext,eq,row,liftF]

private theorem packed_iff {p : ℕ} (m e g w : F.{u} p) (X : Set M) (u : Fin p → M) :
    (packed m e g w).eval X u ↔ Pack (m.eval u) (e.eval u) (g.eval u) (w.eval u) := by
  simp [packed,Pack,eq,row,litF,appF,liftF,inc,num,Ground.lit,Ground.app]

private theorem introT_iff {p : ℕ} (k m c : F.{u} p) (G : O p) (e a : F p) (V : O p)
    (X : Set M) (u : Fin p → M) :
    (introT k m c G e a V).eval X u ↔ termIntro X (k.eval u) (m.eval u) (c.eval u)
      (e.eval u) (a.eval u) (G.eval X u) (V.eval X u) := by
  simp [introT,termIntro,lt,goodT,member,GT,valT,VT]
private theorem introF_iff {p : ℕ} (k m c : F.{u} p) (G T : O p)
    (X : Set M) (u : Fin p → M) :
    (introF k m c G T).eval X u ↔ formIntro X (k.eval u) (m.eval u) (c.eval u)
      (G.eval X u) (T.eval X u) := by simp [introF,formIntro,lt,goodF,member,GF]

private theorem vec_0 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 0 = a := rfl

private theorem vec_1 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 1 = b := rfl

private theorem vec_2 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 2 = c := rfl

private theorem vec_3 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 3 = d := rfl

private theorem vec_4 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 4 = e := rfl

private theorem vec_5 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 5 = f := rfl

private theorem vec_6 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 6 = g := rfl

private theorem vec_7 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 7 = h := rfl

private theorem vec_8 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 8 = i := rfl

private theorem vec_9 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 9 = j := rfl

private theorem vec_10 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 10 = k := rfl

private theorem vec_11 {α : Type*} (a b c d e f g h i j k l : α) : (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → α) 11 = l := rfl

local macro "ground_rule" " using " t:term : tactic => `(tactic|
  simpa only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6,
      vec_7, vec_8, vec_9, vec_10, vec_11, requirements, List.getElem_cons_zero,
      List.getElem_cons_succ, introT_iff, introF_iff, packed_iff, extends_iff, UniformOraclePredicate.eval_and, UniformOraclePredicate.eval_imp,
       UniformOraclePredicate.eval_not, UniformOraclePredicate.eval_arithmetic, UniformOraclePredicate.eval_oracleMem, UniformBoundedPredicate.eval_eq, UniformBoundedPredicate.eval_lt, UniformBoundedFunction.eval_pair, UniformBoundedFunction.eval_add,
       UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_rowAt, UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var, atomF_eval, litF_eval, appF_eval,
       addCode, mulCode, expCode, goodT, goodF, valT, truthF,
      member, GT, GF, VT, TF, lt, eq,
      skolem, cw, pw, inc, num, node, formNode,
      GroundCode.formNode, GroundCode.node, same, top, row, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, ite_true, ite_false, Bool.false_eq_true, iff_def, eq_self] using $t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem rules_iff (k : M) (X : Set M) : Laws k X ↔ Rules k X := by
  constructor
  · intro allRules
    constructor
    · intro m x e
      have z := allRules (![k,m,x,0,e,0,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 0) (by decide))
      change (requirements.{u}[0]).eval X _ at z
      ground_rule using z
    · intro m e
      have z := allRules (![k,m,0,0,e,0,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 1) (by decide))
      change (requirements.{u}[1]).eval X _ at z
      ground_rule using z
    · intro m e
      have z := allRules (![k,m,0,0,e,0,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 2) (by decide))
      change (requirements.{u}[2]).eval X _ at z
      ground_rule using z
    · intro m x y e a b
      have z := allRules (![k,m,x,y,e,a,b,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 3) (by decide))
      change (requirements.{u}[3]).eval X _ at z
      ground_rule using z
    · intro m x y e a b
      have z := allRules (![k,m,x,y,e,a,b,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 4) (by decide))
      change (requirements.{u}[4]).eval X _ at z
      ground_rule using z
    · intro m x e a
      have z := allRules (![k,m,x,0,e,a,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 5) (by decide))
      change (requirements.{u}[5]).eval X _ at z
      ground_rule using z
    · intro m e
      have z := allRules (![k,m,0,0,e,0,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 6) (by decide))
      change (requirements.{u}[6]).eval X _ at z
      ground_rule using z
    · intro m x y e a b
      have z := allRules (![k,m,x,y,e,a,b,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 7) (by decide))
      change (requirements.{u}[7]).eval X _ at z
      ground_rule using z
    · intro m x y e a b
      have z := allRules (![k,m,x,y,e,a,b,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 8) (by decide))
      change (requirements.{u}[8]).eval X _ at z
      ground_rule using z
    · intro m x y e
      have z := allRules (![k,m,x,y,e,0,0,0,0,0,0,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 9) (by decide))
      change (requirements.{u}[9]).eval X _ at z
      ground_rule using z
    · intro m x e w g h
      have z := allRules (![k,m,x,0,e,0,0,w,0,g,h,0] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 10) (by decide))
      change (requirements.{u}[10]).eval X _ at z
      ground_rule using z
    · intro m x e w t g h arg
      have z := allRules (![k,m,x,0,e,0,0,w,t,g,h,arg] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 11) (by decide))
      change (requirements.{u}[11]).eval X _ at z
      ground_rule using z
    · intro m x e a b w t g h arg
      have z := allRules (![k,m,x,0,e,a,b,w,t,g,h,arg] : Fin 12 → M) rfl _ (List.getElem_mem (l := requirements.{u}) (n := 12) (by decide))
      change (requirements.{u}[12]).eval X _ at z
      ground_rule using z
  · intro h v hv Q hQ
    subst k
    simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · ground_rule using h.var (v 1) (v 2) (v 4)
    · ground_rule using h.zero (v 1) (v 4)
    · ground_rule using h.one (v 1) (v 4)
    · ground_rule using h.add (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    · ground_rule using h.mul (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    · ground_rule using h.exp (v 1) (v 2) (v 4) (v 5)
    · ground_rule using h.bot (v 1) (v 4)
    · ground_rule using h.equ (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    · ground_rule using h.ord (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    · ground_rule using h.imp (v 1) (v 2) (v 3) (v 4)
    · ground_rule using h.all (v 1) (v 2) (v 4) (v 7) (v 9) (v 10)
    · ground_rule using h.inst (v 1) (v 2) (v 4) (v 7) (v 8) (v 9) (v 10) (v 11)
    · ground_rule using h.ind (v 1) (v 2) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)

end Pigeonhole_Principle.UniversalSequence.GroundAux
