module

public import Pigeonhole_Principle.GroundLocalRules

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundMatrix

universe u
variable {M : Type u} [ExpArith M]

def GT (X : Set M) (m raw : M) := atom 2 m raw ∈ X
def GF (X : Set M) (m raw : M) := atom 3 m raw ∈ X
def VT (X : Set M) (m raw e v : M) := atom 4 (mPair m raw) (mPair e v) ∈ X
def TF (X : Set M) (raw e : M) := atom 5 raw e ∈ X

def Ext (m e q a : M) : Prop := rowAt q m = a ∧ ∀ i < m, rowAt q i = rowAt e i
def Pack (m e g h : M) : Prop :=
  (rowAt h 0 = g ∧ rowAt h m = lit 0) ∧ ∀ i < m, rowAt h i = app 3 (rowAt e i) (rowAt h (i+1))
noncomputable def cw (x g : M) : M := app (4+2*x) g (lit 0)
noncomputable def pw (x g : M) : M := app (4+2*x+1) g (lit 0)

def termIntro (X : Set M) (k m c e g : M) (A B : Prop) : Prop :=
  (m < k ∧ c < k) → (A → GT X m c) ∧ (B → VT X m c e g)

def formIntro (X : Set M) (k m c : M) (A B : Prop) : Prop :=
  (m < k ∧ c < k) → (A → GF X m c) ∧ B

structure Rules (k : M) (X : Set M) : Prop where
  var (m x e : M) :
    termIntro X k m (GroundCode.node 0 x) e (rowAt e x) (x<m) (x<m)
  zero (m e : M) :
    termIntro X k m (GroundCode.node 1 0) e (lit 0) True True
  one (m e : M) :
    termIntro X k m (GroundCode.node 2 0) e (lit 1) True True
  add (m x y e a b : M) :
    termIntro X k m (GroundCode.node 3 (mPair x y)) e (app 0 a b) (GT X m x ∧ GT X m y) (VT X m x e a ∧ VT X m y e b)
  mul (m x y e a b : M) :
    termIntro X k m (GroundCode.node 4 (mPair x y)) e (app 1 a b) (GT X m x ∧ GT X m y) (VT X m x e a ∧ VT X m y e b)
  exp (m x e a : M) :
    termIntro X k m (GroundCode.node 5 x) e (app 2 a (lit 0)) (GT X m x) (VT X m x e a)
  bot (m e : M) :
    formIntro X k m (GroundCode.formNode m 0 0) True (¬ TF X (GroundCode.formNode m 0 0) e)
  equ (m x y e a b : M) :
    formIntro X k m (GroundCode.formNode m 1 (mPair x y)) (GT X m x ∧ GT X m y) ((VT X m x e a ∧ VT X m y e b) → (TF X (GroundCode.formNode m 1 (mPair x y)) e ↔ atom 0 a b ∈ X))
  ord (m x y e a b : M) :
    formIntro X k m (GroundCode.formNode m 2 (mPair x y)) (GT X m x ∧ GT X m y) ((VT X m x e a ∧ VT X m y e b) → (TF X (GroundCode.formNode m 2 (mPair x y)) e ↔ atom 1 a b ∈ X))
  imp (m x y e : M) :
    formIntro X k m (GroundCode.formNode m 3 (mPair x y)) (GF X m x ∧ GF X m y) ((GF X m x ∧ GF X m y) → (TF X (GroundCode.formNode m 3 (mPair x y)) e ↔ (TF X x e → TF X y e)))
  all (m x e w g h : M) :
    formIntro X k m (GroundCode.formNode m 4 x) (GF X (m+1) x) (((GF X (m+1) x ∧ Pack m e g h) ∧ Ext m e w (cw x g)) → (TF X (GroundCode.formNode m 4 x) e ↔ TF X x w))
  inst (m x e w t g h arg : M) :
    (((((m+1<k ∧ x<k) ∧ GF X (m+1) x) ∧ Pack m e g h) ∧ Ext m e w (cw x g)) ∧ Ext m e t arg) → TF X x w → TF X x t
  ind (m x e a b w t g h arg : M) :
    (((((((m+1<k ∧ x<k) ∧ GF X (m+1) x) ∧ Pack m e g h) ∧ Ext m e a (lit 0)) ∧ Ext m e t arg) ∧ Ext m e w (pw x g)) ∧ Ext m e b (app 0 (pw x g) (lit 1))) → (TF X x a ∧ ¬ TF X x t) → (TF X x w ∧ ¬ TF X x b)

end Pigeonhole_Principle.UniversalSequence.GroundAux
