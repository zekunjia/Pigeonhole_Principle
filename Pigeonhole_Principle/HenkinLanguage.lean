module

public import Pigeonhole_Principle.SecondOrderSentenceSyntax
public import Pigeonhole_Principle.FoundationSyntaxTranslation

@[expose] public section

namespace Pigeonhole_Principle.HenkinBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

abbrev FunctionSymbol := FoundationBridge.FunctionSymbol

inductive RelationSymbol : ℕ → Type
  | equal : RelationSymbol 2
  | le : RelationSymbol 2
  | number : RelationSymbol 1
  | set : RelationSymbol 1
  | member : RelationSymbol 2

abbrev language : Language := ⟨FunctionSymbol, RelationSymbol⟩

instance languageEq : Language.Eq language := ⟨RelationSymbol.equal⟩

def numberAtom {n : ℕ} (t : ClosedSemiterm language n) : Semisentence language n :=
  .rel RelationSymbol.number ![t]

def setAtom {n : ℕ} (t : ClosedSemiterm language n) : Semisentence language n :=
  .rel RelationSymbol.set ![t]

inductive SortAxiom
  | zero | one | add | mul | exp2

def sortAxiom : SortAxiom → Sentence language
  | .zero => numberAtom (.func FoundationBridge.FunctionSymbol.zero ![])
  | .one => numberAtom (.func FoundationBridge.FunctionSymbol.one ![])
  | .add => .all (.all (numberAtom (.bvar 1) 🡒 numberAtom (.bvar 0) 🡒
      numberAtom (.func FoundationBridge.FunctionSymbol.add ![.bvar 1, .bvar 0])))
  | .mul => .all (.all (numberAtom (.bvar 1) 🡒 numberAtom (.bvar 0) 🡒
      numberAtom (.func FoundationBridge.FunctionSymbol.mul ![.bvar 1, .bvar 0])))
  | .exp2 => .all (numberAtom (.bvar 0) 🡒
      numberAtom (.func FoundationBridge.FunctionSymbol.exp2 ![.bvar 0]))

def sortTheory : FFL.FirstOrder.Theory language := Set.range sortAxiom

universe u

variable (U : Type u) [S : Tarski.Structure language U]

@[simp] theorem eval_all_constructor {n : ℕ} (φ : Semisentence language (n + 1))
    (e : Fin n → U) :
    (Semiformula.all φ).Eval e Empty.elim ↔
      ∀ x : U, φ.Eval (Matrix.vecCons x e) Empty.elim := Iff.rfl

def IsNumber (x : U) : Prop := S.rel RelationSymbol.number ![x]
def IsSet (x : U) : Prop := S.rel RelationSymbol.set ![x]
abbrev NumberDomain := {x : U // IsNumber U x}
abbrev SetDomain := {x : U // IsSet U x}

def extension (X : SetDomain U) : Set (NumberDomain U) :=
  {x | S.rel RelationSymbol.member ![x.val, X.val]}

def secondOrderDomain : Set (Set (NumberDomain U)) := Set.range (extension U)

structure SortLaws : Prop where
  zero : IsNumber U (S.func FoundationBridge.FunctionSymbol.zero ![])
  one : IsNumber U (S.func FoundationBridge.FunctionSymbol.one ![])
  add : ∀ x y, IsNumber U x → IsNumber U y →
    IsNumber U (S.func FoundationBridge.FunctionSymbol.add ![x, y])
  mul : ∀ x y, IsNumber U x → IsNumber U y →
    IsNumber U (S.func FoundationBridge.FunctionSymbol.mul ![x, y])
  exp2 : ∀ x, IsNumber U x → IsNumber U (S.func FoundationBridge.FunctionSymbol.exp2 ![x])

theorem sortLaws_of_models [Nonempty U] (h : U↓[language] ⊧* sortTheory) :
    SortLaws U := by
  have hax (a : SortAxiom) : U↓[language] ⊧ sortAxiom a :=
    h.models_set ⟨a, rfl⟩
  constructor
  · simpa [models_iff, Semiformula.Realize, sortAxiom, numberAtom, IsNumber, Semiformula.eval_all] using hax .zero
  · simpa [models_iff, Semiformula.Realize, sortAxiom, numberAtom, IsNumber, Semiformula.eval_all] using hax .one
  · simpa [models_iff, Semiformula.Realize, sortAxiom, numberAtom, IsNumber] using hax .add
  · simpa [models_iff, Semiformula.Realize, sortAxiom, numberAtom, IsNumber] using hax .mul
  · simpa [models_iff, Semiformula.Realize, sortAxiom, numberAtom, IsNumber] using hax .exp2

def rawArithmetic (h : SortLaws U) : RawArithmetic (NumberDomain U) where
  zero := ⟨S.func FoundationBridge.FunctionSymbol.zero ![], h.zero⟩
  one := ⟨S.func FoundationBridge.FunctionSymbol.one ![], h.one⟩
  add x y := ⟨S.func FoundationBridge.FunctionSymbol.add ![x.val, y.val], h.add _ _ x.property y.property⟩
  mul x y := ⟨S.func FoundationBridge.FunctionSymbol.mul ![x.val, y.val], h.mul _ _ x.property y.property⟩
  exp2 x := ⟨S.func FoundationBridge.FunctionSymbol.exp2 ![x.val], h.exp2 _ x.property⟩
  le x y := S.rel RelationSymbol.le ![x.val, y.val]

def extendPositions {m n : ℕ} (η : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.snoc (Fin.succ ∘ η) 0

def translateTerm {m n : ℕ} (η : Fin m → Fin n) : L2Term m → ClosedSemiterm language n
  | .var i => .bvar (η i)
  | .zero => .func FoundationBridge.FunctionSymbol.zero ![]
  | .one => .func FoundationBridge.FunctionSymbol.one ![]
  | .add t s => .func FoundationBridge.FunctionSymbol.add ![translateTerm η t, translateTerm η s]
  | .mul t s => .func FoundationBridge.FunctionSymbol.mul ![translateTerm η t, translateTerm η s]
  | .exp2 t => .func FoundationBridge.FunctionSymbol.exp2 ![translateTerm η t]

def translateArith {m k n : ℕ} (φ : L2Formula m k)
    (η : Fin m → Fin n) (σ : Fin k → Fin n) : Semisentence language n :=
  match φ with
  | .falsum => .falsum
  | .eq t s => .rel RelationSymbol.equal ![translateTerm η t, translateTerm η s]
  | .le t s => .rel RelationSymbol.le ![translateTerm η t, translateTerm η s]
  | .mem i t => .rel RelationSymbol.member ![translateTerm η t, .bvar (σ i)]
  | .imp φ ψ => translateArith φ η σ 🡒 translateArith ψ η σ
  | .all φ => .all (numberAtom (.bvar 0) 🡒
      translateArith φ (extendPositions η) (Fin.succ ∘ σ))

def translate {m k n : ℕ} (φ : SecondOrderProof.Formula m k)
    (η : Fin m → Fin n) (σ : Fin k → Fin n) : Semisentence language n :=
  match φ with
  | .arith φ => translateArith φ η σ
  | .imp φ ψ => translate φ η σ 🡒 translate ψ η σ
  | .allNumber φ => .all (numberAtom (.bvar 0) 🡒
      translate φ (extendPositions η) (Fin.succ ∘ σ))
  | .allSet φ => .all (setAtom (.bvar 0) 🡒
      translate φ (Fin.succ ∘ η) (extendPositions σ))

def translateSentence (φ : SecondOrderProof.Formula 0 0) : Sentence language :=
  translate φ Fin.elim0 Fin.elim0

end Pigeonhole_Principle.HenkinBridge
