module

public import Pigeonhole_Principle.HalfTreeSyntax
public import Pigeonhole_Principle.HalfMeasureWeakPigeonhole
public import Pigeonhole_Principle.StrictTheoryBounds

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree SecondOrderProof

universe u
variable {M : Type u} [ExpArith M]

def copy {p n : ℕ} (φ : OracleFormula (p+1)) (f : Fin p → Fin n) : OracleFormula (n+1) :=
  φ.renameVars (Fin.snoc (Fin.castSucc ∘ f) (Fin.last n))

theorem holds_copy {p n : ℕ} (φ : OracleFormula (p+1)) (f : Fin p → Fin n)
    (v : Fin n → M) (x : M) (Z : Set M) :
    OracleHolds (copy φ f) (Fin.snoc v x) Z ↔ OracleHolds φ (Fin.snoc (v ∘ f) x) Z := by
  rw [OracleHolds,copy,L2Formula.holds_renameVars]
  have e : Fin.snoc v x ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last n) = Fin.snoc (v ∘ f) x := by
    ext j; cases j using Fin.lastCases <;> simp
  rw [e]

noncomputable def antecedent {n : ℕ} (a b : OracleFormula (n+1)) : OracleFormula n :=
  (a.iff b).all.and ((insertPred ![a] tree.{u} id Fin.elim0).and
    (insertPred ![a] positive.{u} id Fin.elim0))

noncomputable def consequent {n : ℕ} (a : OracleFormula (n+1)) : L2Formula n 2 :=
  let az := a.mapParams (fun _ ↦ (0 : Fin 2))
  let y : L2Formula (n+1) 2 := .mem 1 (.var (Fin.last n))
  insertPred ![az,y] path.{u} id Fin.elim0

noncomputable def instanceSentence {p q : ℕ} (φ : OracleFormula (p+1)) (ψ : OracleFormula (q+1)) :
    SecondOrderProof.Formula 0 0 :=
  let a := copy φ (Fin.castAdd q)
  let b := copy ψ (Fin.natAdd p)
  (.imp (.arith (antecedent.{u} a b)) (.exSet (.arith (consequent.{u} a))) :
    SecondOrderProof.Formula (p+q) 1).allNumbers.allSet

def sectionSet {p : ℕ} (φ : OracleFormula (p+1)) (v : Fin p → M) (Z : Set M) : Set M :=
  {x | OracleHolds φ (Fin.snoc v x) Z}

theorem ante_iff (h0 : ModelsISigma 0 M ∅) {n : ℕ} (a b : OracleFormula (n+1))
    (v : Fin n → M) (Z : Set M) :
    OracleHolds (antecedent.{u} a b) v Z ↔
    (∀ x, x ∈ sectionSet a v Z ↔ x ∈ sectionSet b v Z) ∧
      IsTree (fun x ↦ x ∈ sectionSet a v Z) ∧ HalfLevels (fun x ↦ x ∈ sectionSet a v Z) := by
  simp only [OracleHolds,antecedent,L2Formula.holds_and,L2Formula.holds_all,L2Formula.holds_iff,
    holds_insertPred,Function.comp_id]
  have env : v ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim ..
  rw [env,holds_tree h0,holds_positive h0]
  rfl

theorem cons_iff (h0 : ModelsISigma 0 M ∅) {n : ℕ} (a : OracleFormula (n+1))
    (v : Fin n → M) (Z Y : Set M) (am : Amenable Y) :
    (consequent.{u} a).Holds v ![Z,Y] ↔ IsPath (fun x ↦ x ∈ sectionSet a v Z) Y := by
  simp only [consequent,holds_insertPred,Function.comp_id]
  have env : v ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim ..
  rw [env]
  let D : Fin 2 → Set M := ![sectionSet a v Z,Y]
  have sets : (fun i ↦ {x : M | (![a.mapParams (fun _ : Fin 1 ↦ (0 : Fin 2)),
      L2Formula.mem 1 (.var (Fin.last n))] i).Holds (Fin.snoc v x) ![Z,Y]}) = D := by
    ext i x
    fin_cases i
    · change (a.mapParams _).Holds (Fin.snoc v x) ![Z,Y] ↔ OracleHolds a (Fin.snoc v x) Z
      rw [L2Formula.holds_mapParams]
      have h : ![Z,Y] ∘ (fun _ : Fin 1 ↦ (0 : Fin 2)) = ![Z] := by ext j; fin_cases j; rfl
      rw [h]
    · change ((Fin.snoc v x : Fin (n+1) → M) (Fin.last n) ∈ Y) ↔ x ∈ Y
      rw [Fin.snoc_last]
  rw [sets]
  exact holds_path h0 D am

def Statement {p q : ℕ} (φ : OracleFormula (p+1)) (ψ : OracleFormula (q+1)) (S : Set (Set M)) :=
  ∀ Z ∈ S, ∀ (a : Fin p → M) (b : Fin q → M),
    (∀ x, x ∈ sectionSet φ a Z ↔ x ∈ sectionSet ψ b Z) →
    IsTree (fun x ↦ x ∈ sectionSet φ a Z) → HalfLevels (fun x ↦ x ∈ sectionSet φ a Z) →
    ∃ Y ∈ S, IsPath (fun x ↦ x ∈ sectionSet φ a Z) Y

theorem holds_instance {p q : ℕ} (φ : OracleFormula (p+1)) (ψ : OracleFormula (q+1))
    {S : Set (Set M)} (rca : ModelsRCA0 M S) :
    (instanceSentence.{u} φ ψ).Holds Fin.elim0 Fin.elim0 S ↔ Statement φ ψ S := by
  have hi : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder (oracleISigma_of_rca0 rca (ModelsDelta1CA.empty_mem rca.1.2))
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hi.zero
  simp only [instanceSentence,Formula.holds_allSet,Formula.holds_allNumbers,Formula.holds_imp,
    Formula.holds_arith,Formula.holds_exSet]
  have form (Z : Set M) (x : Fin (p+q) → M) :
      sectionSet (copy φ (Fin.castAdd q)) x Z = sectionSet φ (x ∘ Fin.castAdd q) Z :=
    Set.ext fun y ↦ holds_copy ..
  have form' (Z : Set M) (x : Fin (p+q) → M) :
      sectionSet (copy ψ (Fin.natAdd p)) x Z = sectionSet ψ (x ∘ Fin.natAdd p) Z :=
    Set.ext fun y ↦ holds_copy ..
  have env (Z : Set M) : Fin.snoc (Fin.elim0 : Fin 0 → Set M) Z = ![Z] := by ext i; fin_cases i; rfl
  have env' (Z Y : Set M) : Fin.snoc ![Z] Y = ![Z,Y] := by ext i; fin_cases i <;> rfl
  simp only [env,env']
  constructor
  · intro hs Z hz a b eqv treeP pos
    let x := Fin.append a b
    have left : x ∘ Fin.castAdd q = a := by ext i; simp [x]
    have right : x ∘ Fin.natAdd p = b := by ext i; simp [x]
    have ant := (ante_iff h0 (copy φ (Fin.castAdd q)) (copy ψ (Fin.natAdd p)) x Z).mpr (by
      simpa only [form,form',left,right] using And.intro eqv (And.intro treeP pos))
    obtain ⟨Y,hy,hp⟩ := hs Z hz x ant
    refine ⟨Y,hy,?_⟩
    simpa only [form,left] using (cons_iff h0 _ x Z Y (amenable_of_rca0 rca hy)).mp hp
  · intro hs Z hz x h
    obtain ⟨eqv,treeP,pos⟩ := (ante_iff h0 _ _ x Z).mp h
    simp only [form,form'] at eqv treeP pos
    obtain ⟨Y,hy,hp⟩ := hs Z hz _ _ eqv treeP pos
    exact ⟨Y,hy,(cons_iff h0 _ x Z Y (amenable_of_rca0 rca hy)).mpr (by rwa [form])⟩

end Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax
