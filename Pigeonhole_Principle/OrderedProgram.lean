module

public import Pigeonhole_Principle.MachineSentences
public import Pigeonhole_Principle.OrderedOccurrence
public import Pigeonhole_Principle.FiniteSequenceSentence

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.OrderedMachine
open ExpArith SeparatorDiagonal GroundSearch.Ordered
universe u

def Enumerates {M : Type u} [ExpArith M] (r e : ℕ) (s : CodedList M) : Prop :=
  ∀ i x : M, OracleMultitape.Computes r (haltingOracle M) (e:M) i x ↔ At s i x

theorem Enumerates.trace_table {M : Type u} [ExpArith M] {r e : ℕ} {s : CodedList M}
    (h : Enumerates r e s) (hPA : ModelsFirstOrderPA M) :
    ∃ width code : M, code < exp2 (width*s.len) ∧ ∀ i < s.len,
      OracleMultitape.Halts r (haltingOracle M) (e:M) i (seqAt s.width s.data i) (seqAt width code i) := by
  let Z := haltingOracle M
  have hi : ModelsOracleISigma 1 M Z := haltingOracle_induction hPA 1
  let R := fun v : Fin 2 → M ↦ OracleMultitape.Halts r Z (e:M) (v 0)
    (seqAt s.width s.data (v 0)) (v 1)
  have hd : OracleDelta0Definable Z R :=
    (OracleMultitape.halts_definable hPA.isSigma0 r Z).comp
      ![fun _ ↦ (e:M),fun v ↦ v 0,fun v ↦ seqAt s.width s.data (v 0),fun v ↦ v 1] (by
        intro j; fin_cases j
        · exact .const _
        · exact .var 0
        · exact .seq hPA.isSigma0 (.const _) (.const _) (.var 0)
        · exact .var 1)
  have hh (i : M) (iS : i<s.len) : ∃ t, R ![i,t] := (h i _).mpr ⟨iS,rfl⟩
  have hs : OracleSigmaDefinable 1 Z R := .of_delta0 hd
  obtain ⟨b,hb⟩ := hs.uniformBound hi s.len hh
  obtain ⟨code,bound,spec⟩ := hd.exists_seq_code hi.zero b s.len (fun i iS ↦ by
    obtain ⟨w,hw,hR⟩ := hb i iS
    exact ⟨w,hw.trans (lt_exp2 _),hR⟩)
  exact ⟨b,code,bound,spec⟩

def SequenceProperty (r e : ℕ) (occ : FOFormula 1) : Prop :=
  ∀ (M : Type u) [ExpArith M], ModelsFirstOrderPA M →
    ∃ s : CodedList M, Enumerates r e s ∧ (∀ x, FOHolds occ ![x] ↔ s.Occurs x) ∧
      ∀ t : CodedList M, s.Prefix t → ∃ (N : Type u) (arith : ExpArith N), let _ := arith
        ∃ (_pa : ModelsFirstOrderPA N) (f : M → N), IsSigmaElementary 1 f ∧ InitialImage f ∧
          Enumerates r e (t.map f) ∧ ∀ x, FOHolds occ ![x] ↔ (t.map f).Occurs x

theorem machine_for_graph (φ occ : FOFormula 1) (hφ : φ.IsSigma 2)
    (H : OrderedSequenceProperty.{u} φ)
    (range : ∀ {M : Type u} [ExpArith M] (_hi : ModelsFirstOrderISigma 1 M) (x : M),
      FOHolds occ ![x] ↔ ∃ i, FOHolds φ ![mPair i x]) :
    ∃ r e : ℕ, SequenceProperty.{u} r e occ := by
  obtain ⟨r,C,compiled⟩ := compile.{u} φ hφ
  let e := standardIndex C
  have enumerates {M : Type u} [ExpArith M] (hM : ModelsFirstOrderPA M) {s : CodedList M}
      (g : ∀ i x, FOHolds φ ![mPair i x] ↔ At s i x) :
      Enumerates r e s ∧ ∀ x : M, FOHolds occ ![x] ↔ s.Occurs x := by
    have det (i x y : M) (hx : FOHolds φ ![mPair i x]) (hy : FOHolds φ ![mPair i y]) : x=y :=
      ((g i x).mp hx).2.symm.trans ((g i y).mp hy).2
    refine ⟨?_,fun x ↦ (range (hM.isSigma 1) x).trans (exists_congr (fun i ↦ g i x))⟩
    intro i x
    rw [show (e:M) = C.eval Fin.elim0 from standardIndex_cast _ hM.isSigma0]
    exact (compiled hM det i x).trans (g i x)
  refine ⟨r,e,?_⟩
  intro M _ hM
  obtain ⟨s,g,extend⟩ := H M hM
  refine ⟨s,(enumerates hM g).1,(enumerates hM g).2,?_⟩
  intro t ht
  obtain ⟨N,arith,hN⟩ := extend t ht
  let _ : ExpArith N := arith
  obtain ⟨pa,f,elem,initial,goal⟩ := hN
  exact ⟨N,arith,pa,f,elem,initial,enumerates pa goal⟩

theorem machine_for_graph_with_proof (φ occ : FOFormula 1) (hφ : φ.IsSigma 2)
    (H : OrderedSequenceProperty.{0} φ)
    (range : ∀ {M : Type} [ExpArith M] (_hi : ModelsFirstOrderISigma 1 M) (x : M),
      FOHolds occ ![x] ↔ ∃ i, FOHolds φ ![mPair i x]) :
    ∃ r e : ℕ, SequenceProperty.{0} r e occ ∧
      FoundationBridge.CalculusProvable paTheory (finiteSequenceSentence.{0} (computesFormula.{0} r e)) := by
  obtain ⟨r,e,pr⟩ := machine_for_graph φ occ hφ H range
  refine ⟨r,e,pr,proves_finiteSequence _ ?_⟩
  intro M _ hM
  obtain ⟨s,hs,_,_⟩ := pr M hM
  exact ⟨s,fun i x ↦ (holds_computesFormula hM.isSigma0 r e i x).trans (hs i x)⟩

/-- One halting-oracle program computes the entries of a sequence by index, and PA proves that
the sequence is finite. Every coded extension of the sequence in a model of PA is realized
in a Σ₁-elementary end extension. -/
theorem exists_universal_finite_sequence_program :
    ∃ (r e : ℕ) (occ : FOFormula 1), occ.IsSigma 2 ∧ UniversalSequenceProperty.{0} occ ∧
      SequenceProperty.{0} r e occ ∧
      FoundationBridge.CalculusProvable paTheory (finiteSequenceSentence.{0} (computesFormula.{0} r e)) := by
  obtain ⟨φ,hφ,H⟩ := exists_ordered_sequence.{0}
  obtain ⟨occ,hocc,hU,eqn⟩ := exists_occurrence_of_ordered φ hφ H
  obtain ⟨r,e,allM,proof⟩ := machine_for_graph_with_proof φ occ hφ H eqn
  exact ⟨r,e,occ,hocc,hU,allM,proof⟩

end Pigeonhole_Principle.UniversalSequence.OrderedMachine
