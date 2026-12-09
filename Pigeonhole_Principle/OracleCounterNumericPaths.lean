module

public import Pigeonhole_Principle.OracleCounterParameterLoader
public import Pigeonhole_Principle.OracleCounterSyntax
public import Pigeonhole_Principle.CodedOraclePaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

def EncodedNumericStep (Z : Set M) (P : CodedProgram r M) (a b : M) : Prop :=
  ∃ c : NumericConfiguration r M, encodeNumeric c = a ∧ encodeNumeric (nextNumeric Z P c) = b

theorem encodedNumericStep_encode_iff (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : CodedProgram r M) (c d : NumericConfiguration r M) :
    EncodedNumericStep Z P (encodeNumeric c) (encodeNumeric d) ↔ d = nextNumeric Z P c := by
  constructor
  · rintro ⟨c', hc', hd⟩
    have he := encodeNumeric_injective hI0 hc'
    subst c'
    exact (encodeNumeric_injective hI0 hd).symm
  · intro hd
    exact ⟨c, rfl, congrArg encodeNumeric hd.symm⟩

noncomputable def shiftConfigurationCode (a e : M) : M :=
  mPair (shiftControl a (mUnpair1 e)) (mUnpair2 e)

@[simp] theorem shiftConfigurationCode_encode (hI0 : ModelsISigma 0 M ∅)
    (a : M) (c : NumericConfiguration r M) :
    shiftConfigurationCode a (encodeNumeric c) = encodeNumeric (shiftConfiguration a c) := by
  simp [shiftConfigurationCode, encodeNumeric, shiftConfiguration,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem shiftConfigurationCode_definable (hI0 : ModelsISigma 0 M ∅) (a : M) :
    Delta0Function (fun v : Fin (p + 1) → M ↦ shiftConfigurationCode a (v 0)) := by
  have hleft : Delta0Function (fun v : Fin (p + 1) → M ↦ mUnpair1 (v 0)) :=
    .unpairLeft hI0 (.var 0)
  have hright : Delta0Function (fun v : Fin (p + 1) → M ↦ mUnpair2 (v 0)) :=
    .unpairRight hI0 (.var 0)
  exact .pair hI0 (.ite (hleft.eq (.const 0)) (.const 0) ((Delta0Function.const a).add hleft)) hright

theorem encodedNumericStep_shift (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry x y : M) (h : EncodedNumericStep Z P x y) :
    EncodedNumericStep Z (prependLoader i a P entry)
      (shiftConfigurationCode a x) (shiftConfigurationCode a y) := by
  rcases h with ⟨c, rfl, rfl⟩
  rw [shiftConfigurationCode_encode hI0, shiftConfigurationCode_encode hI0]
  exact ⟨shiftConfiguration a c, rfl,
    congrArg encodeNumeric (nextNumeric_prependLoader_shift hI0 Z i a P entry c)⟩

theorem path_prependLoader_body (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry K C N x y : M)
    (h : CodedOraclePath.IsPath (EncodedNumericStep Z P) K C N x y) :
    ∃ L D : M, CodedOraclePath.IsPath (EncodedNumericStep Z (prependLoader i a P entry))
      L D N (shiftConfigurationCode a x) (shiftConfigurationCode a y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  exact h.map hI (.of_delta0 ((shiftConfigurationCode_definable (p := 1) hI0 a).eq (.var 1)))
    (fun x y hxy ↦ encodedNumericStep_shift hI0 Z i a P entry x y hxy)

theorem encodeNumericRegisters_delta0 (hI0 : ModelsISigma 0 M ∅)
    (V : Fin r → (Fin p → M) → M) (hV : ∀ i, Delta0Function (V i)) :
    Delta0Function (fun w : Fin p → M ↦ encodeRegisters (fun i ↦ V i w)) := by
  induction r with
  | zero => exact .const 0
  | succ r ih =>
      exact .pair hI0 (hV 0) (ih (fun i ↦ V i.succ) (fun i ↦ hV i.succ))

theorem loaderConfigurationCode_definable (hI0 : ModelsISigma 0 M ∅)
    (i : Fin r) (a entry : M) (v : Fin r → M) :
    Delta0Function (fun w : Fin 2 → M ↦ encodeNumeric (loaderConfiguration i a entry v (w 0))) := by
  classical
  have hpc : Delta0Function (fun w : Fin 2 → M ↦
      if w 0 < a then w 0 + 1 else shiftControl a entry) :=
    .ite ((Delta0Function.var 0).lt (.const a))
      ((Delta0Function.var 0).add (.const 1)) (.const (shiftControl a entry))
  have hregs : Delta0Function (fun w : Fin 2 → M ↦
      encodeRegisters (Function.update v i (v i + w 0))) := by
    apply encodeNumericRegisters_delta0 hI0
    intro j
    by_cases hj : j = i
    · simpa only [hj, Function.update_self] using
        ((Delta0Function.const (v i)).add (Delta0Function.var 0) :
          Delta0Function (fun w : Fin 2 → M ↦ v i + w 0))
    · simpa only [Function.update_of_ne hj] using
        (Delta0Function.const (n := 2) (v j) : Delta0Function (fun _ : Fin 2 → M ↦ v j))
  exact .pair hI0 hpc hregs

theorem exists_loader_path (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry : M) (v : Fin r → M) :
    ∃ K C : M, CodedOraclePath.IsPath (EncodedNumericStep Z (prependLoader i a P entry))
      K C a (encodeNumeric ⟨loaderEntry a entry, v⟩)
      (encodeNumeric (shiftConfiguration a ⟨entry, Function.update v i (v i + a)⟩)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hgraph : OracleDelta0Definable Z (fun w : Fin 2 → M ↦
      encodeNumeric (loaderConfiguration i a entry v (w 0)) = w 1) :=
    .of_delta0 ((loaderConfigurationCode_definable hI0 i a entry v).eq (.var 1))
  obtain ⟨K, C, hp, _⟩ := CodedOraclePath.exists_path hI hgraph
    (EncodedNumericStep Z (prependLoader i a P entry)) a (by
      intro t ht
      exact ⟨loaderConfiguration i a entry v t, rfl,
        congrArg encodeNumeric (loaderConfiguration_step hI0 Z i a P entry v t ht)⟩)
  exact ⟨K, C, by simpa only [loaderConfiguration_start, loaderConfiguration_end] using hp⟩

theorem path_prependLoader (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry : M) (v : Fin r → M) (K C N y : M)
    (h : CodedOraclePath.IsPath (EncodedNumericStep Z P) K C N
      (encodeNumeric ⟨entry, Function.update v i (v i + a)⟩) y) :
    ∃ L D : M, CodedOraclePath.IsPath (EncodedNumericStep Z (prependLoader i a P entry))
      L D (a + N) (encodeNumeric ⟨loaderEntry a entry, v⟩) (shiftConfigurationCode a y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨L, D, hp⟩ := exists_loader_path hI i a P entry v
  obtain ⟨L', D', hb⟩ := path_prependLoader_body hI i a P entry K C N _ y h
  rw [shiftConfigurationCode_encode hI0] at hb
  obtain ⟨E, hE⟩ := hp.append hI0 hb
  exact ⟨L + L', E, hE⟩

end Pigeonhole_Principle.OracleCounter
