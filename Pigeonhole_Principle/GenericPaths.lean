module

public import Pigeonhole_Principle.ForceConditions
public import Pigeonhole_Principle.PathForcingTrees

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
universe u
variable {M : Type u} [ExpArith M] {Z : Set M}

namespace ForceCondition

noncomputable def stem (c : ForceCondition Z) := BinaryString.mk c.l c.x

theorem strength_trans {c b a : ForceCondition Z} (h : c.Stronger b) (h' : b.Stronger a) :
    c.Stronger a := ⟨h'.1.trans h.1,fun t ht ↦ h'.2 t (h.2 t ht)⟩

theorem stem_mem (c : ForceCondition Z) (hi : ModelsOracleISigma 1 M Z) : c.T c.stem := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  apply dense_mem h0 _ c.valid c.dense
  intro L
  have s : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ c.T (BinaryString.mk L (v 0))) :=
    c.definable.comp ![fun w ↦ BinaryString.mk L (w 0)] (by intro j; fin_cases j; exact .pair h0 (.const L) (.var 0))
  exact s.exists_bitmask hi (exp2 L)

def MetBy (c : ForceCondition Z) (Y : Set M) := IsPath c.T Y ∧ PrefixSet c.stem Y

theorem exists_generic_path [Countable M] (hi : ModelsOracleISigma 1 M Z)
    (c : ForceCondition Z) (D : ℕ → ForceCondition Z → Prop)
    (next : ∀ i a (r : M), ∃ b : ForceCondition Z, b.Stronger a ∧ r < b.l ∧ D i b) :
    ∃ Y : Set M, c.MetBy Y ∧ ∀ i, ∃ b : ForceCondition Z, b.MetBy Y ∧ D i b := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  obtain ⟨enum,onto⟩ := exists_surjective_nat M
  let a : ℕ → ForceCondition Z := Nat.rec c (fun i old ↦ (next i old (enum i)).choose)
  have step (i : ℕ) : (a (i+1)).Stronger (a i) ∧ enum i < (a (i+1)).l ∧ D i (a (i+1)) :=
    (next i (a i) (enum i)).choose_spec
  let seq := fun i ↦ (a i).stem
  have val (i : ℕ) : Valid (seq i) := valid_mk h0 (a i).valid
  have ext (i : ℕ) : Prefix (seq i) (seq (i+1)) := (step i).1.1
  have cof (b : M) : ∃ n, b < length (seq n) := by
    obtain ⟨i,rfl⟩ := onto b
    exact ⟨i+1,by simpa only [seq,stem,length_mk h0] using (step i).2.1⟩
  let Y := coherentUnion seq
  have am : Amenable Y := amenable_coherentUnion h0 val ext cof
  have trees {i j : ℕ} (hij : i ≤ j) (s : M) : (a j).T s → (a i).T s := by
    induction j, hij using Nat.le_induction with
    | base => exact id
    | succ j _ ih => exact fun hs ↦ ih ((step j).1.2 s hs)
  have allMeet (i : ℕ) : (a i).MetBy Y := by
    refine ⟨⟨am,fun s ps ↦ ?_⟩,prefixSet_coherentUnion val ext i⟩
    obtain ⟨n,hn⟩ := cof (length s)
    let j := max i n
    have ms : (a i).T (seq j) := trees (le_max_left ..) _ ((a j).stem_mem hi)
    apply ((a i).tree _ ms).2
    have psn : Prefix s (seq n) := (ps.comparable h0 (prefixSet_coherentUnion val ext n)).resolve_right
      (fun h ↦ (not_le_of_gt hn) h.2.2.1)
    have path {k m : ℕ} (km : k ≤ m) : Prefix (seq k) (seq m) := by
      induction m, km using Nat.le_induction with
      | base => exact prefix_refl (val _)
      | succ l _ ih => exact ih.trans (ext l)
    exact psn.trans (path (le_max_right ..))
  exact ⟨Y,allMeet 0,fun i ↦ ⟨a (i+1),allMeet (i+1),(step i).2.2⟩⟩

end ForceCondition
end Pigeonhole_Principle.HalfMeasureTrees
