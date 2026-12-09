module

public import Pigeonhole_Principle.RowRefinement
public import Pigeonhole_Principle.RandomCaptureNonpositivity

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def randomBase (hI0 : ModelsISigma 0 M ∅) (B scale : M) (hB : 0 < B) :
    PackedShape M where
  depth := 1
  I := fun _ => B
  N := fun _ => B
  S := fun _ => scale
  E := fun _ _ => Classical.choose (exists_fullMask hI0 B)
  root := 0
  size := B
  size_pos := hB
  bounded := by
    rintro X ⟨n, V, hV, ht⟩
    exact ⟨n, V, hV, ht.1, ht.2.1, fun i hi hv =>
      ⟨(ht.2.2 i hi hv).1, (ht.2.2 i hi hv).2, hi⟩⟩

structure Projection (source target : PackedShape M) where
  map : M → M
  definable : Delta0Function (fun v : Fin 1 → M => map (v 0))
  bounded : ∀ x, x < source.size → map x < target.size
  onto : ∀ y, y < target.size → ∃ x < source.size, map x = y
  pull : ∀ X : Set M, target.Pos X →
    source.Pos {x | x < source.size ∧ map x ∈ X}

noncomputable def randomProjection (hI0 : ModelsISigma 0 M ∅) (B D scale : M)
    (hB : 0 < B) (hD : 0 < D) :
    Projection (randomBase hI0 (D*B) scale (mul_pos hD hB)) (randomBase hI0 B scale hB) where
  map x := divM x D
  definable := Delta0Function.quotient hI0 (.var 0) (.const D)
  bounded := fun _ hx => BinaryString.divM_lt_of_lt_mul hI0 hD hx
  onto := by
    intro y hy
    change y < B at hy
    exact ⟨0+D*y, radix_child_lt hD hy, (radix_child_decode hD).1⟩
  pull := by
    intro X hp
    change PositiveTree 1 _ _ _ _ 0 X at hp
    change PositiveTree 1 _ _ _ _ 0 _
    obtain ⟨n, V, _, ht⟩ := hp
    obtain ⟨C, _, _, hC⟩ := exists_fullMask hI0 D
    obtain ⟨R, hR, card, bits⟩ := exists_radix_product_mask hI0 D C B (V 0 0)
    refine ⟨fun _ => n 0, fun _ _ => R, fun _ => .const R, hR, ?_, ?_⟩
    · change D*B ≤ scale^(n 0) * cardMask (D*B) R
      rw [card, hC, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ht.2.1 zero_le
    · intro i hi hv
      obtain ⟨u, hu, _, x, hx, hxV, he⟩ := (bits i hi).mp hv
      have hdiv : divM i D = x := he ▸ (radix_child_decode hu).1
      exact ⟨(Classical.choose_spec (exists_fullMask hI0 (D*B))).2.1 i hi, hi,
        hdiv ▸ (ht.2.2 x hx hxV).2⟩

noncomputable def Projection.append {U T : PackedShape M} (P : Projection U T)
    (hI0 : ModelsISigma 0 M ∅) (N S : M) (hN : 0 < N) :
    Projection (U.append hI0 N S hN) (T.append hI0 N S hN) where
  map z := P.map (modM z U.size)+T.size * divM z U.size
  definable := (P.definable.comp (fun _ => fun v : Fin 1 → M => modM (v 0) U.size)
    (fun _ => Thinning.delta0_remainder hI0 (.var 0) (.const _))).add
    ((Delta0Function.const T.size).mul (.quotient hI0 (.var 0) (.const U.size)))
  bounded := fun z hz => radix_child_lt (P.bounded _ (modM_lt hI0 U.size_pos))
    (BinaryString.divM_lt_of_lt_mul hI0 U.size_pos hz)
  onto := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := P.onto (modM y T.size) (modM_lt hI0 T.size_pos)
    let g := divM y T.size
    have hg : g < N := BinaryString.divM_lt_of_lt_mul hI0 T.size_pos hy
    refine ⟨x+U.size*g, radix_child_lt hx hg, ?_⟩
    rw [(radix_child_decode hx).1, (radix_child_decode hx).2, hxy, add_comm]
    exact mul_divM_add_modM hI0 T.size_pos
  pull := by
    intro X hp
    obtain ⟨n, V, hV, ht⟩ := hp
    change Fin (T.depth+1) → M → M at V
    change Fin (T.depth+1) → ℕ at n
    let W := V (Fin.last T.depth)
    let m := n (Fin.last T.depth)
    let E := radixFibers hI0 T.size N T.size_pos
    let Good : Set M := {x | W x < exp2 (T.size*N) ∧ N ≤ S^m * cardMask (T.size*N) (W x) ∧
      ∀ z < T.size*N, bitM (W x) z = 1 → bitM (E.mask x) z = 1 ∧ z ∈ X}
    have parent : T.Pos Good := by
      refine ⟨Fin.init n, Fin.init V, fun j => hV j.castSucc, ?_⟩
      apply MassTree.splitLast (W := W) (m := m)
      simpa only [W, m, Fin.snoc_init_self, PackedShape.append, E] using ht
    obtain ⟨F, hF, bits, card⟩ := unpackChildMasks hI0 T.size N T.size_pos W (hV _)
    have hFP : Delta0Function (fun v : Fin 1 → M => F (P.map (v 0))) :=
      hF.comp (fun _ => fun v : Fin 1 → M => P.map (v 0)) (fun _ => P.definable)
    obtain ⟨Q, hQ, hQb, hQc, hQs⟩ :=
      exists_radix_subfiber_masks hI0 U.size N U.size_pos (fun x => F (P.map x)) hFP
    refine (P.pull Good parent).snoc hQ (m := m) ?_
    intro x hx
    obtain ⟨hx, good⟩ := hx
    have oldBound := P.bounded x hx
    have fib (z : M) (hz : z < T.size*N) (hw : bitM (W (P.map x)) z = 1) :
        modM z T.size = P.map x :=
      ((E.bits (P.map x) z hz).mp (good.2.2 z hz hw).1).trans (modM_of_lt oldBound)
    refine ⟨hQb x, ?_, ?_⟩
    · rw [hQc, card _ oldBound fib]
      exact good.2.1
    · intro z hz hQz
      obtain ⟨edge, included⟩ := (hQs x z hz).mp hQz
      have hmod := edge.trans (modM_of_lt hx)
      have hg := BinaryString.divM_lt_of_lt_mul hI0 U.size_pos hz
      refine ⟨((radixFibers hI0 U.size N U.size_pos).bits x z hz).mpr edge, hz, ?_⟩
      rw [hmod]
      exact (good.2.2 _ (radix_child_lt oldBound hg) ((bits (P.map x) _ hg).mp included)).2

noncomputable def Projection.comp {R U T : PackedShape M}
    (Q : Projection R U) (P : Projection U T) : Projection R T where
  map := P.map ∘ Q.map
  definable := P.definable.comp (fun _ => fun v : Fin 1 → M => Q.map (v 0)) (fun _ => Q.definable)
  bounded := fun x hx => P.bounded _ (Q.bounded x hx)
  onto := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := P.onto z hz
    obtain ⟨x, hx, hxy⟩ := Q.onto y hy
    exact ⟨x, hx, (congrArg P.map hxy).trans hyz⟩
  pull := fun X hp => (Q.pull _ (P.pull X hp)).mono (fun _ hx => ⟨hx.1, hx.2.2⟩)

noncomputable def dropLast (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N S : M) (hN : 0 < N) : Projection (T.append hI0 N S hN) T where
  map z := modM z T.size
  definable := Thinning.delta0_remainder hI0 (.var 0) (.const _)
  bounded := fun _ _ => modM_lt hI0 T.size_pos
  onto := by
    intro y hy
    refine ⟨y, ?_, modM_of_lt hy⟩
    change y < T.size*N
    simpa only [mul_zero, add_zero] using radix_child_lt hy hN
  pull := by
    intro X hp
    let E := radixFibers hI0 T.size N T.size_pos
    apply (T.bounded X hp).snoc E.definable (m := 0)
    intro x hx
    refine ⟨E.bound x, by simp only [pow_zero, one_mul, E.card, le_rfl], ?_⟩
    intro z hz hv
    exact ⟨hv, hz, (((E.bits x z hz).mp hv).trans (modM_of_lt hx.2)) ▸ hx.1⟩

noncomputable def Projection.tables {U T : PackedShape M} (P : Projection U T)
    (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M) :
    (t : ℕ) → Projection (U.tableStack hI0 K t) (T.tableStack hI0 K t)
  | 0 => P
  | t+1 => (P.tables hI0 K t).append hI0 _ _ (exp2_pos _)

noncomputable def initialAt (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M) :
    ℕ → M → M
  | 0, z => z
  | t+1, z => initialAt base hI0 K t (modM z (base.tableStack hI0 K t).size)

theorem initialAt_bounded (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M)
    (t : ℕ) {z : M} (hz : z < (base.tableStack hI0 K t).size) :
    base.initialAt hI0 K t z < base.size := by
  induction t generalizing z with
  | zero => exact hz
  | succ t ih => exact ih (modM_lt hI0 (base.tableStack hI0 K t).size_pos)

theorem initialAt_definable (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M)
    (t : ℕ) : Delta0Function (fun v : Fin 1 → M => base.initialAt hI0 K t (v 0)) := by
  induction t with
  | zero => exact .var 0
  | succ t ih =>
    exact ih.comp (fun _ => fun v : Fin 1 → M => modM (v 0) (base.tableStack hI0 K t).size)
      (fun _ => Thinning.delta0_remainder hI0 (.var 0) (.const _))

theorem Projection.tables_tableAt {U T : PackedShape M} (P : Projection U T)
    (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M) (t j : ℕ) (z : M) :
    T.tableAt hI0 K t j ((P.tables hI0 K t).map z) = U.tableAt hI0 K t j z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    let q := P.tables hI0 K t
    let B := (U.tableStack hI0 K t).size
    let C := (T.tableStack hI0 K t).size
    have hb := q.bounded _ (modM_lt (a := z) hI0 (U.tableStack hI0 K t).size_pos)
    have hd := radix_child_decode (g := divM z B) hb
    change T.tableAt hI0 K (t+1) j (q.map (modM z B) + C * divM z B) = _
    by_cases hj : j = t
    · simpa only [tableAt, ite_eq_left hj] using hd.1
    · simp only [tableAt, ite_eq_right hj]
      exact (congrArg (T.tableAt hI0 K t j) hd.2).trans (ih _)

theorem Projection.tables_initialAt {U T : PackedShape M} (P : Projection U T)
    (hI0 : ModelsISigma 0 M ∅) (K : ℕ → M) (t : ℕ) (z : M) :
    T.initialAt hI0 K t ((P.tables hI0 K t).map z) = P.map (U.initialAt hI0 K t z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    let q := P.tables hI0 K t
    let B := (U.tableStack hI0 K t).size
    have hb := q.bounded _ (modM_lt (a := z) hI0 (U.tableStack hI0 K t).size_pos)
    have hd := radix_child_decode (g := divM z B) hb
    exact (congrArg (T.initialAt hI0 K t) hd.2).trans (ih _)

theorem positive_initial (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) (t : ℕ) (X : Set M)
    (hp : (base.tableStack hI0 K t).Pos {z | base.initialAt hI0 K t z ∈ X}) :
    base.Pos X := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    apply ih
    let U := base.tableStack hI0 K t
    let N := exp2 (K t*(exp2 (K t))^4)
    let R := radixFibers hI0 U.size N U.size_pos
    have parent : U.Pos {x | base.initialAt hI0 K t (modM x U.size) ∈ X} := by
      apply PositiveTree.eraseLast hI0 (exp2_pos _) (F := R.mask) (h := hp)
      intro x z hz hE hm
      change base.initialAt hI0 K t (modM z U.size) ∈ X at hm
      change base.initialAt hI0 K t (modM x U.size) ∈ X
      rwa [← (R.bits x z hz).mp hE]
    exact (U.bounded _ parent).mono (fun x hx => (modM_of_lt hx.2) ▸ hx.1)

def blockLength (L : ℕ → M) : ℕ → M
  | 0 => 0
  | t+1 => blockLength L t + L t

noncomputable def blockWidth (L : ℕ → M) : ℕ → M
  | 0 => 1
  | t+1 => exp2 (L t) * blockWidth L t

theorem blockWidth_eq (L : ℕ → M) (t : ℕ) : blockWidth L t = exp2 (blockLength L t) := by
  induction t with
  | zero => exact exp2_zero.symm
  | succ t ih => simp only [blockWidth, blockLength, ih, exp2_add, mul_comm]

theorem blockWidth_pos (L : ℕ → M) (t : ℕ) : 0 < blockWidth L t := by
  rw [blockWidth_eq]; exact exp2_pos _

noncomputable def forest (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M) (t : ℕ) :
    PackedShape M := (randomBase hI0 (blockWidth L t) scale (blockWidth_pos L t)).tableStack hI0 K t

noncomputable def forget (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M) (t : ℕ) :
    Projection (forest hI0 scale K L (t+1)) (forest hI0 scale K L t) :=
  (dropLast _ hI0 _ _ (exp2_pos _)).comp
    ((randomProjection hI0 (blockWidth L t) (exp2 (L t)) scale (blockWidth_pos L t)
      (exp2_pos _)).tables hI0 K t)

noncomputable def randomValue (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) : M → M :=
  (randomBase hI0 (blockWidth L t) scale (blockWidth_pos L t)).initialAt hI0 K t

noncomputable def randomString (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) (z : M) := BinaryString.mk (blockLength L t) (randomValue hI0 scale K L t z)

noncomputable def tableValue (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t j : ℕ) : M → M :=
  (randomBase hI0 (blockWidth L t) scale (blockWidth_pos L t)).tableAt hI0 K t j

theorem tableValue_definable (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t j : ℕ) : Delta0Function (fun v : Fin 1 → M => tableValue hI0 scale K L t j (v 0)) :=
  tableAt_definable _ hI0 K t j

theorem randomValue_definable (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) : Delta0Function (fun v : Fin 1 → M => randomValue hI0 scale K L t (v 0)) :=
  initialAt_definable _ hI0 K t

theorem randomString_definable (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) : Delta0Function (fun v : Fin 1 → M => randomString hI0 scale K L t (v 0)) :=
  .pair hI0 (.const _) (randomValue_definable hI0 scale K L t)

theorem randomValue_bounded (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) {x : M} (hx : x < (forest hI0 scale K L t).size) :
    randomValue hI0 scale K L t x < exp2 (blockLength L t) := by
  rw [← blockWidth_eq]
  exact initialAt_bounded _ _ _ _ hx

theorem randomString_valid (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) {x : M} (hx : x < (forest hI0 scale K L t).size) :
    BinaryString.Valid (randomString hI0 scale K L t x) :=
  BinaryString.valid_mk hI0 (randomValue_bounded hI0 scale K L t hx)

theorem forget_tableValue (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t j : ℕ) (hjt : j < t) (x : M) :
    tableValue hI0 scale K L t j ((forget hI0 scale K L t).map x) =
      tableValue hI0 scale K L (t+1) j x := by
  let p := randomProjection hI0 (blockWidth L t) (exp2 (L t)) scale
    (blockWidth_pos L t) (exp2_pos _)
  have h := p.tables_tableAt hI0 K t j
  simpa only [tableValue, tableAt, ite_eq_right (Nat.ne_of_lt hjt), forget, Projection.comp, Function.comp_apply, dropLast, p, blockWidth] using
    h (modM x _)

theorem forget_randomValue (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) (x : M) :
    randomValue hI0 scale K L t ((forget hI0 scale K L t).map x) =
      divM (randomValue hI0 scale K L (t+1) x) (exp2 (L t)) :=
  (randomProjection hI0 (blockWidth L t) (exp2 (L t)) scale (blockWidth_pos L t)
      (exp2_pos _)).tables_initialAt hI0 K t _

theorem forget_prefix (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) {x : M} (hx : x < (forest hI0 scale K L (t+1)).size) :
    BinaryString.Prefix (randomString hI0 scale K L t ((forget hI0 scale K L t).map x))
      (randomString hI0 scale K L (t+1) x) := by
  apply (BinaryString.prefix_iff_restrict hI0).mpr
  have hl : blockLength L t ≤ blockLength L (t+1) := le_self_add
  have hs : subM (blockLength L (t+1)) (blockLength L t) = L t := (subM_eq_iff hl).mpr rfl
  refine ⟨randomString_valid hI0 scale K L _ hx, ?_, ?_⟩
  · simpa only [randomString, BinaryString.length_mk hI0] using hl
  · simp only [randomString, BinaryString.length_mk hI0, BinaryString.restrict,
      BinaryString.value_mk hI0, hs, forget_randomValue]

theorem not_positive_captured (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (c : M) (hc : ∀ n : ℕ, (n : M) < c)
    (K L : ℕ → M) (t : ℕ) (Q : M) :
    ¬ (forest hI0 (c+1) K L t).Pos {z | Certificate.Captured
      (Certificate.universalIndex.eval Fin.elim0) ∅ c Q (blockLength L t)
        (randomValue hI0 (c+1) K L t z)} := by
  intro hp
  let X : Set M := {v | Certificate.Captured (Certificate.universalIndex.eval Fin.elim0)
    ∅ c Q (blockLength L t) v}
  let base := randomBase hI0 (blockWidth L t) (c+1) (blockWidth_pos L t)
  have root : base.Pos X := positive_initial base hI0 K t X hp
  change PositiveTree 1 _ _ _ _ 0 X at root
  obtain ⟨n, V, _, ht⟩ := root
  obtain ⟨C, _, bits, small⟩ := Certificate.exists_universalCaptureMask_and_bound
    (oracleISigma_empty_of_firstOrder hI) c Q (blockLength L t)
  rw [← blockWidth_eq] at bits small
  have sub : MaskSubset (blockWidth L t) (V 0 0) C :=
    fun x hx hv => (bits x hx).mpr (ht.2.2 x hx hv).2
  apply not_polynomialMass_of_dyadic_bound hI0 hc (blockWidth_pos L t) small
  refine ⟨n 0, ht.2.1.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub.card_le hI0) zero_le

theorem capture_forget (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (t : ℕ) (e c Q : M) (Z : Set M) (x : M) (hx : x < (forest hI0 scale K L (t+1)).size)
    (h : Certificate.Captured e Z c Q (blockLength L t)
      (randomValue hI0 scale K L t ((forget hI0 scale K L t).map x))) :
    Certificate.Captured e Z c Q (blockLength L (t+1)) (randomValue hI0 scale K L (t+1) x) := by
  obtain ⟨s,w,hs,hw,hc⟩ := h
  exact ⟨s,w,hs.trans (forget_prefix hI0 scale K L t hx),hw,hc⟩

theorem exists_forest_capture_mask (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (scale c : M) (K L : ℕ → M) (t : ℕ) (Q : M) :
    ∃ A < exp2 (forest hI0 scale K L t).size,
      ∀ i < (forest hI0 scale K L t).size, bitM A i = 1 ↔
        Certificate.Captured (Certificate.universalIndex.eval Fin.elim0) ∅ c Q (blockLength L t)
          (randomValue hI0 scale K L t i) := by
  obtain ⟨C, _, bits, _⟩ := Certificate.exists_universalCaptureMask_and_bound
    (oracleISigma_empty_of_firstOrder hI) c Q (blockLength L t)
  have hp : Delta0Definable (fun v : Fin 1 → M =>
      bitM C (randomValue hI0 scale K L t (v 0)) = 1) :=
    (Delta0Function.bit hI0 (.const C) (randomValue_definable hI0 scale K L t)).eq (.const 1)
  obtain ⟨A, hA, hbits⟩ := hp.exists_bitmask hI0 (forest hI0 scale K L t).size
  exact ⟨A,hA,fun i hi => (hbits i hi).trans (bits _ (randomValue_bounded hI0 scale K L t hi))⟩

end Pigeonhole_Principle.RandomBlock.PackedShape
