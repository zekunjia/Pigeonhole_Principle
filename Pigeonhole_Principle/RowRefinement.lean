module

public import Pigeonhole_Principle.RandomLastTableRefinement
public import Pigeonhole_Principle.RandomBlockPackageRows

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem MassTree.splitLast {d : ℕ} {I N S : Fin d → M} {E V : Fin d → M → M}
    {n : Fin d → ℕ} {root J L A : M} {F W : M → M} {m : ℕ} {X : Set M}
    (h : MassTree (d+1) (Fin.snoc I J) (Fin.snoc N L) (Fin.snoc S A)
      (Fin.snoc E F) (Fin.snoc V W) (Fin.snoc n m) root X) :
    MassTree d I N S E V n root {x | W x < exp2 J ∧ L ≤ A^m * cardMask J (W x) ∧
      ∀ z < J, bitM (W x) z = 1 → bitM (F x) z = 1 ∧ z ∈ X} := by
  induction d generalizing root with
  | zero => exact h
  | succ d ih =>
    refine ⟨h.1, h.2.1, fun i hi hVi => ⟨(h.2.2 i hi hVi).1, ?_⟩⟩
    apply ih
    simpa only [tail_snoc_vector] using (h.2.2 i hi hVi).2

structure PackedShape (M : Type*) [ExpArith M] where
  depth : ℕ
  I : Fin depth → M
  N : Fin depth → M
  S : Fin depth → M
  E : Fin depth → M → M
  root : M
  size : M
  size_pos : 0 < size
  bounded : ∀ X : Set M, PositiveTree depth I N S E root X →
    PositiveTree depth I N S E root {x | x ∈ X ∧ x < size}

namespace PackedShape

abbrev Pos (T : PackedShape M) (X : Set M) : Prop :=
  PositiveTree T.depth T.I T.N T.S T.E T.root X

noncomputable def append (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (N A : M) (hN : 0 < N) : PackedShape M where
  depth := T.depth+1
  I := Fin.snoc T.I (T.size*N)
  N := Fin.snoc T.N N
  S := Fin.snoc T.S A
  E := Fin.snoc T.E (radixFibers hI0 T.size N T.size_pos).mask
  root := T.root
  size := T.size*N
  size_pos := mul_pos T.size_pos hN
  bounded := by
    intro X h
    obtain ⟨n, V, hV, ht⟩ := h
    let W := V (Fin.last T.depth)
    let m := n (Fin.last T.depth)
    have hs := MassTree.splitLast (d := T.depth) (V := Fin.init V) (n := Fin.init n)
      (W := W) (m := m) (by simpa only [W, m, Fin.snoc_init_self] using ht)
    refine ⟨n, V, hV, ?_⟩
    rw [← Fin.snoc_init_self V, ← Fin.snoc_init_self n]
    apply hs.snoc
    intro x hx
    exact ⟨hx.1, hx.2.1, fun z hz hz' =>
      ⟨(hx.2.2 z hz hz').1, (hx.2.2 z hz hz').2, hz⟩⟩

def Matches (T : PackedShape M) (K : M) (row : M → M) : Prop :=
  ∀ X : Set M, T.Pos X → ∀ f : M → M,
    Delta0Function (fun v : Fin 1 → M => f (v 0)) → (∀ z, f z < exp2 K) →
    ∃ r < (exp2 K)^4, T.Pos {z | z ∈ X ∧ seqAt K (row z) r = f z}

theorem unpackChildMasks (hI0 : ModelsISigma 0 M ∅) (B A : M)
    (hB : 0 < B) (W : M → M) (hW : Delta0Function (fun v : Fin 1 → M => W (v 0))) :
    ∃ F : M → M, Delta0Function (fun v : Fin 1 → M => F (v 0)) ∧
      (∀ x g, g < A → (bitM (F x) g = 1 ↔ bitM (W x) (x + B*g) = 1)) ∧
      ∀ x, x < B →
        (∀ z < B*A, bitM (W x) z = 1 → modM z B = x) →
        cardMask A (F x) = cardMask (B*A) (W x) := by
  have hp : Delta0Definable (fun v : Fin 2 → M =>
      bitM (W (v 0)) (v 0+B*(v 1)) = 1) :=
    (Delta0Function.bit hI0 (hW.onVar 0)
      ((Delta0Function.var 0).add ((Delta0Function.const B).mul (.var 1)))).eq (.const 1)
  obtain ⟨C, hC, _, hCs⟩ := hp.exists_bitmask_function hI0 A
  let F (x : M) := C ![x]
  have hF : Delta0Function (fun v : Fin 1 → M => F (v 0)) :=
    hC.congr (fun v => congrArg C (by ext i; fin_cases i; rfl))
  have bits (x g : M) (hg : g < A) :
      bitM (F x) g = 1 ↔ bitM (W x) (x+B*g) = 1 := hCs ![x] g hg
  obtain ⟨U, _, _, card, liftBits⟩ := exists_radix_subfiber_masks hI0 B A hB F hF
  refine ⟨F, hF, bits, ?_⟩
  intro x hx fiber
  rw [← card x]
  apply cardMask_congr_of_one_iff hI0
  intro z hz
  rw [liftBits x z hz, modM_of_lt hx, bits x _ (BinaryString.divM_lt_of_lt_mul hI0 hB hz)]
  have decode (hmod : modM z B = x) : x+B*divM z B = z := by
    rw [← hmod, add_comm]
    exact mul_divM_add_modM hI0 hB
  constructor
  · rintro ⟨hmod, hw⟩
    rwa [decode hmod] at hw
  · intro hw
    have hmod := fiber z hz hw
    exact ⟨hmod, by rw [decode hmod]; exact hw⟩

theorem matches_new_table (T : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : M) (hy : ∀ n : ℕ, (n : M) < exp2 K) (hS : ∀ j, 2 ≤ T.S j) :
    let A := exp2 (K * (exp2 K)^4)
    (T.append hI0 A ((exp2 K)^4) (exp2_pos _)).Matches K (fun z => divM z T.size) := by
  let y := exp2 K
  let A := exp2 (K * y^4)
  let B := T.size
  let E := radixFibers hI0 B A T.size_pos
  change (T.append hI0 A (y^4) (exp2_pos _)).Matches K (fun z => divM z B)
  intro X hp f hf hfb
  obtain ⟨n, V, hV, ht⟩ := hp
  change Fin (T.depth+1) → M → M at V
  change Fin (T.depth+1) → ℕ at n
  let W := V (Fin.last T.depth)
  let m := n (Fin.last T.depth)
  let Good : Set M := {x | W x < exp2 (B*A) ∧ A ≤ (y^4)^m * cardMask (B*A) (W x) ∧
    ∀ z < B*A, bitM (W x) z = 1 → bitM (E.mask x) z = 1 ∧ z ∈ X}
  have parent : T.Pos Good := by
    refine ⟨Fin.init n, Fin.init V, fun j => hV j.castSucc, ?_⟩
    apply MassTree.splitLast (W := W) (m := m)
    simpa only [W, m, Fin.snoc_init_self, append, B, A, E, y] using ht
  have hb := T.bounded Good parent
  obtain ⟨F, hF, bits, card⟩ := unpackChildMasks hI0 B A T.size_pos W (hV _)
  let target (v : Fin 2 → M) := f (v 0+B*(v 1))
  have targetDef : Delta0Function target := hf.comp (fun _ => fun v : Fin 2 → M => v 0+B*(v 1))
    (fun _ => (Delta0Function.var 0).add ((Delta0Function.const B).mul (.var 1)))
  obtain ⟨r, hr, keep⟩ := exists_positive_last_table_matching hI0 T.size_pos hS hb
    (fun _ hx => hx.2) K m F target hy hF targetDef (fun _ _ _ _ => hfb _) (by
      intro x hx
      have fib (z : M) (hz : z < B*A) (hw : bitM (W x) z = 1) : modM z B = x :=
        ((E.bits x z hz).mp (hx.1.2.2 z hz hw).1).trans (modM_of_lt hx.2)
      rw [card x hx.2 fib]
      exact hx.1.2.1)
  refine ⟨r, hr, keep.mono ?_⟩
  intro z hz
  obtain ⟨hz, hx, hg, he⟩ := hz
  let x := modM z B
  let g := divM z B
  have hd : x+B*g = z := (add_comm _ _).trans (mul_divM_add_modM hI0 T.size_pos)
  have hg' := (bits x g (BinaryString.divM_lt_of_lt_mul hI0 T.size_pos hz)).mp hg
  rw [hd] at hg'
  exact ⟨(hx.1.2.2 z hz hg').2, he.trans (congrArg f hd)⟩

theorem Matches.append {T : PackedShape M} {K : M} {row : M → M}
    (matchRow : T.Matches K row) (hI0 : ModelsISigma 0 M ∅)
    (N S : M) (hN : 0 < N) (hscale : exp2 K ≤ S) :
    (T.append hI0 N S hN).Matches K (fun z => row (modM z T.size)) := by
  intro X hp f hf hfb
  obtain ⟨n, V, hV, ht⟩ := hp
  change Fin (T.depth+1) → M → M at V
  change Fin (T.depth+1) → ℕ at n
  let B := T.size
  let E := radixFibers hI0 B N T.size_pos
  let W := V (Fin.last T.depth)
  let m := n (Fin.last T.depth)
  let Good : Set M := {x | W x < exp2 (B*N) ∧ N ≤ S^m * cardMask (B*N) (W x) ∧
    ∀ z < B*N, bitM (W x) z = 1 → bitM (E.mask x) z = 1 ∧ z ∈ X}
  have parent : T.Pos Good := by
    refine ⟨Fin.init n, Fin.init V, fun j => hV j.castSucc, ?_⟩
    apply MassTree.splitLast (W := W) (m := m)
    simpa only [W, m, Fin.snoc_init_self, PackedShape.append, B, E] using ht
  obtain ⟨color, Q, hcolor, hQ, chosen⟩ :=
    exists_large_color_family hI0 (B*N) (exp2 K) (exp2_pos _) W f (hV _) hf hfb
  obtain ⟨r, hr, keep⟩ :=
    matchRow _ (T.bounded Good parent) color hcolor (fun x => (chosen x).1)
  refine ⟨r, hr, keep.snoc hQ (m := m+1) ?_⟩
  intro x hx
  have good : x ∈ Good := hx.1.1
  refine ⟨(chosen x).2.1, polynomial_mass_after_factor hscale (chosen x).2.2.1 good.2.1, ?_⟩
  intro z hz hQz
  obtain ⟨hzW, hzcolor⟩ := ((chosen x).2.2.2 z hz).mp hQz
  obtain ⟨edge, member⟩ := good.2.2 z hz hzW
  have proj := ((E.bits x z hz).mp edge).trans (modM_of_lt hx.1.2)
  exact ⟨edge, member, (congrArg (fun a => seqAt K (row a) r) proj).trans
    (hx.2.trans hzcolor.symm)⟩

noncomputable def tableStack (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) : ℕ → PackedShape M
  | 0 => base
  | n+1 => (tableStack base hI0 K n).append hI0 (exp2 (K n * (exp2 (K n))^4))
      ((exp2 (K n))^4) (exp2_pos _)

noncomputable def tableAt (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) : ℕ → ℕ → M → M
  | 0, _, _ => 0
  | n+1, j, z =>
      if j = n then divM z (base.tableStack hI0 K n).size
      else tableAt base hI0 K n j (modM z (base.tableStack hI0 K n).size)

theorem tableAt_definable (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) (t j : ℕ) :
    Delta0Function (fun v : Fin 1 → M => base.tableAt hI0 K t j (v 0)) := by
  induction t with
  | zero => exact .const 0
  | succ t ih =>
    by_cases h : j = t
    · simpa only [tableAt, ite_eq_left h] using Delta0Function.quotient hI0
        (Delta0Function.var (0 : Fin 1)) (.const (base.tableStack hI0 K t).size)
    · simp only [tableAt, ite_eq_right h]
      exact ih.comp (fun _ => fun v : Fin 1 → M => modM (v 0) (base.tableStack hI0 K t).size)
        (fun _ => Thinning.delta0_remainder hI0 (.var 0) (.const _))

private theorem stack_scales (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) (hbase : ∀ j, 2 ≤ base.S j) (hy : ∀ j, (2 : M) ≤ (exp2 (K j))^4) :
    ∀ t j, 2 ≤ (base.tableStack hI0 K t).S j := by
  intro t
  induction t with
  | zero => exact hbase
  | succ t ih =>
    intro j
    change 2 ≤ Fin.snoc (α := fun _ => M) (base.tableStack hI0 K t).S ((exp2 (K t))^4) j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hy t
    | cast j => simpa only [Fin.snoc_castSucc] using ih j

theorem tableStack_matches (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) (mono : Monotone K)
    (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j)) (hbase : ∀ j, 2 ≤ base.S j)
    (t j : ℕ) (hjt : j < t) :
    (base.tableStack hI0 K t).Matches (K j) (base.tableAt hI0 K t j) := by
  have one (a : ℕ) : (1 : M) ≤ exp2 (K a) := by simpa using (hy a 1).le
  have fourth (a : ℕ) : exp2 (K a) ≤ (exp2 (K a))^4 := by
    simpa only [pow_one] using pow_le_pow_right' (one a) (by decide : 1 ≤ 4)
  have large (a : ℕ) : (2 : M) ≤ (exp2 (K a))^4 :=
    (by simpa using (hy a 2).le : (2 : M) ≤ exp2 (K a)).trans (fourth a)
  induction t with
  | zero => exact (Nat.not_lt_zero _ hjt).elim
  | succ t ih =>
    by_cases heq : j = t
    · subst j
      simpa only [tableStack, tableAt, ite_true, eq_self] using
        (base.tableStack hI0 K t).matches_new_table hI0 (K t) (hy t)
          (stack_scales base hI0 K hbase large t)
    · have hl : j < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjt) heq
      have hs := (exp2_mono (mono hl.le)).trans (fourth t)
      simpa only [tableStack, tableAt, ite_eq_right heq] using
        (ih hl).append hI0 (exp2 (K t * (exp2 (K t))^4)) ((exp2 (K t))^4)
          (exp2_pos _) hs

theorem exists_matching_row_mask (base : PackedShape M) (hI0 : ModelsISigma 0 M ∅)
    (K : ℕ → M) (mono : Monotone K)
    (hy : ∀ j (n : ℕ), (n : M) < exp2 (K j)) (hbase : ∀ j, 2 ≤ base.S j)
    (p c : M) (ground : ∀ r : M, ∃ a < c, ∃ w, GraphWitness p r a w)
    (t j : ℕ) (hjt : j < t) (X : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M => f (v 0)))
    (hfb : ∀ z, f z < exp2 (K j))
    (hX : (base.tableStack hI0 K t).Pos
      {z | z < (base.tableStack hI0 K t).size ∧ bitM X z = 1}) :
    ∃ Y < exp2 (base.tableStack hI0 K t).size,
      (base.tableStack hI0 K t).Pos {z | z < (base.tableStack hI0 K t).size ∧ bitM Y z = 1} ∧
      MaskSubset (base.tableStack hI0 K t).size Y X ∧
      ∃ r < (exp2 (K j))^4, ∃ a < c, ∃ w, GraphWitness p r a w ∧
        ∀ z < (base.tableStack hI0 K t).size, bitM Y z = 1 →
          seqAt (K j) (base.tableAt hI0 K t j z) r = f z := by
  obtain ⟨r, hr, hm⟩ := tableStack_matches base hI0 K mono hy hbase t j hjt _ hX f hf hfb
  obtain ⟨a, ha, w, hw⟩ := ground r
  have hd : Delta0Definable (fun v : Fin 1 → M => bitM X (v 0) = 1 ∧
      seqAt (K j) (base.tableAt hI0 K t j (v 0)) r = f (v 0)) :=
    ((Delta0Function.bit hI0 (.const X) (.var 0)).eq (.const 1)).and
      ((Delta0Function.seqEntry hI0 (.const (K j)) (tableAt_definable base hI0 K t j)
        (.const r)).eq hf)
  obtain ⟨Y, hY, bits⟩ := hd.exists_bitmask hI0 (base.tableStack hI0 K t).size
  refine ⟨Y, hY, hm.mono (fun z hz => ?_), (fun z hz hm => ((bits z hz).mp hm).1),
    r, hr, a, ha, w, hw, fun z hz hm => ((bits z hz).mp hm).2⟩
  exact ⟨hz.1.1, (bits z hz.1.1).mpr ⟨hz.1.2, hz.2⟩⟩

end PackedShape
end Pigeonhole_Principle.RandomBlock
