module

public import Pigeonhole_Principle.ThinningRestrictedTransfer
public import Pigeonhole_Principle.ThinningRadixTuples
public import Pigeonhole_Principle.ThinningSpacedExtraction
public import Pigeonhole_Principle.BalancedSubsetCodes

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

abbrev ProductFamily (h : ℕ) (M : Type*) := Fin 3 → (Fin (h + h + 1) → M) → M

def productVector {h : ℕ} (ℓ : M) (s : Fin h → Pair M) : Fin (h + h + 1) → M :=
  Fin.snoc (Fin.append (fun j ↦ (s j).left) (fun j ↦ (s j).right)) ℓ

def productValue {h : ℕ} (G : ProductFamily h M) (ℓ : M) (s : Fin h → Pair M) : Fin 3 → M :=
  fun c ↦ G c (productVector ℓ s)

def BoxMem {h : ℕ} (B V : Fin h → M) (s : Fin h → Pair M) : Prop :=
  ∀ j, (s j).In (maskSet (B j) (V j))

def BoxSubset {h : ℕ} (B W V : Fin h → M) : Prop :=
  ∀ j, maskSet (B j) (W j) ⊆ maskSet (B j) (V j)

def ProductMaps {h : ℕ} (G : ProductFamily h M) (k : M) (B V : Fin h → M) (d : M) : Prop :=
  ∀ ℓ < k, ∀ s, BoxMem B V s → StrictMono (productValue G ℓ s) ∧
    ∀ c, productValue G ℓ s c < d

def ProductImageClique {h : ℕ} (G : ProductFamily h M) (k : M)
    (B V : Fin h → M) (S : Set M) : Prop :=
  ∀ T : TripleIn S, ∃ ℓ < k, ∃ s, BoxMem B V s ∧ ∀ c, productValue G ℓ s c = T.values c

def ProductCliqueBound {h : ℕ} (G : ProductFamily h M) (k : M)
    (B V : Fin h → M) (d C : M) : Prop :=
  ∀ H < exp2 d, ProductImageClique G k B V (maskSet d H) → cardMask d H ≤ C

theorem BoxMem.mono {h : ℕ} {B W V : Fin h → M} {s : Fin h → Pair M}
    (hWV : BoxSubset B W V) (hs : BoxMem B W s) : BoxMem B V s :=
  fun j ↦ ⟨hWV j (hs j).1, hWV j (hs j).2⟩

theorem ProductMaps.mono {h : ℕ} {G : ProductFamily h M} {k d : M} {B W V : Fin h → M}
    (hF : ProductMaps G k B V d) (hWV : BoxSubset B W V) : ProductMaps G k B W d :=
  fun ℓ hℓ s hs ↦ hF ℓ hℓ s (hs.mono hWV)

theorem ProductImageClique.mono {h : ℕ} {G : ProductFamily h M} {k : M}
    {B W V : Fin h → M} {S : Set M} (hWV : BoxSubset B W V)
    (hc : ProductImageClique G k B W S) : ProductImageClique G k B V S := by
  intro T
  obtain ⟨ℓ, hℓ, s, hs, he⟩ := hc T
  exact ⟨ℓ, hℓ, s, hs.mono hWV, he⟩

theorem ProductCliqueBound.mono {h : ℕ} {G : ProductFamily h M} {k d C : M}
    {B W V : Fin h → M} (hC : ProductCliqueBound G k B V d C)
    (hWV : BoxSubset B W V) : ProductCliqueBound G k B W d C :=
  fun H hH hc ↦ hC H hH (hc.mono hWV)

theorem ProductImageClique.exists_occurrence {h : ℕ} {G : ProductFamily h M} {k : M}
    {B V : Fin h → M} {S : Set M} (hC : ProductImageClique G k B V S)
    (T : TripleIn S) {x : M} (hx : x ∈ S) :
    ∃ ℓ < k, ∃ s, BoxMem B V s ∧ ∃ c : Fin 3, productValue G ℓ s c = x := by
  obtain ⟨U, ⟨c, hc⟩, _hy, _hz⟩ := T.cover_three x x x hx hx hx
  obtain ⟨ℓ, hℓ, s, hs, hG⟩ := hC U
  exact ⟨ℓ, hℓ, s, hs, c, (hG c).trans hc⟩

theorem delta0_product_evaluation {h n : ℕ} {G : ProductFamily h M}
    (hG : ∀ c, Delta0Function (G c))
    {x y : Fin h → (Fin n → M) → M} {ℓ : (Fin n → M) → M}
    (hx : ∀ j, Delta0Function (x j)) (hy : ∀ j, Delta0Function (y j))
    (hℓ : Delta0Function ℓ) (c : Fin 3) :
    Delta0Function (fun v ↦ G c
      (Fin.snoc (Fin.append (fun j ↦ x j v) (fun j ↦ y j v)) (ℓ v))) := by
  have hf : ∀ j : Fin (h + h), Delta0Function (Fin.append x y j) := by
    intro j
    exact Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using hx i)
      (fun i ↦ by simpa only [Fin.append_right] using hy i) j
  apply ((hG c).snoc_comp (Fin.append x y) hf hℓ).congr
  intro v
  congr 2
  funext j
  exact Fin.addCases (fun i ↦ by simp only [Fin.append_left])
    (fun i ↦ by simp only [Fin.append_right]) j

theorem exists_fourIn_mask (hI0 : ModelsISigma 0 M ∅) (B W : M)
    (hcard : 4 ≤ cardMask B W) : Nonempty (FourIn (maskSet B W)) := by
  obtain ⟨c, _hc, he, hi⟩ := exists_coded_enumeration hI0 B W 4 hcard
  let v : Fin 4 → M := fun j ↦ seqAt B c (j.val : M)
  have hj (j : Fin 4) : (j.val : M) < 4 := by
    simpa only [Nat.cast_ofNat] using ExpArith.natCast_strictMono j.isLt
  exact ⟨FourIn.ofTuple v (fun i j hij ↦ hi _ _ (ExpArith.natCast_strictMono hij) (hj j))
    (fun j ↦ ⟨(he _ (hj j)).1, (he _ (hj j)).2.1⟩)⟩

theorem cardMask_le_finset_card (hI0 : ModelsISigma 0 M ∅) (B H : M) (S : Finset M)
    (hsub : maskSet B H ⊆ (S : Set M)) : cardMask B H ≤ (S.card : M) := by
  classical
  by_contra hn
  have hlarge : ((S.card + 1 : ℕ) : M) ≤ cardMask B H := by
    simpa only [Nat.cast_add_one] using add_one_le_iff.mpr (not_le.mp hn)
  obtain ⟨c, _hc, he, hi⟩ := exists_coded_enumeration hI0 B H ((S.card + 1 : ℕ) : M) hlarge
  have hib (i : Fin (S.card + 1)) : (i.val : M) < ((S.card + 1 : ℕ) : M) :=
    ExpArith.natCast_strictMono i.isLt
  let f : Fin (S.card + 1) → S := fun i ↦
    ⟨seqAt B c (i.val : M), hsub ⟨(he _ (hib i)).1, (he _ (hib i)).2.1⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq := congrArg Subtype.val hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((hi _ _ (ExpArith.natCast_strictMono hlt) (hib j)).ne heq).elim
    · exact he
    · exact ((hi _ _ (ExpArith.natCast_strictMono hgt) (hib i)).ne heq.symm).elim
  have hcount := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hcount
  omega

end Pigeonhole_Principle.Thinning
