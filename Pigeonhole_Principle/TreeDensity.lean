module

public import Pigeonhole_Principle.CylinderCounts
public import Pigeonhole_Principle.BinaryCylinderCounting

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
variable {M : Type*} [ExpArith M]

private theorem radix_lt {x y X Y : M} (hx : x < X) (hy : y < Y) :
    x*Y+y < X*Y := calc
  _ < x*Y+Y := add_lt_add_right hy _
  _ = (x+1)*Y := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_iff.mpr hx) zero_le

noncomputable def join (l x s : M) : M :=
  mk (l+length s) (x*exp2 (length s)+value s)

theorem join_valid (hI : ModelsISigma 0 M ∅) {l x s : M} (hx : x < exp2 l)
    (hs : Valid s) : Valid (join l x s) := by
  apply valid_mk hI
  rw [exp2_add]
  exact radix_lt hx hs

theorem join_prefix (hI : ModelsISigma 0 M ∅) {l x s t : M} (hx : x < exp2 l)
    (hp : Prefix s t) : Prefix (join l x s) (join l x t) := by
  have hle := hp.2.2.1
  have hsame : subM (l + length t) (l + length s) = subM (length t) (length s) := by
    apply (subM_eq_iff (add_le_add_right hle l)).mpr
    rw [add_assoc,add_subM_cancel hle]
  have ht := join_valid hI hx hp.2.1
  have htval : x*exp2 (length t)+value t < exp2 (l+length t) := by
    simpa only [Valid,join,length_mk hI,value_mk hI] using ht
  obtain ⟨r,hr,he⟩ := (prefix_at_level_iff hI hp.2.1 hle).mp
    (show Prefix s (mk (length t) (value t)) by rwa [mk_length_value hI])
  apply (prefix_at_level_iff hI htval (by simpa only [join,length_mk hI] using add_le_add_right hle l)).mpr
  simp only [join,length_mk hI,value_mk hI,hsame]
  refine ⟨r,hr,?_⟩
  have e : exp2 (length t) = exp2 (length s) * exp2 (subM (length t) (length s)) :=
    (congrArg exp2 (add_subM_cancel hle).symm).trans (exp2_add ..)
  rw [he,e]
  ring

def subtree (T : M → Prop) (l x s : M) : Prop := Valid s ∧ T (join l x s)

theorem subtree_tree (hI : ModelsISigma 0 M ∅) {T : M → Prop} (ht : IsTree T)
    {l x : M} (hx : x < exp2 l) : IsTree (subtree T l x) := by
  intro s h
  exact ⟨h.1,fun t hp ↦ ⟨hp.1,(ht _ h.2).2 _ (join_prefix hI hx hp)⟩⟩

theorem subtree_mask (hI : ModelsISigma 0 M ∅) {T : M → Prop} {l x t A : M}
    (hx : x < exp2 l) (hA : IsLevelMask T (l+t) A) :
    ∃ C, IsLevelMask (subtree T l x) t C ∧ cardMask (exp2 t) C = mass A (x*exp2 t) (exp2 t) := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ bitM A (x*exp2 t+v 0) = 1) :=
    (Delta0Function.bit hI (.const A) ((Delta0Function.const (x*exp2 t)).add (.var 0))).eq (.const 1)
  obtain ⟨C,hC,hb⟩ := hd.exists_bitmask hI (exp2 t)
  have hc (i : M) (hi : i < exp2 t) : bitM C i = 1 ↔ bitM A (x*exp2 t+i) = 1 := hb i hi
  have same (i : M) (hi : i < exp2 t) : bitM C i = bitM A (x*exp2 t+i) := by
    by_cases h : bitM C i = 1
    · exact h.trans ((hc i hi).mp h).symm
    · exact ((bitM_eq_zero_or_one hI C i).resolve_right h).trans
        ((bitM_eq_zero_or_one hI A _).resolve_right (fun z ↦ h ((hc i hi).mpr z))).symm
  refine ⟨C,⟨hC,fun i hi ↦ ?_⟩,(mass_copy hI same).symm⟩
  rw [hc i hi,hA.2 _ (by rw [exp2_add]; exact radix_lt hx hi)]
  simp only [subtree,join,length_mk hI,value_mk hI,and_iff_right (valid_mk hI hi)]

def Dense (T : M → Prop) (l x d : M) : Prop :=
  ∀ t A, IsLevelMask T (l+t) A → exp2 t ≤ d*mass A (x*exp2 t) (exp2 t)

def Thin (T : M → Prop) (l x d t : M) : Prop :=
  ∃ A, IsLevelMask T (l+t) A ∧ d*mass A (x*exp2 t) (exp2 t) < exp2 t

theorem thin_mono (hI : ModelsISigma 0 M ∅) {T : M → Prop} (ht : IsTree T)
    {l x d t r A : M} (hx : x < exp2 l) (h : Thin T l x d t) (hr : t ≤ r)
    (ha : IsLevelMask T (l+r) A) : d*mass A (x*exp2 r) (exp2 r) < exp2 r := by
  obtain ⟨B,hB,hsmall⟩ := h
  obtain ⟨C,hC,hc⟩ := subtree_mask hI hx hB
  obtain ⟨D,hD,hd⟩ := subtree_mask hI hx ha
  have mon := level_density_mono hI (subtree_tree hI ht hx) hr hC hD
  rw [hc,hd] at mon
  apply (mul_lt_mul_iff_right₀ (exp2_pos t)).mp
  calc
    _ = d*(exp2 t*mass A (x*exp2 r) (exp2 r)) := by ring
    _ ≤ d*(exp2 r*mass B (x*exp2 t) (exp2 t)) := mul_le_mul_of_nonneg_left mon zero_le
    _ = exp2 r*(d*mass B (x*exp2 t) (exp2 t)) := by ring
    _ < exp2 r*exp2 t := mul_lt_mul_of_pos_left hsmall (exp2_pos r)
    _ = _ := mul_comm ..

theorem dense_extension (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M)
    {T : M → Prop} (ht : IsTree T) (regular : ∀ L, ∃ A, IsLevelMask T L A)
    (low : ∀ l x D d : M, SigmaDefinable 2 (fun v : Fin 2 → M ↦ Thin T l (x*D+v 0) d (v 1)))
    (l x r : M) (hx : x < exp2 l) (d : ℕ) (parent : Dense T l x d) :
    ∃ j < exp2 r, Dense T (l+r) (x*exp2 r+j) (2*(d : M)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let B := exp2 r
  let k := 2*(d : M)
  by_contra! no
  have total (j : M) (hj : j < B) : ∃ t, Thin T (l+r) (x*B+j) k t := by
    have bad := no j hj
    simp only [Dense,not_forall] at bad
    obtain ⟨t,A,h,hs⟩ := bad
    exact ⟨t,A,h,lt_of_not_ge hs⟩
  obtain ⟨W,E,small,good⟩ := concentrate_witnesses hI hw (low (l+r) x B k) B (exp2_pos _) total (2*d)
  have sm : k * cardMask B E < B := by simpa [k] using small
  obtain ⟨A,hA⟩ := regular ((l+r)+W)
  let N := exp2 W
  let a := x*B*N
  have rows (j : M) (hj : j < B) (he : bitM E j = 0) : k * mass A (a+j*N) N ≤ N := by
    obtain ⟨t,ht',bad⟩ := good j hj he
    have hj' : x*B+j < exp2 (l+r) := by rw [exp2_add]; exact radix_lt hx hj
    have h := thin_mono h0 ht hj' bad ht'.le hA
    simpa [a,N,add_mul] using h.le
  have whole := blocks_upper h0 A a N B E k rows
  have positive := parent (r+W) A (by simpa [add_assoc] using hA)
  rw [exp2_add] at positive
  change B*N ≤ (d:M)*mass A (x*(B*N)) (B*N) at positive
  have two := mul_le_mul_of_nonneg_left positive (zero_le (a := (2 : M)))
  have lowbound : 2*(B*N) ≤ k*mass A a (B*N) := by simpa [a,k,mul_assoc] using two
  have top : B*N + k*cardMask B E*N < 2*(B*N) := by
    rw [two_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right sm (exp2_pos W)) _
  exact (not_lt_of_ge lowbound) (whole.trans_lt top)

end Pigeonhole_Principle.HalfMeasureTrees
