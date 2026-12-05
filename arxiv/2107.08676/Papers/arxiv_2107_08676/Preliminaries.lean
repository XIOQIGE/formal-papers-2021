module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Autocorrelation
public import PaperLib.Analysis.BooleanFunction.FourierEntropy

/-!
# Preliminaries for Set-Variable Influence on Boolean Functions

Coordinate vectors, characteristic vectors, vector and function supports, coordinatewise order,
normalized Walsh–Fourier level weights, expectation, variance, coordinate restrictions, degeneracy,
juntas, prior notions of set-variable influence (Ben-Or–Linial, Fischer–Blais,
Gangopadhyay–Stănică, and Tal), Poisson-summation coset specializations, and canonical
$\mathrm{Bool} \leftrightarrow \mathrm{ZMod}\,2$ spectral bridges over $\iota \to \mathrm{ZMod}\,2$.

## Main declarations

- `Papers.arxiv_2107_08676.chiVec`, `Papers.arxiv_2107_08676.complFinset`,
  `Papers.arxiv_2107_08676.singleOne`, `Papers.arxiv_2107_08676.coordLE`,
  `Papers.arxiv_2107_08676.zmodVecSupport`,
  `Papers.arxiv_2107_08676.card_zmodVecSupport_eq_hammingNorm`: coordinate supports,
  characteristic vectors, unit basis vectors, complements, and coordinatewise partial order.
- `Papers.arxiv_2107_08676.zmodFunSupport`, `Papers.arxiv_2107_08676.zmodExpect`,
  `Papers.arxiv_2107_08676.zmodVar`, `Papers.arxiv_2107_08676.zmodFourierLevelWeight`,
  `Papers.arxiv_2107_08676.sum_zmodFourierLevelWeight_eq_one`,
  `Papers.arxiv_2107_08676.zmodFourierLevelWeight_eq_sum_powersetCard`,
  `Papers.arxiv_2107_08676.isResilient_iff_forall_zmodFourierLevelWeight_eq_zero`: support weight,
  expectation, variance, level-$k$ spectral weights, and resiliency characterizations.
- `Papers.arxiv_2107_08676.sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq`,
  `Papers.arxiv_2107_08676.sum_chiVec_coordLE_zmodWalshTransform_sq`,
  `Papers.arxiv_2107_08676.zmodWalshTransform_dotProduct_add`: Poisson-summation coset identities
  and linear-shift Walsh invariance.
- `Papers.arxiv_2107_08676.restrictInZMod`, `Papers.arxiv_2107_08676.IsDegenerateOn`,
  `Papers.arxiv_2107_08676.IsZModJunta`, `Papers.arxiv_2107_08676.singleVarInf`,
  `Papers.arxiv_2107_08676.totalVarInf`, `Papers.arxiv_2107_08676.benOrLinialInf`,
  `Papers.arxiv_2107_08676.zReplace`, `Papers.arxiv_2107_08676.blaisInf`,
  `Papers.arxiv_2107_08676.gangopadhyayStanicaInf`, `Papers.arxiv_2107_08676.talDeriv`,
  `Papers.arxiv_2107_08676.talInf`: coordinate restriction, degeneracy, juntas, and all four
  prior definitions of set influence.
- `Papers.arxiv_2107_08676.zmodToBool`, `Papers.arxiv_2107_08676.boolToZMod`,
  `Papers.arxiv_2107_08676.zmodToBoolCubeEquiv`, `Papers.arxiv_2107_08676.boolSignOfZMod`,
  `Papers.arxiv_2107_08676.fourierCoeff_boolSignOfZMod`,
  `Papers.arxiv_2107_08676.fourierWeight_boolSignOfZMod`,
  `Papers.arxiv_2107_08676.coordInf_boolSignOfZMod`,
  `Papers.arxiv_2107_08676.totalInf_boolSignOfZMod`: spectral and influence bridges between
  $\mathrm{ZMod}\,2$ and $\mathrm{Bool}$-cube carriers.

## Source correspondence

- `output.tex`: Section `\label{sec-prelim}` and Subsection
  `\label{subsec-influence}` (Equations `\eqref{eqn-fourier}`–`\eqref{eqn-inf-tal}` and Boolean
  function class definitions).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators BooleanFunction Pointwise

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

private lemma zmod2_add_add_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private lemma sum_zmodCube_eq_pi {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → ZMod 2) → ℝ) :
    (@Finset.univ (κ → ZMod 2) instFintypeZModCube).sum g =
      (@Finset.univ (κ → ZMod 2) Pi.instFintype).sum g := by
  rw [Subsingleton.elim (instFintypeZModCube (κ := κ)) Pi.instFintype]

private lemma card_zmodCube_fintype (κ : Type*) [Fintype κ] :
    Fintype.card (κ → ZMod 2) = 2 ^ Fintype.card κ := by
  classical
  rw [Subsingleton.elim instFintypeZModCube Pi.instFintype, Fintype.card_fun, ZMod.card]

private lemma hammingNorm_eq_card_filter_eq_one {κ : Type*} [Fintype κ] (x : κ → ZMod 2) :
    hammingNorm x = (Finset.univ.filter fun i : κ ↦ x i = 1).card := by
  rw [← hammingDist_zero_right]
  change (Finset.univ.filter fun i : κ ↦ x i ≠ 0).card =
    (Finset.univ.filter fun i : κ ↦ x i = 1).card
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]

private lemma zmod2Sign_natCast_hammingNorm {κ : Type*} [Fintype κ] (x : κ → ZMod 2) :
    zmod2Sign (hammingNorm x : ZMod 2) = (-1 : ℝ) ^ hammingNorm x := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd (hammingNorm x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h0 : (hammingNorm x : ZMod 2) = 0 := by rw [hk, ← two_mul, Nat.cast_mul, h2, zero_mul]
    rw [h0, zmod2Sign_zero, hk, ← two_mul, pow_mul]; norm_num
  · have h1 : (hammingNorm x : ZMod 2) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
    rw [h1, zmod2Sign_one, hk, pow_add, pow_mul]; norm_num

private lemma ite_eq_ite_of_iff {P Q : Prop} {_ : Decidable P} {_ : Decidable Q}
    (h : P ↔ Q) (a b : ℝ) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬Q := fun hq ↦ hP (h.mpr hq)
    simp [hP, hQ]

private lemma dotProduct_one_eq_natCast_hammingNorm {κ : Type*} [Fintype κ] (x : κ → ZMod 2) :
    dotProduct (1 : κ → ZMod 2) x = (hammingNorm x : ZMod 2) := by
  rw [dotProduct, hammingNorm_eq_card_filter_eq_one, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]

/-! ### Coordinate Vectors, Supports, Characteristic Vectors, and Order -/

section CoordinateVectors

variable {ι : Type*}

/-- Characteristic vector $\chi_T \in (\mathrm{ZMod}\,2)^\iota$ taking value $1$ on $T$ and $0$
elsewhere. -/
def chiVec (T : Finset ι) : ι → ZMod 2 :=
  fun i ↦ by classical exact if i ∈ T then 1 else 0

lemma chiVec_def (T : Finset ι) :
    chiVec T = fun i ↦ by classical exact if i ∈ T then 1 else 0 := rfl

lemma chiVec_apply [DecidableEq ι] (T : Finset ι) (i : ι) :
    chiVec T i = if i ∈ T then 1 else 0 := by
  classical rw [chiVec_def]; dsimp only; split_ifs <;> rfl

@[simp] lemma chiVec_apply_mem {T : Finset ι} {i : ι} (hi : i ∈ T) : chiVec T i = 1 := by
  classical simp [chiVec_apply, hi]

@[simp] lemma chiVec_apply_notMem {T : Finset ι} {i : ι} (hi : i ∉ T) : chiVec T i = 0 := by
  classical simp [chiVec_apply, hi]

@[simp] lemma chiVec_empty : chiVec (∅ : Finset ι) = 0 := by
  ext i; exact chiVec_apply_notMem (Finset.notMem_empty i)

/-- Single-coordinate unit basis vector $\mathbf{e}_i \in (\mathrm{ZMod}\,2)^\iota$. -/
def singleOne (i : ι) : ι → ZMod 2 :=
  fun j ↦ by classical exact if j = i then 1 else 0

lemma singleOne_def (i : ι) :
    singleOne i = fun j ↦ by classical exact if j = i then 1 else 0 := rfl

lemma singleOne_apply [DecidableEq ι] (i j : ι) :
    singleOne i j = if j = i then 1 else 0 := by
  classical rw [singleOne_def]; dsimp only; split_ifs <;> rfl

@[simp] lemma singleOne_apply_same (i : ι) : singleOne i i = 1 := by
  classical simp [singleOne_apply]

@[simp] lemma singleOne_apply_ne {i j : ι} (h : j ≠ i) : singleOne i j = 0 := by
  classical simp [singleOne_apply, h]

lemma singleOne_eq_chiVec_singleton (i : ι) : singleOne i = chiVec {i} := by
  classical
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma singleOne_eq_piSingle [DecidableEq ι] (i : ι) :
    singleOne i = Pi.single i (1 : ZMod 2) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne]

/-- Coordinatewise partial order $x \le y$ on $(\mathrm{ZMod}\,2)^\iota$:
$x_i = 1 \implies y_i = 1$ for all $i \in \iota$. -/
def coordLE (x y : ι → ZMod 2) : Prop :=
  ∀ i : ι, x i = 1 → y i = 1

lemma coordLE_def (x y : ι → ZMod 2) :
    coordLE x y = (∀ i : ι, x i = 1 → y i = 1) := rfl

@[grind =] lemma coordLE_iff {x y : ι → ZMod 2} :
    coordLE x y ↔ ∀ i : ι, x i = 1 → y i = 1 := Iff.rfl

lemma coordLE_refl (x : ι → ZMod 2) : coordLE x x := fun _ h ↦ h

lemma coordLE_trans {x y z : ι → ZMod 2} (hxy : coordLE x y) (hyz : coordLE y z) :
    coordLE x z := fun i hi ↦ hyz i (hxy i hi)

lemma coordLE_antisymm {x y : ι → ZMod 2} (hxy : coordLE x y) (hyx : coordLE y x) : x = y := by
  ext i
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy
  · rw [hx, hy]
  · exact absurd (hyx i hy) (by rw [hx]; exact zero_ne_one)
  · exact absurd (hxy i hx) (by rw [hy]; exact zero_ne_one)
  · rw [hx, hy]

@[simp] lemma zero_coordLE (x : ι → ZMod 2) : coordLE 0 x :=
  fun _ h ↦ absurd h zero_ne_one

@[simp] lemma coordLE_one (x : ι → ZMod 2) : coordLE x 1 :=
  fun _ _ ↦ rfl

@[simp] lemma coordLE_chiVec_iff_forall_notMem {x : ι → ZMod 2} {T : Finset ι} :
    coordLE x (chiVec T) ↔ ∀ i ∉ T, x i = 0 := by
  constructor
  · intro h i hi
    rcases zmod2_eq_zero_or_one (x i) with hx | hx
    · exact hx
    · exact absurd (h i hx) (by rw [chiVec_apply_notMem hi]; exact zero_ne_one)
  · intro h i hx
    by_cases hi : i ∈ T
    · exact chiVec_apply_mem hi
    · exact absurd hx (by rw [h i hi]; exact zero_ne_one)

@[simp] lemma chiVec_coordLE_iff_forall_mem {T : Finset ι} {x : ι → ZMod 2} :
    coordLE (chiVec T) x ↔ ∀ i ∈ T, x i = 1 :=
  ⟨fun h i hi ↦ h i (chiVec_apply_mem hi), fun h i hi ↦ by
    by_cases him : i ∈ T
    · exact h i him
    · exact absurd hi (by rw [chiVec_apply_notMem him]; exact zero_ne_one)⟩

lemma chiVec_coordLE_chiVec_iff {S T : Finset ι} :
    coordLE (chiVec S) (chiVec T) ↔ S ⊆ T := by
  rw [chiVec_coordLE_iff_forall_mem]
  refine ⟨fun h i hiS ↦ ?_, fun h i hiS ↦ chiVec_apply_mem (h hiS)⟩
  by_contra hiT
  have h1 := h i hiS
  rw [chiVec_apply_notMem hiT] at h1
  exact zero_ne_one h1

lemma chiVec_inj : Function.Injective (chiVec (ι := ι)) := fun _ _ h ↦
  Finset.Subset.antisymm
    (chiVec_coordLE_chiVec_iff.mp (h ▸ coordLE_refl _))
    (chiVec_coordLE_chiVec_iff.mp (h ▸ coordLE_refl _))

end CoordinateVectors

section FiniteCoordinateVectors

variable {ι : Type*} [Fintype ι]

/-- Decidable coordinatewise partial order on $(\mathrm{ZMod}\,2)^\iota$ when $\iota$ is finite. -/
scoped instance instDecidableRelCoordLE : DecidableRel (coordLE (ι := ι)) := fun x y ↦ by
  change Decidable (∀ i : ι, x i = 1 → y i = 1)
  exact Fintype.decidableForallFintype

/-- Finite-coordinate set complement $\overline{T} = \iota \setminus T$ without requiring
`[DecidableEq ι]`. -/
def complFinset (T : Finset ι) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ i ∉ T

lemma complFinset_def (T : Finset ι) :
    complFinset T = by classical exact Finset.univ.filter fun i ↦ i ∉ T := rfl

@[simp, grind =] lemma mem_complFinset {T : Finset ι} {i : ι} :
    i ∈ complFinset T ↔ i ∉ T := by
  classical
  rw [complFinset_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] lemma complFinset_complFinset (T : Finset ι) :
    complFinset (complFinset T) = T := by
  ext i; simp

lemma complFinset_empty : complFinset (∅ : Finset ι) = Finset.univ := by
  ext i; simp

lemma complFinset_univ : complFinset (Finset.univ : Finset ι) = ∅ := by
  ext i; simp

lemma card_complFinset (T : Finset ι) :
    (complFinset T).card = Fintype.card ι - T.card := by
  classical
  have hdisj : Disjoint T (complFinset T) :=
    Finset.disjoint_left.mpr fun i hi hmem ↦ (mem_complFinset.mp hmem) hi
  have hunion : T ∪ complFinset T = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_complFinset, Finset.mem_univ, iff_true]
    exact em (i ∈ T)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hsum
  omega

lemma disjoint_complFinset_right (T : Finset ι) : Disjoint T (complFinset T) :=
  Finset.disjoint_left.mpr fun _ hi hmem ↦ (mem_complFinset.mp hmem) hi

lemma subset_complFinset_iff_disjoint {S T : Finset ι} :
    S ⊆ complFinset T ↔ Disjoint S T := by
  rw [Finset.subset_iff, Finset.disjoint_left]
  refine ⟨fun h i hiS hiT ↦ (mem_complFinset.mp (h hiS)) hiT,
    fun h i hiS ↦ mem_complFinset.mpr (h hiS)⟩

lemma chiVec_univ : chiVec (Finset.univ : Finset ι) = 1 := by
  ext i; exact chiVec_apply_mem (Finset.mem_univ i)

lemma chiVec_complFinset (T : Finset ι) : chiVec (complFinset T) = 1 + chiVec T := by
  ext i
  by_cases hi : i ∈ T
  · simp [chiVec_apply_notMem (show i ∉ complFinset T by simp [hi]), chiVec_apply_mem hi,
      zmod2_add_self]
  · simp [chiVec_apply_mem (mem_complFinset.mpr hi), chiVec_apply_notMem hi]

@[grind =] lemma coordLE_chiVec_complFinset_iff {w : ι → ZMod 2} {T : Finset ι} :
    coordLE w (chiVec (complFinset T)) ↔ ∀ i ∈ T, w i = 0 := by
  rw [coordLE_chiVec_iff_forall_notMem]
  simp only [mem_complFinset, not_not]

/-- Support $\mathrm{supp}(x) = \{i \in \iota : x_i = 1\}$ of a binary vector. -/
def zmodVecSupport (x : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i : ι ↦ x i = 1

lemma zmodVecSupport_def (x : ι → ZMod 2) :
    zmodVecSupport x = Finset.univ.filter fun i : ι ↦ x i = 1 := rfl

@[simp, grind =] lemma mem_zmodVecSupport {x : ι → ZMod 2} {i : ι} :
    i ∈ zmodVecSupport x ↔ x i = 1 := by
  simp [zmodVecSupport_def]

@[simp] lemma zmodVecSupport_zero : zmodVecSupport (0 : ι → ZMod 2) = ∅ := by
  ext i; simp [zero_ne_one]

@[simp] lemma zmodVecSupport_one : zmodVecSupport (1 : ι → ZMod 2) = Finset.univ := by
  ext i; simp

@[simp] lemma zmodVecSupport_chiVec (T : Finset ι) : zmodVecSupport (chiVec T) = T := by
  ext i
  by_cases hi : i ∈ T <;> simp [mem_zmodVecSupport, hi, zero_ne_one]

@[simp] lemma chiVec_zmodVecSupport (x : ι → ZMod 2) : chiVec (zmodVecSupport x) = x := by
  ext i
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;> simp [mem_zmodVecSupport, hx]

lemma card_zmodVecSupport_eq_hammingNorm (x : ι → ZMod 2) :
    (zmodVecSupport x).card = hammingNorm x := by
  rw [zmodVecSupport_def, hammingNorm_eq_card_filter_eq_one]

@[simp] lemma hammingDist_zero_eq_hammingNorm (x : ι → ZMod 2) :
    hammingDist x 0 = hammingNorm x :=
  hammingDist_zero_right x

@[simp] lemma hammingNorm_chiVec (T : Finset ι) : hammingNorm (chiVec T) = T.card := by
  rw [← card_zmodVecSupport_eq_hammingNorm, zmodVecSupport_chiVec]

@[simp] lemma hammingNorm_singleOne (i : ι) : hammingNorm (singleOne i) = 1 := by
  rw [singleOne_eq_chiVec_singleton, hammingNorm_chiVec, Finset.card_singleton]

lemma dotProduct_singleOne (x : ι → ZMod 2) (i : ι) :
    dotProduct x (singleOne i) = x i := by
  classical
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [singleOne_apply_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma singleOne_dotProduct (i : ι) (x : ι → ZMod 2) :
    dotProduct (singleOne i) x = x i := by
  rw [dotProduct_comm, dotProduct_singleOne]

lemma coordLE_iff_zmodVecSupport_subset {x y : ι → ZMod 2} :
    coordLE x y ↔ zmodVecSupport x ⊆ zmodVecSupport y := by
  simp_rw [coordLE_iff, Finset.subset_iff, mem_zmodVecSupport]

lemma coordLE_chiVec_iff_subset {x : ι → ZMod 2} {T : Finset ι} :
    coordLE x (chiVec T) ↔ zmodVecSupport x ⊆ T := by
  rw [coordLE_iff_zmodVecSupport_subset, zmodVecSupport_chiVec]

lemma chiVec_coordLE_iff_subset {T : Finset ι} {x : ι → ZMod 2} :
    coordLE (chiVec T) x ↔ T ⊆ zmodVecSupport x := by
  rw [coordLE_iff_zmodVecSupport_subset, zmodVecSupport_chiVec]

lemma not_coordLE_chiVec_complFinset_iff {u : ι → ZMod 2} {T : Finset ι} :
    ¬ coordLE u (chiVec (complFinset T)) ↔
      ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty := by
  rw [coordLE_chiVec_complFinset_iff]
  push Not
  refine ⟨fun ⟨i, hiT, hne⟩ ↦ ⟨i, mem_zmodVecSupport.mpr ?_, hiT⟩, fun ⟨i, hi1, hi2⟩ ↦ ?_⟩
  · exact (zmod2_eq_zero_or_one (u i)).resolve_left hne
  · exact ⟨i, hi2, by rw [mem_zmodVecSupport.mp hi1]; exact one_ne_zero⟩

lemma not_disjoint_zmodVecSupport_iff {u : ι → ZMod 2} {T : Finset ι} :
    ¬ Disjoint (zmodVecSupport u) T ↔ ¬ coordLE u (chiVec (complFinset T)) := by
  rw [not_coordLE_chiVec_complFinset_iff, Finset.not_disjoint_iff]
  rfl

lemma pow_card_eq_card_coordLE_chiVec (T : Finset ι) :
    (Finset.univ.filter fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)).card = 2 ^ T.card := by
  classical
  let e : (Finset.univ.filter fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)) ≃
      ({i : ι // i ∈ T} → ZMod 2) :=
    { toFun := fun α i ↦ α.1 i.1
      invFun := fun β ↦ ⟨fun i ↦ if hi : i ∈ T then β ⟨i, hi⟩ else 0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          coordLE_chiVec_iff_forall_notMem]
        intro i hi; simp [hi]⟩
      left_inv := fun α ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ T
        · simp [hi]
        · have hα : coordLE α.1 (chiVec T) := (Finset.mem_filter.mp α.2).2
          have h0 := (coordLE_chiVec_iff_forall_notMem.mp hα) i hi
          simp [hi, h0])
      right_inv := fun β ↦ funext fun i ↦ by simp [i.2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card, Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_coe]

end FiniteCoordinateVectors

/-! ### Support, Expectation, Variance, and Fourier Level Weights -/

section SupportExpectationAndLevels

variable {ι : Type*} [Fintype ι]

/-- Support $\mathrm{supp}(f) = \{x \in (\mathrm{ZMod}\,2)^\iota : f(x) = 1\}$ of a Boolean
function $f$. -/
def zmodFunSupport (f : (ι → ZMod 2) → ZMod 2) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun x : ι → ZMod 2 ↦ f x = 1

lemma zmodFunSupport_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodFunSupport f = Finset.univ.filter fun x : ι → ZMod 2 ↦ f x = 1 := rfl

@[simp, grind =] lemma mem_zmodFunSupport {f : (ι → ZMod 2) → ZMod 2} {x : ι → ZMod 2} :
    x ∈ zmodFunSupport f ↔ f x = 1 := by
  simp [zmodFunSupport_def]

lemma card_zmodFunSupport_le (f : (ι → ZMod 2) → ZMod 2) :
    (zmodFunSupport f).card ≤ 2 ^ Fintype.card ι := by
  rw [← card_zmodCube_fintype ι, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- Uniform expectation $\mathbb{E}(f) = \mathrm{wt}(f) / 2^{|\iota|}$ of
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ viewed in $\{0, 1\} \subset \mathbb{R}$. -/
def zmodExpect (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  ((zmodFunSupport f).card : ℝ) / (2 : ℝ) ^ Fintype.card ι

lemma zmodExpect_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodExpect f = ((zmodFunSupport f).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := rfl

lemma zmodExpect_nonneg (f : (ι → ZMod 2) → ZMod 2) : 0 ≤ zmodExpect f :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma zmodExpect_le_one (f : (ι → ZMod 2) → ZMod 2) : zmodExpect f ≤ 1 := by
  rw [zmodExpect_def, div_le_one (by positivity)]
  exact_mod_cast card_zmodFunSupport_le f

@[simp] lemma zmodExpect_const_zero : zmodExpect (fun _ : ι → ZMod 2 ↦ 0) = 0 := by
  simp [zmodExpect_def, zmodFunSupport_def, zero_ne_one]

@[simp] lemma zmodExpect_const_one : zmodExpect (fun _ : ι → ZMod 2 ↦ 1) = 1 := by
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [zmodExpect_def, zmodFunSupport_def, Finset.filter_true_of_mem (fun _ _ ↦ rfl),
    Finset.card_univ, card_zmodCube_fintype, Nat.cast_pow, Nat.cast_ofNat, div_self hpos]

lemma zmodWalshTransform_zero_eq_one_sub_two_mul_zmodExpect (f : (ι → ZMod 2) → ZMod 2) :
    zmodWalshTransform f 0 = 1 - 2 * zmodExpect f := by
  rw [zmodWalshTransform_zero_eq_one_sub_two_mul_prob, zmodExpect_def, zmodFunSupport_def]
  ring

lemma zmodExpect_eq_half_one_sub_walsh_zero (f : (ι → ZMod 2) → ZMod 2) :
    zmodExpect f = (1 - zmodWalshTransform f 0) / 2 := by
  rw [zmodWalshTransform_zero_eq_one_sub_two_mul_zmodExpect]; ring

lemma isZModBalanced_iff_zmodExpect_eq_half (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBalanced f ↔ zmodExpect f = 1 / 2 := by
  rw [isZModBalanced_iff, zmodWalshTransform_zero_eq_one_sub_two_mul_zmodExpect]
  constructor <;> intro h <;> linarith

/-- Uniform variance $\mathrm{Var}(f) = \mathbb{E}(f)(1 - \mathbb{E}(f))$ of a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
def zmodVar (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  zmodExpect f * (1 - zmodExpect f)

lemma zmodVar_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodVar f = zmodExpect f * (1 - zmodExpect f) := rfl

lemma zmodVar_nonneg (f : (ι → ZMod 2) → ZMod 2) : 0 ≤ zmodVar f :=
  mul_nonneg (zmodExpect_nonneg f) (sub_nonneg.mpr (zmodExpect_le_one f))

lemma four_mul_zmodVar_eq (f : (ι → ZMod 2) → ZMod 2) :
    4 * zmodVar f = 1 - zmodWalshTransform f 0 ^ 2 := by
  rw [zmodVar_def, zmodExpect_eq_half_one_sub_walsh_zero]; ring

lemma zmodVar_le_quarter (f : (ι → ZMod 2) → ZMod 2) : zmodVar f ≤ 1 / 4 := by
  linarith [four_mul_zmodVar_eq f, sq_nonneg (zmodWalshTransform f 0)]

/-- Spectral level-$k$ probability weight
$\widehat{p}_f(k) = \sum_{\mathrm{wt}(u) = k} W_f(u)^2$. -/
def zmodFourierLevelWeight (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = k),
    zmodWalshTransform f u ^ 2

lemma zmodFourierLevelWeight_def (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    zmodFourierLevelWeight f k =
      ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = k),
        zmodWalshTransform f u ^ 2 := rfl

lemma zmodFourierLevelWeight_nonneg (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    0 ≤ zmodFourierLevelWeight f k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] lemma zmodFourierLevelWeight_zero (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierLevelWeight f 0 = zmodWalshTransform f 0 ^ 2 := by
  rw [zmodFourierLevelWeight_def]
  have hfilt : (Finset.univ.filter fun u : ι → ZMod 2 ↦ hammingNorm u = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hammingNorm_eq_zero]
  rw [hfilt, Finset.sum_singleton]

lemma one_sub_zmodFourierLevelWeight_zero (f : (ι → ZMod 2) → ZMod 2) :
    1 - zmodFourierLevelWeight f 0 = 4 * zmodVar f := by
  rw [zmodFourierLevelWeight_zero, four_mul_zmodVar_eq]

/-- Total spectral level weight across all Hamming weights $0 \le k \le |\iota|$ equals $1$:
$\sum_{k = 0}^{|\iota|} \widehat{p}_f(k) = 1$. -/
theorem sum_zmodFourierLevelWeight_eq_one (f : (ι → ZMod 2) → ZMod 2) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), zmodFourierLevelWeight f k = 1 := by
  classical
  have hmaps : ∀ u ∈ (Finset.univ : Finset (ι → ZMod 2)),
      hammingNorm u ∈ Finset.range (Fintype.card ι + 1) := fun u _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hammingDist_zero_eq_hammingNorm]
    exact hammingDist_le_card_fintype
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun u ↦ zmodWalshTransform f u ^ 2)
  rw [sum_zmodWalshTransform_sq] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zmodFourierLevelWeight_def]

/-- Subset-sum representation of spectral level-$k$ probability weight:
$\widehat{p}_f(k) = \sum_{S \subseteq \iota,\, |S| = k} W_f(\chi_S)^2$. -/
theorem zmodFourierLevelWeight_eq_sum_powersetCard (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    zmodFourierLevelWeight f k =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        zmodWalshTransform f (chiVec S) ^ 2 := by
  classical
  rw [zmodFourierLevelWeight_def]
  refine Finset.sum_bij (fun u _ ↦ zmodVecSupport u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [card_zmodVecSupport_eq_hammingNorm, (Finset.mem_filter.mp hu).2]⟩
  · intro u _ v _ h
    rw [← chiVec_zmodVecSupport u, ← chiVec_zmodVecSupport v, h]
  · intro S hS
    refine ⟨chiVec S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, zmodVecSupport_chiVec S⟩
    rw [hammingNorm_chiVec, (Finset.mem_powersetCard.mp hS).2]
  · intro u _; rw [chiVec_zmodVecSupport]

/-- Spectral level-weight characterization of $m$-resiliency: $f$ is $m$-resilient if and only if
$\widehat{p}_f(k) = 0$ for every $k \le m$. -/
theorem isResilient_iff_forall_zmodFourierLevelWeight_eq_zero (m : ℕ)
    (f : (ι → ZMod 2) → ZMod 2) :
    IsResilient m f ↔ ∀ k ≤ m, zmodFourierLevelWeight f k = 0 := by
  rw [isResilient_iff]
  constructor
  · intro hres k hk
    rw [zmodFourierLevelWeight_def]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hdist : hammingDist u 0 ≤ m := by
      rw [hammingDist_zero_eq_hammingNorm, (Finset.mem_filter.mp hu).2]; exact hk
    rw [hres u hdist, sq, zero_mul]
  · intro hwt α hα
    have h0 := hwt (hammingNorm α) (by simpa [hammingDist_zero_eq_hammingNorm] using hα)
    rw [zmodFourierLevelWeight_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
    exact sq_eq_zero_iff.mp (h0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

lemma zmodFourierLevelWeight_zero_eq_one_iff_const (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierLevelWeight f 0 = 1 ↔ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = c := by
  rw [zmodFourierLevelWeight_zero, zmodWalshTransform_zero_sq_eq_one_iff]

/-- Adding a constant $c \in \mathrm{ZMod}\,2$ multiplies `BooleanFunction.zmodWalshTransform` by
`BooleanFunction.zmod2Sign c`. -/
theorem zmodWalshTransform_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2)
    (α : ι → ZMod 2) :
    zmodWalshTransform (fun x ↦ f x + c) α = zmod2Sign c * zmodWalshTransform f α := by
  simp_rw [zmodWalshTransform_apply, zmodFourier_apply, zmod2Sign_add, mul_assoc,
    mul_comm (zmod2Sign c), ← mul_assoc, ← Finset.sum_mul, mul_comm _ (zmod2Sign c)]
  ring

/-- Adding the linear form $x \mapsto c \cdot x$ shifts the frequency argument of
`BooleanFunction.zmodWalshTransform` by $c$: $W_{c \cdot x + f}(α) = W_f(c + α)$. -/
theorem zmodWalshTransform_dotProduct_add (c : ι → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (α : ι → ZMod 2) :
    zmodWalshTransform (fun x ↦ dotProduct c x + f x) α =
      zmodWalshTransform f (c + α) := by
  simp_rw [zmodWalshTransform_apply, zmodFourier_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dotProduct_comm x (c + α), add_dotProduct, dotProduct_comm x α, zmod2Sign_add, zmod2Sign_add]
  ring

/-- Disagreement-probability formula for normalized coordinate-space autocorrelation:
$C_f(\alpha) = 1 - 2\,\Pr_{x \in (\mathrm{ZMod}\,2)^\iota}[f(x) \ne f(x + \alpha)]$. -/
theorem zmodAutoCorr_eq_one_sub_two_mul_prob (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    zmodAutoCorr f α =
      1 - 2 * ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + α)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := by
  rw [zmodAutoCorr_apply, autoCorrG_eq_one_sub_two_mul_prob, card_zmodCube_fintype,
    Nat.cast_pow, Nat.cast_ofNat]

lemma zmodAutoCorr_eq_one_sub_two_mul_zmodExpect (f : (ι → ZMod 2) → ZMod 2)
    (α : ι → ZMod 2) :
    zmodAutoCorr f α = 1 - 2 * zmodExpect (fun x ↦ f x + f (x + α)) := by
  rw [zmodAutoCorr_eq_one_sub_two_mul_prob, zmodExpect_def, zmodFunSupport_def]
  have hfilt : (Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + α)) =
      Finset.univ.filter fun x : ι → ZMod 2 ↦ f x + f (x + α) = 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (f x) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (f (x + α)) with hb | hb <;>
      simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [hfilt]; ring

end SupportExpectationAndLevels

/-! ### Poisson-Summation Coset Specializations for `coordLE` -/

section PoissonCosetSpecializations

variable {ι : Type*} [Fintype ι]

private def zeroOnCoordsSubmodule (T : Finset ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ i ∈ T, w i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi]

private def zeroOnComplCoordsSubmodule (T : Finset ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {u | ∀ i ∉ T, u i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi]

private lemma euclideanDual_zeroOnCoordsSubmodule (T : Finset ι) :
    Submodule.euclideanDual (zeroOnCoordsSubmodule T) = zeroOnComplCoordsSubmodule T := by
  classical
  ext u
  rw [Submodule.mem_euclideanDual]
  change (∀ w : ι → ZMod 2, (∀ i ∈ T, w i = 0) → dotProduct w u = 0) ↔ ∀ i ∉ T, u i = 0
  constructor
  · intro h i hi
    have hw : ∀ j ∈ T, (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j = 0 := fun j hj ↦ by
      simp [show j ≠ i from fun heq ↦ hi (heq ▸ hj)]
    simpa [dotProduct_single] using h (Pi.single i 1) hw
  · intro hu w hw
    rw [dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ T <;> simp [hi, hw, hu]

private lemma natCard_zeroOnCoordsSubmodule (T : Finset ι) :
    Nat.card (zeroOnCoordsSubmodule T) = 2 ^ (Fintype.card ι - T.card) := by
  classical
  let e : zeroOnCoordsSubmodule T ≃ ({i : ι // i ∉ T} → ZMod 2) :=
    { toFun := fun w j ↦ w.1 j.1
      invFun := fun α ↦ ⟨fun i ↦ if hi : i ∈ T then 0 else α ⟨i, hi⟩, fun i hi ↦ by simp [hi]⟩
      left_inv := fun w ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ T
        · simp [hi, w.2 i hi]
        · simp [hi])
      right_inv := fun α ↦ funext fun j ↦ by simp [j.2] }
  rw [Nat.card_congr e, @Nat.card_eq_fintype_card _ Pi.instFintype, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Subspace Poisson-summation identity relating the squared Walsh sum over
$w \le \chi_{\overline{T}}$ to the normalized autocorrelation sum over $\alpha \le \chi_T$:
$\sum_{w \le \chi_{\overline{T}}} W_f(w)^2 = 2^{-|T|} \sum_{\alpha \le \chi_T} C_f(\alpha)$. -/
theorem sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq (f : (ι → ZMod 2) → ZMod 2)
    (T : Finset ι) :
    ∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE w (chiVec (complFinset T))),
        zmodWalshTransform f w ^ 2 =
      ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
          zmodAutoCorr f α := by
  have h1 : (∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE w (chiVec (complFinset T))),
      zmodWalshTransform f w ^ 2) =
      ∑ w : ι → ZMod 2, if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ ite_eq_ite_of_iff coordLE_chiVec_complFinset_iff _ _
  have h2 : (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
      zmodAutoCorr f α) =
      ∑ α : ι → ZMod 2,
        (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    classical
    exact ite_eq_ite_of_iff coordLE_chiVec_iff_forall_notMem _ _
  have hsub := sum_zmodWalshTransform_sq_submodule f (zeroOnCoordsSubmodule T)
  have hLHS_sub :
      (∑ w : ι → ZMod 2, ((zeroOnCoordsSubmodule T : Submodule (ZMod 2) (ι → ZMod 2)) :
        Set (ι → ZMod 2)).indicator (fun w ↦ zmodWalshTransform f w ^ 2) w) =
      ∑ w : ι → ZMod 2, if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0 := by
    classical
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Set.indicator_apply, SetLike.mem_coe]
    exact ite_eq_ite_of_iff Iff.rfl _ _
  have hRHS_sub :
      (∑ u : ι → ZMod 2,
        ((Submodule.euclideanDual (zeroOnCoordsSubmodule T) :
          Submodule (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).indicator (zmodAutoCorr f) u) =
      ∑ α : ι → ZMod 2,
        (by classical exact if ∀ i ∉ T, α i = 0 then zmodAutoCorr f α else 0) := by
    classical
    rw [euclideanDual_zeroOnCoordsSubmodule]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Set.indicator_apply, SetLike.mem_coe]
    exact ite_eq_ite_of_iff Iff.rfl _ _
  have hcoef : ((Nat.card (zeroOnCoordsSubmodule T) : ℝ) / (2 : ℝ) ^ Fintype.card ι) =
      ((2 : ℝ) ^ T.card)⁻¹ := by
    rw [natCard_zeroOnCoordsSubmodule, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
        (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
    rw [← hpow]; field_simp
  rw [h1, h2, ← hLHS_sub, ← hRHS_sub, ← hcoef]
  exact hsub

/-- Restriction Poisson-summation identity relating the squared Walsh sum over
$w \le \chi_{\overline{T}}$ to the average zero-frequency squared Walsh transform of subfunctions:
$\sum_{w \le \chi_{\overline{T}}} W_f(w)^2 = 2^{-(|\iota| - |T|)} \sum_\beta
W_{f|_{T, \beta}}(0)^2$. -/
theorem sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq_eq_restrict
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    ∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE w (chiVec (complFinset T))),
        zmodWalshTransform f w ^ 2 =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ β : {i : ι // i ∉ T} → ZMod 2,
          zmodWalshTransform (restrictZMod f T β) 0 ^ 2 := by
  have h1 : (∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE w (chiVec (complFinset T))),
      zmodWalshTransform f w ^ 2) =
      ∑ w : ι → ZMod 2, if ∀ i ∈ T, w i = 0 then zmodWalshTransform f w ^ 2 else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ ite_eq_ite_of_iff coordLE_chiVec_complFinset_iff _ _
  rw [h1]
  exact sum_zmodWalshTransform_sq_restrict f T

/-- Shifted-coset Poisson-summation identity relating the squared Walsh sum over $\chi_T \le w$
to the signed autocorrelation sum over $\alpha \le \chi_T$:
$\sum_{\chi_T \le w} W_f(w)^2 = 2^{-|T|} \sum_{\alpha \le \chi_T} (-1)^{\mathrm{wt}(\alpha)}
C_f(\alpha)$. -/
theorem sum_chiVec_coordLE_zmodWalshTransform_sq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    ∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE (chiVec T) w),
        zmodWalshTransform f w ^ 2 =
      ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
          (-1 : ℝ) ^ hammingNorm α * zmodAutoCorr f α := by
  classical
  let E := zeroOnCoordsSubmodule T
  have hpois := poissonSummation_f2 (zmodAutoCorr f) E (1 : ι → ZMod 2) (0 : ι → ZMod 2)
  have hmem_vadd : ∀ w : ι → ZMod 2,
      w ∈ ((1 : ι → ZMod 2) +ᵥ (E : Set (ι → ZMod 2))) ↔ coordLE (chiVec T) w := fun w ↦ by
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [chiVec_coordLE_iff_forall_mem]
      intro i hi
      simp only [vadd_eq_add, Pi.add_apply, Pi.one_apply, he i hi, add_zero]
    · intro hw
      refine ⟨1 + w, ?_, ?_⟩
      · intro i hi
        have hwi := (chiVec_coordLE_iff_forall_mem.mp hw) i hi
        simp [hwi, show (1 : ZMod 2) + 1 = 0 by decide]
      · simp [vadd_eq_add, zmod2_add_add_cancel]
  have hLHS :
      (∑ w : ι → ZMod 2,
        ((1 : ι → ZMod 2) +ᵥ (E : Set (ι → ZMod 2))).indicator
          (fun w ↦ zmod2Sign (dotProduct 0 w) * zmodFourier (zmodAutoCorr f) w) w) =
      ∑ w ∈ Finset.univ.filter (fun w : ι → ZMod 2 ↦ coordLE (chiVec T) w),
        zmodWalshTransform f w ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Set.indicator_apply, zero_dotProduct, zmod2Sign_zero, one_mul,
      ← wienerKhintchine_zmodWalshTransform]
    exact ite_eq_ite_of_iff (hmem_vadd w) _ _
  have hRHS :
      (∑ u : ι → ZMod 2,
        ((0 : ι → ZMod 2) +ᵥ ((Submodule.euclideanDual E : Submodule (ZMod 2) (ι → ZMod 2)) :
          Set (ι → ZMod 2))).indicator (fun u ↦ zmod2Sign (dotProduct 1 u) * zmodAutoCorr f u) u) =
      ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
        (-1 : ℝ) ^ hammingNorm α * zmodAutoCorr f α := by
    rw [zero_vadd, euclideanDual_zeroOnCoordsSubmodule, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Set.indicator_apply, SetLike.mem_coe]
    have hdot : zmod2Sign (dotProduct (1 : ι → ZMod 2) α) = (-1 : ℝ) ^ hammingNorm α := by
      rw [dotProduct_one_eq_natCast_hammingNorm, zmod2Sign_natCast_hammingNorm]
    rw [← hdot]
    exact ite_eq_ite_of_iff
      (show α ∈ zeroOnComplCoordsSubmodule T ↔ coordLE α (chiVec T) from
        coordLE_chiVec_iff_forall_notMem.symm) _ _
  have hcoef : ((Nat.card E : ℝ) / (2 : ℝ) ^ Fintype.card ι) = ((2 : ℝ) ^ T.card)⁻¹ := by
    dsimp [E]
    rw [natCard_zeroOnCoordsSubmodule, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
        (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
    rw [← hpow]; field_simp
  rw [hLHS, hRHS, hcoef, dotProduct_zero, zmod2Sign_zero, mul_one] at hpois
  exact hpois

end PoissonCosetSpecializations

/-! ### Coordinate Restrictions, Degeneracy, and Juntas -/

section RestrictionsAndDegeneracy

variable {ι : Type*}

/-- Coordinate restriction $f_{\mathbf{X}_T \leftarrow \alpha}(\mathbf{X}_{\overline{T}})$ fixing
the variables indexed by $T$ to $\alpha$ and leaving $\iota \setminus T$ free. -/
def restrictInZMod (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2) : ZMod 2 := by
  classical exact f fun i ↦ if hi : i ∈ T then α ⟨i, hi⟩ else y ⟨i, hi⟩

lemma restrictInZMod_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2) :
    restrictInZMod f T α y =
      by classical exact f fun i ↦ if hi : i ∈ T then α ⟨i, hi⟩ else y ⟨i, hi⟩ := rfl

lemma restrictInZMod_apply [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2) :
    restrictInZMod f T α y = f fun i ↦ if hi : i ∈ T then α ⟨i, hi⟩ else y ⟨i, hi⟩ := by
  rw [restrictInZMod_def]; congr 1; ext i; split_ifs <;> rfl

lemma restrictInZMod_eq_of_eq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2) {z : ι → ZMod 2}
    (hT : ∀ i (hi : i ∈ T), z i = α ⟨i, hi⟩) (hTc : ∀ i (hi : i ∉ T), z i = y ⟨i, hi⟩) :
    restrictInZMod f T α y = f z := by
  classical
  rw [restrictInZMod_apply]; congr 1; ext i; by_cases hi : i ∈ T <;> simp [hi, hT, hTc]

lemma restrictInZMod_eq_restrictZMod (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2) :
    restrictInZMod f T α y = restrictZMod f T y α := by
  classical
  rw [restrictInZMod_apply, restrictZMod_apply]

/-- Predicate asserting that $f$ is degenerate on the set of variables indexed by $T$:
$f_{\mathbf{X}_T \leftarrow \alpha} = f_{\mathbf{X}_T \leftarrow \beta}$ for all
$\alpha, \beta : T \to \mathrm{ZMod}\,2$. -/
def IsDegenerateOn (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : Prop :=
  ∀ α β : {i : ι // i ∈ T} → ZMod 2, restrictInZMod f T α = restrictInZMod f T β

lemma isDegenerateOn_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    IsDegenerateOn f T =
      (∀ α β : {i : ι // i ∈ T} → ZMod 2, restrictInZMod f T α = restrictInZMod f T β) := rfl

@[grind =] lemma isDegenerateOn_iff {f : (ι → ZMod 2) → ZMod 2} {T : Finset ι} :
    IsDegenerateOn f T ↔
      ∀ α β : {i : ι // i ∈ T} → ZMod 2, restrictInZMod f T α = restrictInZMod f T β := Iff.rfl

@[simp] lemma isDegenerateOn_empty (f : (ι → ZMod 2) → ZMod 2) :
    IsDegenerateOn f ∅ := by
  intro α β
  have h : α = β := funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  rw [h]

lemma isDegenerateOn_iff_eq_of_notMem {f : (ι → ZMod 2) → ZMod 2} {T : Finset ι} :
    IsDegenerateOn f T ↔ ∀ x y : ι → ZMod 2, (∀ i ∉ T, x i = y i) → f x = f y := by
  classical
  constructor
  · intro hdeg x y hxy
    have hres := congrFun (hdeg (fun i ↦ x i.1) (fun i ↦ y i.1)) (fun j ↦ x j.1)
    rw [restrictInZMod_eq_of_eq f T _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      restrictInZMod_eq_of_eq f T _ _ (fun _ _ ↦ rfl) fun i hi ↦ (hxy i hi).symm] at hres
    exact hres
  · intro hall α β
    ext y
    rw [restrictInZMod_apply, restrictInZMod_apply]
    exact hall _ _ fun i hi ↦ by simp [hi]

lemma isDegenerateOn_anti {f : (ι → ZMod 2) → ZMod 2} {S T : Finset ι}
    (hST : S ⊆ T) (hdeg : IsDegenerateOn f T) : IsDegenerateOn f S := by
  rw [isDegenerateOn_iff_eq_of_notMem] at hdeg ⊢
  exact fun x y hxy ↦ hdeg x y fun i hiT ↦ hxy i fun hiS ↦ hiT (hST hiS)

lemma isDegenerateOn_iff_forall_coordLE_shift {f : (ι → ZMod 2) → ZMod 2} {T : Finset ι} :
    IsDegenerateOn f T ↔
      ∀ γ : ι → ZMod 2, coordLE γ (chiVec T) → ∀ x : ι → ZMod 2, f (x + γ) = f x := by
  rw [isDegenerateOn_iff_eq_of_notMem]
  constructor
  · intro h γ hγ x
    refine h (x + γ) x fun i hi ↦ ?_
    have h0 := (coordLE_chiVec_iff_forall_notMem.mp hγ) i hi
    simp [h0]
  · intro h x y hxy
    have hγ : coordLE (x + y) (chiVec T) := by
      rw [coordLE_chiVec_iff_forall_notMem]
      intro i hi
      simp [hxy i hi, zmod2_add_self]
    have hfx := h (x + y) hγ y
    have hyx : y + (x + y) = x := by
      rw [add_comm x y, zmod2_add_add_cancel]
    rwa [hyx] at hfx

lemma isDegenerateOn_iff_forall_restrictZMod_const {f : (ι → ZMod 2) → ZMod 2} {T : Finset ι} :
    IsDegenerateOn f T ↔
      ∀ (β : {i : ι // i ∉ T} → ZMod 2) (x y : {i : ι // i ∈ T} → ZMod 2),
        restrictZMod f T β x = restrictZMod f T β y := by
  simp_rw [← restrictInZMod_eq_restrictZMod]
  exact ⟨fun h β x y ↦ congrFun (h x y) β, fun h α β ↦ funext fun γ ↦ h γ α β⟩

/-- Subfunction zero-frequency Walsh characterization of degeneracy: $f$ is degenerate on $T$ if
and only if $W_{f|_{T, \alpha}}(0)^2 = 1$ for every assignment $\alpha$ outside $T$. -/
theorem isDegenerateOn_iff_forall_restrictZMod_walsh_zero_sq_eq_one
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    IsDegenerateOn f T ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2, zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1 := by
  rw [isDegenerateOn_iff_forall_restrictZMod_const]
  refine forall_congr' fun α ↦ ?_
  rw [zmodWalshTransform_zero_sq_eq_one_iff]
  exact ⟨fun h ↦ ⟨restrictZMod f T α 0, fun x ↦ h x 0⟩, fun ⟨c, hc⟩ x y ↦ by rw [hc x, hc y]⟩

/-- Coordinate replacement operator $Z(T, x, y)$ setting coordinates in $T$ from $y$ and those
outside $T$ from $x$. -/
def zReplace (T : Finset ι) (x y : ι → ZMod 2) : ι → ZMod 2 :=
  fun i ↦ by classical exact if i ∈ T then y i else x i

lemma zReplace_def (T : Finset ι) (x y : ι → ZMod 2) :
    zReplace T x y = fun i ↦ by classical exact if i ∈ T then y i else x i := rfl

lemma zReplace_apply [DecidableEq ι] (T : Finset ι) (x y : ι → ZMod 2) (i : ι) :
    zReplace T x y i = if i ∈ T then y i else x i := by
  classical rw [zReplace_def]; dsimp only; split_ifs <;> rfl

@[simp] lemma zReplace_apply_mem {T : Finset ι} (x y : ι → ZMod 2) {i : ι} (hi : i ∈ T) :
    zReplace T x y i = y i := by
  classical simp [zReplace_apply, hi]

@[simp] lemma zReplace_apply_notMem {T : Finset ι} (x y : ι → ZMod 2) {i : ι} (hi : i ∉ T) :
    zReplace T x y i = x i := by
  classical simp [zReplace_apply, hi]

/-- Tal discrete derivative operator
$(D_T f)(y) = 2^{-|T|} \sum_{\beta \in \mathbb{F}_2^T} (-1)^{\mathrm{wt}(\beta) + f_\beta(y)}$. -/
def talDeriv (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (y : {i : ι // i ∉ T} → ZMod 2) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ *
    ∑ β : {i : ι // i ∈ T} → ZMod 2,
      zmod2Sign ((hammingNorm β : ZMod 2) + restrictInZMod f T β y)

lemma talDeriv_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (y : {i : ι // i ∉ T} → ZMod 2) :
    talDeriv f T y =
      ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ β : {i : ι // i ∈ T} → ZMod 2,
          zmod2Sign ((hammingNorm β : ZMod 2) + restrictInZMod f T β y) := rfl

lemma talDeriv_eq_sum_neg_one_pow (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (y : {i : ι // i ∉ T} → ZMod 2) :
    talDeriv f T y =
      ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ β : {i : ι // i ∈ T} → ZMod 2,
          (-1 : ℝ) ^ hammingNorm β * zmod2Sign (restrictInZMod f T β y) := by
  rw [talDeriv_def]; congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [zmod2Sign_add, zmod2Sign_natCast_hammingNorm]

end RestrictionsAndDegeneracy

section FiniteDegeneracyAndJunta

variable {ι : Type*} [Fintype ι]

/-- Autocorrelation characterization of degeneracy: $f$ is degenerate on $T$ if and only if
$C_f(\gamma) = 1$ for every $\gamma \le \chi_T$. -/
theorem isDegenerateOn_iff_forall_coordLE_zmodAutoCorr_eq_one
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    IsDegenerateOn f T ↔ ∀ γ : ι → ZMod 2, coordLE γ (chiVec T) → zmodAutoCorr f γ = 1 := by
  rw [isDegenerateOn_iff_forall_coordLE_shift]
  refine ⟨fun h γ hγ ↦ (zmodAutoCorr_eq_one_iff f γ).mpr fun x ↦ (h γ hγ x).symm,
    fun h γ hγ x ↦ ((zmodAutoCorr_eq_one_iff f γ).mp (h γ hγ) x).symm⟩

/-- A Boolean function $f$ is an $s$-junta if there exists $S \subseteq \iota$ with $|S| \le s$
such that $f$ is degenerate on $\overline{S}$. -/
def IsZModJunta (f : (ι → ZMod 2) → ZMod 2) (s : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ s ∧ IsDegenerateOn f (complFinset S)

lemma isZModJunta_def (f : (ι → ZMod 2) → ZMod 2) (s : ℕ) :
    IsZModJunta f s = (∃ S : Finset ι, S.card ≤ s ∧ IsDegenerateOn f (complFinset S)) := rfl

@[simp, grind =] lemma isZModJunta_iff {f : (ι → ZMod 2) → ZMod 2} {s : ℕ} :
    IsZModJunta f s ↔ ∃ S : Finset ι, S.card ≤ s ∧ IsDegenerateOn f (complFinset S) := Iff.rfl

lemma IsZModJunta.mono {f : (ι → ZMod 2) → ZMod 2} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (hf : IsZModJunta f s₁) : IsZModJunta f s₂ :=
  let ⟨S, hScard, hSdeg⟩ := hf
  ⟨S, hScard.trans hs, hSdeg⟩

end FiniteDegeneracyAndJunta

/-! ### Single-Variable and Prior Set-Variable Influence Definitions -/

section PriorInfluences

variable {ι : Type*} [Fintype ι]

/-- Influence $\mathrm{inf}_f(i) = \Pr_{x}[f(x) \ne f(x \oplus \mathbf{e}_i)]$ of variable
$X_i$ on $f$. -/
def singleVarInf (f : (ι → ZMod 2) → ZMod 2) (i : ι) : ℝ :=
  ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + singleOne i)).card : ℝ) /
    (2 : ℝ) ^ Fintype.card ι

lemma singleVarInf_def (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    singleVarInf f i =
      ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + singleOne i)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := rfl

lemma singleVarInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (i : ι) : 0 ≤ singleVarInf f i :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma singleVarInf_le_one (f : (ι → ZMod 2) → ZMod 2) (i : ι) : singleVarInf f i ≤ 1 := by
  rw [singleVarInf_def, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + singleOne i)).card ≤
      2 ^ Fintype.card ι :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_zmodCube_fintype])
  exact_mod_cast hle

/-- Autocorrelation formula for single-variable influence:
$\mathrm{inf}_f(i) = \frac{1}{2}(1 - C_f(\mathbf{e}_i))$. -/
theorem singleVarInf_eq_half_one_sub_zmodAutoCorr (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    singleVarInf f i = (1 - zmodAutoCorr f (singleOne i)) / 2 := by
  rw [zmodAutoCorr_eq_one_sub_two_mul_prob, singleVarInf_def]; ring

/-- Total individual-variable influence $\mathrm{inf}(f) = \sum_{i \in \iota} \mathrm{inf}_f(i)$. -/
def totalVarInf (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  ∑ i : ι, singleVarInf f i

lemma totalVarInf_def (f : (ι → ZMod 2) → ZMod 2) :
    totalVarInf f = ∑ i : ι, singleVarInf f i := rfl

lemma totalVarInf_nonneg (f : (ι → ZMod 2) → ZMod 2) : 0 ≤ totalVarInf f :=
  Finset.sum_nonneg fun i _ ↦ singleVarInf_nonneg f i

/-- Ben-Or and Linial set influence
$\mathcal{I}_f(T) = \Pr_{\alpha}[f_{\mathbf{X}_{\overline{T}} \leftarrow \alpha}
\text{ non-constant}]$. -/
def benOrLinialInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ := by
  classical exact
    ((Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
        ∃ x y : {i : ι // i ∈ T} → ZMod 2,
          restrictZMod f T α x ≠ restrictZMod f T α y).card : ℝ) /
      (2 : ℝ) ^ (Fintype.card ι - T.card)

lemma benOrLinialInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T = by
      classical exact
        ((Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
            ∃ x y : {i : ι // i ∈ T} → ZMod 2,
              restrictZMod f T α x ≠ restrictZMod f T α y).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card ι - T.card) := rfl

lemma benOrLinialInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    0 ≤ benOrLinialInf f T := by
  classical exact div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma benOrLinialInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T ≤ 1 := by
  classical
  rw [benOrLinialInf_def, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
      ∃ x y : {i : ι // i ∈ T} → ZMod 2,
        restrictZMod f T α x ≠ restrictZMod f T α y).card ≤
      2 ^ (Fintype.card ι - T.card) := by
    calc (Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
            ∃ x y : {i : ι // i ∈ T} → ZMod 2,
              restrictZMod f T α x ≠ restrictZMod f T α y).card
        ≤ (@Finset.univ ({i : ι // i ∉ T} → ZMod 2) _).card := Finset.card_filter_le _ _
      _ = Nat.card ({i : ι // i ∉ T} → ZMod 2) := by
            rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ = 2 ^ (Fintype.card ι - T.card) := by
            rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
              Fintype.card_subtype_compl, Fintype.card_coe]
  exact_mod_cast hle

/-- Fischer et al. / Blais set influence
$I_f(T) = \Pr_{x, y}[f(x) \ne f(Z(T, x, y))]$. -/
def blaisInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  ((Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
      f p.1 ≠ f (zReplace T p.1 p.2)).card : ℝ) /
    ((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι)

lemma blaisInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T =
      ((Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
          f p.1 ≠ f (zReplace T p.1 p.2)).card : ℝ) /
        ((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι) := rfl

lemma blaisInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : 0 ≤ blaisInf f T :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma blaisInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : blaisInf f T ≤ 1 := by
  rw [blaisInf_def, div_le_one (by positivity)]
  have hcard : Fintype.card ((ι → ZMod 2) × (ι → ZMod 2)) =
      2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [Fintype.card_prod, card_zmodCube_fintype]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])

/-- Gangopadhyay and Stănică set influence
$\mathcal{J}_f(T) = \Pr_{x}[f(x) \ne f(x \oplus \chi_T)]$. -/
def gangopadhyayStanicaInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + chiVec T)).card : ℝ) /
    (2 : ℝ) ^ Fintype.card ι

lemma gangopadhyayStanicaInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    gangopadhyayStanicaInf f T =
      ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + chiVec T)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := rfl

lemma gangopadhyayStanicaInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    0 ≤ gangopadhyayStanicaInf f T :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma gangopadhyayStanicaInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    gangopadhyayStanicaInf f T ≤ 1 := by
  rw [gangopadhyayStanicaInf_def, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ f (x + chiVec T)).card ≤
      2 ^ Fintype.card ι :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_zmodCube_fintype])
  exact_mod_cast hle

/-- Autocorrelation formula for Gangopadhyay–Stănică set influence:
$\mathcal{J}_f(T) = \frac{1}{2}(1 - C_f(\chi_T))$. -/
theorem gangopadhyayStanicaInf_eq_half_one_sub_zmodAutoCorr
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    gangopadhyayStanicaInf f T = (1 - zmodAutoCorr f (chiVec T)) / 2 := by
  rw [zmodAutoCorr_eq_one_sub_two_mul_prob, gangopadhyayStanicaInf_def]; ring

/-- Tal influence $J_f(T) = \mathbb{E}_y[(D_T f(y))^2]$. -/
def talInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
    ∑ y : {i : ι // i ∉ T} → ZMod 2, talDeriv f T y ^ 2

lemma talInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    talInf f T =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ y : {i : ι // i ∉ T} → ZMod 2, talDeriv f T y ^ 2 := rfl

lemma talInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : 0 ≤ talInf f T :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end PriorInfluences

/-! ### Canonical `ZMod 2 ↔ Bool` Spectral and Influence Bridges -/

section BoolZModBridge

/-- Map $\mathrm{ZMod}\,2 \to \mathrm{Bool}$ sending $0 \mapsto \mathrm{false}$ and
$1 \mapsto \mathrm{true}$. -/
def zmodToBool (a : ZMod 2) : Bool := a == 1

/-- Map $\mathrm{Bool} \to \mathrm{ZMod}\,2$ sending $\mathrm{false} \mapsto 0$ and
$\mathrm{true} \mapsto 1$. -/
def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma zmodToBool_zero : zmodToBool 0 = false := rfl
@[simp] lemma zmodToBool_one : zmodToBool 1 = true := rfl
@[simp] lemma boolToZMod_false : boolToZMod false = 0 := rfl
@[simp] lemma boolToZMod_true : boolToZMod true = 1 := rfl

@[simp] lemma boolToZMod_zmodToBool (a : ZMod 2) : boolToZMod (zmodToBool a) = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

@[simp] lemma zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> rfl

lemma zmod2Sign_eq_boolSign_zmodToBool (a : ZMod 2) :
    zmod2Sign a = CommunicationComplexity.boolSign (zmodToBool a) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    simp [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

lemma zmod2Sign_boolToZMod (b : Bool) :
    zmod2Sign (boolToZMod b) = CommunicationComplexity.boolSign b := by
  cases b <;> simp [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

/-- Equivalence $(\iota \to \mathrm{ZMod}\,2) \simeq (\iota \to \mathrm{Bool})$ identifying
coordinate spaces of Boolean vectors. -/
def zmodToBoolCubeEquiv {ι : Type*} : (ι → ZMod 2) ≃ (ι → Bool) where
  toFun u i := zmodToBool (u i)
  invFun x i := boolToZMod (x i)
  left_inv u := funext fun i ↦ boolToZMod_zmodToBool (u i)
  right_inv x := funext fun i ↦ zmodToBool_boolToZMod (x i)

@[simp, grind =] lemma zmodToBoolCubeEquiv_apply {ι : Type*} (u : ι → ZMod 2) (i : ι) :
    zmodToBoolCubeEquiv u i = zmodToBool (u i) := rfl

@[simp, grind =] lemma zmodToBoolCubeEquiv_symm_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    zmodToBoolCubeEquiv.symm x i = boolToZMod (x i) := rfl

/-- The $\pm 1$-valued function on $\iota \to \mathrm{Bool}$ associated to
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
def boolSignOfZMod {ι : Type*} (f : (ι → ZMod 2) → ZMod 2) (x : ι → Bool) : ℝ :=
  zmod2Sign (f (zmodToBoolCubeEquiv.symm x))

lemma boolSignOfZMod_def {ι : Type*} (f : (ι → ZMod 2) → ZMod 2) :
    boolSignOfZMod f = fun x ↦ zmod2Sign (f (zmodToBoolCubeEquiv.symm x)) := rfl

@[simp, grind =] lemma boolSignOfZMod_apply {ι : Type*} (f : (ι → ZMod 2) → ZMod 2)
    (x : ι → Bool) :
    boolSignOfZMod f x = zmod2Sign (f (zmodToBoolCubeEquiv.symm x)) := rfl

/-- `BooleanFunction.boolSignOfZMod f` takes values in $\{1, -1\}$. -/
theorem isBoolValued_boolSignOfZMod {ι : Type*} (f : (ι → ZMod 2) → ZMod 2) :
    IsBoolValued (boolSignOfZMod f) :=
  fun x ↦ zmod2Sign_eq_one_or_neg_one (f (zmodToBoolCubeEquiv.symm x))

lemma dotProduct_chiVec_eq_sum {ι : Type*} [Fintype ι]
    (u : ι → ZMod 2) (S : Finset ι) :
    dotProduct u (chiVec S) = ∑ i ∈ S, u i := by
  classical
  rw [dotProduct]
  have hsplit : (∑ i : ι, u i * chiVec S i) = ∑ i : ι, if i ∈ S then u i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]

lemma zmod2Sign_dotProduct_chiVec_eq_walshChar {ι : Type*} [Fintype ι]
    (S : Finset ι) (x : ι → Bool) :
    zmod2Sign (dotProduct (zmodToBoolCubeEquiv.symm x) (chiVec S)) = walshChar S x := by
  classical
  rw [dotProduct_chiVec_eq_sum, walshChar_def]
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zmod2Sign_add,
      zmodToBoolCubeEquiv_symm_apply, zmod2Sign_boolToZMod, ih]

/-- Bridge identifying the Walsh–Fourier coefficient of `BooleanFunction.boolSignOfZMod f` at
$S \subseteq \iota$ with `BooleanFunction.zmodWalshTransform f (chiVec S)`. -/
theorem fourierCoeff_boolSignOfZMod {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    fourierCoeff (boolSignOfZMod f) S = zmodWalshTransform f (chiVec S) := by
  classical
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, zmodWalshTransform_apply, zmodFourier_apply,
    div_eq_inv_mul]
  congr 1
  simp_rw [← zmod2Sign_dotProduct_chiVec_eq_walshChar]
  rw [show (@Finset.univ (ι → Bool) instFintypeBoolCube) = (@Finset.univ (ι → Bool) Pi.instFintype)
    by rw [Subsingleton.elim instFintypeBoolCube Pi.instFintype], sum_zmodCube_eq_pi]
  exact Fintype.sum_equiv zmodToBoolCubeEquiv.symm
    (fun x ↦ boolSignOfZMod f x *
      zmod2Sign (dotProduct (zmodToBoolCubeEquiv.symm x) (chiVec S)))
    (fun u ↦ zmod2Sign (f u) * zmod2Sign (dotProduct u (chiVec S)))
    (fun _ ↦ rfl)

/-- Bridge identifying level-$k$ spectral weight `BooleanFunction.fourierWeight` of
`BooleanFunction.boolSignOfZMod f` with `BooleanFunction.zmodFourierLevelWeight f k`. -/
theorem fourierWeight_boolSignOfZMod {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    fourierWeight k (boolSignOfZMod f) = zmodFourierLevelWeight f k := by
  rw [fourierWeight_def, zmodFourierLevelWeight_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_boolSignOfZMod]

/-- `BooleanFunction.boolSignOfZMod f` depends only on coordinates in $S$ if and only if $f$ is
degenerate on $\overline{S}$. -/
theorem dependsOnlyOn_boolSignOfZMod_iff {ι : Type*} [Fintype ι]
    (S : Finset ι) (f : (ι → ZMod 2) → ZMod 2) :
    DependsOnlyOn S (boolSignOfZMod f) ↔ IsDegenerateOn f (complFinset S) := by
  rw [dependsOnlyOn_iff, isDegenerateOn_iff_eq_of_notMem]
  constructor
  · intro h x y hxy
    have h1 := h (x := zmodToBoolCubeEquiv x) (y := zmodToBoolCubeEquiv y) fun i hi ↦ by
      have hi' : i ∉ complFinset S := by simp [hi]
      simp [hxy i hi']
    simp only [boolSignOfZMod_apply, Equiv.symm_apply_apply] at h1
    rcases zmod2_eq_zero_or_one (f x) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (f y) with hy | hy <;>
      simp [hx, hy] at h1 ⊢ <;>
      norm_num at h1
  · intro h x y hxy
    simp only [boolSignOfZMod_apply]
    congr 1
    exact h _ _ fun i hi ↦ by
      have hiS : i ∈ S := by simpa [mem_complFinset] using hi
      simp [hxy i hiS]

/-- Equivalence between `BooleanFunction.IsZModJunta f s` and the existence of a subset
$S \subseteq \iota$ of size at most $s$ on which `BooleanFunction.boolSignOfZMod f` depends. -/
theorem isZModJunta_iff_exists_dependsOnlyOn {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (s : ℕ) :
    IsZModJunta f s ↔ ∃ S : Finset ι, S.card ≤ s ∧ DependsOnlyOn S (boolSignOfZMod f) := by
  simp_rw [isZModJunta_iff, dependsOnlyOn_boolSignOfZMod_iff]

/-- Bridge identifying single-coordinate influence `BooleanFunction.coordInf` of
`BooleanFunction.boolSignOfZMod f` with `BooleanFunction.singleVarInf f i`. -/
theorem coordInf_boolSignOfZMod {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    coordInf i (boolSignOfZMod f) = singleVarInf f i := by
  classical
  have hcoord := (isBoolValued_boolSignOfZMod f).coordInf_eq_prob_ne_flipCoord i
  rw [hcoord, singleVarInf_def]
  congr 1
  have hbij : (Finset.univ.filter fun x : ι → Bool ↦
      boolSignOfZMod f x ≠ boolSignOfZMod f (flipCoord i x)).card =
      (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + singleOne i)).card := by
    refine Finset.card_bij (fun x _ ↦ zmodToBoolCubeEquiv.symm x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hflip : zmodToBoolCubeEquiv.symm (flipCoord i x) =
          zmodToBoolCubeEquiv.symm x + singleOne i := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [zmodToBoolCubeEquiv_symm_apply, flipCoord_same, Pi.add_apply,
            singleOne_apply_same]
          cases x j <;> decide
        · simp [flipCoord_of_ne x hj, hj]
      intro heq
      apply hx.2
      simp only [boolSignOfZMod_apply, hflip, heq]
    · intro x₁ _ x₂ _ h
      exact zmodToBoolCubeEquiv.symm.injective h
    · intro u hu
      refine ⟨zmodToBoolCubeEquiv u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Equiv.symm_apply_apply _ _⟩
      have hflip : zmodToBoolCubeEquiv.symm (flipCoord i (zmodToBoolCubeEquiv u)) =
          u + singleOne i := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [zmodToBoolCubeEquiv_symm_apply, flipCoord_same, zmodToBoolCubeEquiv_apply,
            Pi.add_apply, singleOne_apply_same]
          rcases zmod2_eq_zero_or_one (u j) with h | h
          · simp [h]
          · rw [h]; decide
        · simp [flipCoord_of_ne _ hj, hj]
      simp only [boolSignOfZMod_apply, Equiv.symm_apply_apply, hflip]
      intro hsign
      apply (Finset.mem_filter.mp hu).2
      rcases zmod2_eq_zero_or_one (f u) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (f (u + singleOne i)) with hb | hb <;>
        simp [ha, hb] at hsign ⊢ <;>
        norm_num at hsign
  exact congrArg Nat.cast hbij

/-- Bridge identifying total influence `BooleanFunction.totalInf` of
`BooleanFunction.boolSignOfZMod f` with `BooleanFunction.totalVarInf f`. -/
theorem totalInf_boolSignOfZMod {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) :
    totalInf (boolSignOfZMod f) = totalVarInf f := by
  rw [totalInf_def, totalVarInf_def]
  exact Finset.sum_congr rfl fun i _ ↦ coordInf_boolSignOfZMod f i

end BoolZModBridge

end Papers.arxiv_2107_08676
