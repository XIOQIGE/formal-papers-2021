module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.InformationTheory.Coding.JohnsonElias

import Mathlib.Algebra.Order.Star.Rat

/-!
# Core Definitions and Structural Identities for Weighing Matrices and Ternary Codes

This module sets up the paper-scoped definitions, ternary code bridges to
`TauCeti.maxHammingConstWeightCodeCard` and `Set.hammingMinDist`, the fundamental `(0, ±1)`
Hamming-distance identity, normal-form decompositions of weighing and conference matrices,
orthogonal arrays, and balanced weighing matrices bridged to `Finset.IsSymmetricBIBD`.

## Main declarations

* `IsZeroOneNegOneVec`, `IsZeroOneNegOneMatrix`, `toFin3`, `matrixRowCode`, `commonSupport`,
  `two_mul_hammingDist_eq`, `hammingDist_neg_right_of_dotProduct_zero`, `hammingDist_self_neg`.
* `IsWeighingMatrix`, `IsWeighingMatrix.transpose`, `isWeighingMatrix_self_iff_isHadamard`,
  `IsNormalForm`, `exists_normalForm_of_isWeighingMatrix`, `normalFormResidual`,
  `normalFormDerived`.
* `IsConferenceMatrix`, `IsConferenceMatrix.odd_sub_one`, `IsOrthogonalArray`, `rowSupport`,
  `IsBalancedWeighingMatrix`.

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Section 1 (`main.tex:124`) and Section 2 (`main.tex:127, 140-145`): weighing matrices
    $W(n, p)$, conference matrices, Hadamard matrices, normal form, residual/derived parts, and
    ternary codes over $S_3 = \{0, 1, -1\}$.
  * Section 2 (`main.tex:192-194`): orthogonal arrays $OA_\lambda(N, k, q, t)$.
  * Section 4 (`main.tex:365`): balanced weighing matrices $BW(v, k, \lambda)$.

## Formalization notes

None in definitions; Theorem `\ref{con-main}` at $n = 1$ is handled in `Prelims.lean`.
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section TernaryVectors

/-- Predicate asserting that every entry of `u : ι → ℤ` belongs to `{0, 1, -1}`. -/
def IsZeroOneNegOneVec {ι : Type*} (u : ι → ℤ) : Prop :=
  ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1

/-- Definitional unfolding of `IsZeroOneNegOneVec`. -/
theorem isZeroOneNegOneVec_def {ι : Type*} (u : ι → ℤ) :
    IsZeroOneNegOneVec u ↔ ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := Iff.rfl

@[simp]
theorem isZeroOneNegOneVec_iff {ι : Type*} {u : ι → ℤ} :
    IsZeroOneNegOneVec u ↔ ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := Iff.rfl

/-- Negating a `(0, ±1)` vector preserves `IsZeroOneNegOneVec`. -/
theorem IsZeroOneNegOneVec.neg {ι : Type*} {u : ι → ℤ} (hu : IsZeroOneNegOneVec u) :
    IsZeroOneNegOneVec (-u) := fun i ↦ by
  rcases hu i with h | h | h <;> simp [h]

/-- Mapping `{0, 1, -1} ⊆ ℤ` injectively into the canonical ternary alphabet `Fin 3`, sending
`0 ↦ 0`, `1 ↦ 1`, `-1 ↦ 2` (and off-alphabet integers to `0`). -/
def toFin3 (x : ℤ) : Fin 3 :=
  if x = 1 then 1 else if x = -1 then 2 else 0

/-- Definitional unfolding of `toFin3`. -/
theorem toFin3_def (x : ℤ) : toFin3 x = if x = 1 then 1 else if x = -1 then 2 else 0 := by
  rw [toFin3.eq_1]

@[simp] theorem toFin3_zero : toFin3 0 = 0 := by rw [toFin3_def]; decide
@[simp] theorem toFin3_one : toFin3 1 = 1 := by rw [toFin3_def]; decide
@[simp] theorem toFin3_neg_one : toFin3 (-1) = 2 := by rw [toFin3_def]; decide

/-- On `{0, 1, -1}`, `toFin3 x = 0` holds iff `x = 0`. -/
theorem toFin3_eq_zero_iff {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    toFin3 x = 0 ↔ x = 0 := by
  rcases hx with rfl | rfl | rfl <;> simp

/-- `toFin3` is injective on `{0, 1, -1}`. -/
theorem toFin3_injOn {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (h : toFin3 x = toFin3 y) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [toFin3_def]

/-- `toFin3 ∘ ·` preserves the Hamming norm of `(0, ±1)` vectors. -/
theorem hammingNorm_toFin3_comp {ι : Type*} [Fintype ι] {u : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) : hammingNorm (toFin3 ∘ u) = hammingNorm u := by
  simp only [hammingNorm, Function.comp_apply]
  congr 1; ext i; simp [toFin3_eq_zero_iff (hu i)]

/-- `toFin3 ∘ ·` preserves the Hamming distance between `(0, ±1)` vectors. -/
theorem hammingDist_toFin3_comp {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) :
    hammingDist (toFin3 ∘ u) (toFin3 ∘ v) = hammingDist u v := by
  simp only [hammingDist, Function.comp_apply]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact ⟨fun h heq ↦ h (congrArg toFin3 heq), fun h heq ↦ h (toFin3_injOn (hu i) (hv i) heq)⟩

/-- `toFin3 ∘ ·` is injective on any set of `(0, ±1)` vectors. -/
theorem toFin3_comp_injOn {ι : Type*} {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) (h : toFin3 ∘ u = toFin3 ∘ v) :
    u = v :=
  funext fun i ↦ toFin3_injOn (hu i) (hv i) (congrFun h i)

/-- Every finite code of `(0, ±1)` vectors of length `n`, constant weight `w`, and pairwise
distance at least `d` satisfies `C.card ≤ TauCeti.maxHammingConstWeightCodeCard 3 n d w`. -/
theorem card_le_maxHammingConstWeightCodeCard_of_isZeroOneNegOne {ι : Type*} [Fintype ι]
    {n d w : ℕ} {C : Finset (ι → ℤ)} (h01 : ∀ c ∈ C, IsZeroOneNegOneVec c)
    (hw : ∀ c ∈ C, hammingNorm c = w)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) (hn : Fintype.card ι = n) :
    C.card ≤ TauCeti.maxHammingConstWeightCodeCard 3 n d w := by
  classical
  let C3 : Finset (ι → Fin 3) := C.image (toFin3 ∘ ·)
  have hcard : C3.card = C.card := Finset.card_image_iff.mpr fun x hx y hy hxy ↦
    toFin3_comp_injOn (h01 x hx) (h01 y hy) hxy
  rw [← hcard]
  refine TauCeti.card_le_maxHammingConstWeightCodeCard ?_ ?_ hn (Fintype.card_fin 3)
  · intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    rw [hammingNorm_toFin3_comp (h01 c hc), hw c hc]
  · intro x' hx' y' hy' hne
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rw [hammingDist_toFin3_comp (h01 x hx) (h01 y hy)]
    exact hd x hx y hy fun heq ↦ hne (congrArg (toFin3 ∘ ·) heq)

/-- The canonical ternary code in `ι → Fin 3` formed by the rows of a `(0, ±1)` matrix `W`. -/
def matrixRowCode {m ι : Type*} [Fintype m] [Fintype ι] (W : Matrix m ι ℤ) :
    Finset (ι → Fin 3) := by
  classical exact Finset.univ.image fun i ↦ toFin3 ∘ W i

/-- Definitional unfolding of `matrixRowCode`. -/
theorem matrixRowCode_def {m ι : Type*} [Fintype m] [Fintype ι] (W : Matrix m ι ℤ) :
    matrixRowCode W = (by classical exact Finset.univ.image fun i ↦ toFin3 ∘ W i) := by
  classical rw [matrixRowCode.eq_1]

/-- Membership characterization for `matrixRowCode`. -/
@[simp]
theorem mem_matrixRowCode_iff {m ι : Type*} [Fintype m] [Fintype ι] {W : Matrix m ι ℤ}
    {c : ι → Fin 3} : c ∈ matrixRowCode W ↔ ∃ i : m, toFin3 ∘ W i = c := by
  classical simp [matrixRowCode]

/-- Common support cardinality `|{i | u i ≠ 0 ∧ v i ≠ 0}|` of two integer vectors. -/
def commonSupport {ι : Type*} [Fintype ι] (u v : ι → ℤ) : ℕ :=
  #{i | u i ≠ 0 ∧ v i ≠ 0}

/-- Definitional unfolding of `commonSupport`. -/
theorem commonSupport_def {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    commonSupport u v = #{i | u i ≠ 0 ∧ v i ≠ 0} := by
  rw [commonSupport.eq_1]

theorem commonSupport_comm {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    commonSupport u v = commonSupport v u := by
  simp only [commonSupport_def, and_comm]

@[simp]
theorem commonSupport_self {ι : Type*} [Fintype ι] (u : ι → ℤ) :
    commonSupport u u = hammingNorm u := by
  simp [commonSupport_def, hammingNorm]

@[simp]
theorem commonSupport_neg_right {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    commonSupport u (-v) = commonSupport u v := by
  simp [commonSupport_def]

theorem commonSupport_le_hammingNorm_left {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    commonSupport u v ≤ hammingNorm u := by
  rw [commonSupport_def, hammingNorm]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1

theorem commonSupport_le_hammingNorm_right {ι : Type*} [Fintype ι] (u v : ι → ℤ) :
    commonSupport u v ≤ hammingNorm v := by
  rw [commonSupport_comm]; exact commonSupport_le_hammingNorm_left v u

/-- Fundamental integer identity relating Hamming distance, Hamming weights, common support, and
inner product for `(0, ±1)` vectors:
`2 * d_H(u, v) = 2 * w(u) + 2 * w(v) - 3 * o(u, v) - u ⬝ᵥ v`. -/
theorem two_mul_hammingDist_eq {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) :
    2 * (hammingDist u v : ℤ) =
      2 * (hammingNorm u : ℤ) + 2 * (hammingNorm v : ℤ) - 3 * (commonSupport u v : ℤ) -
        u ⬝ᵥ v := by
  have h1 : (hammingDist u v : ℤ) = ∑ i : ι, if u i ≠ v i then 1 else 0 := by
    simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have h2 : (hammingNorm u : ℤ) = ∑ i : ι, if u i ≠ 0 then 1 else 0 := by
    simp only [hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have h3 : (hammingNorm v : ℤ) = ∑ i : ι, if v i ≠ 0 then 1 else 0 := by
    simp only [hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have h4 : (commonSupport u v : ℤ) = ∑ i : ι, if u i ≠ 0 ∧ v i ≠ 0 then 1 else 0 := by
    simp only [commonSupport_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  rw [h1, h2, h3, h4, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hu i with hui | hui | hui <;> rcases hv i with hvi | hvi | hvi <;>
    simp [hui, hvi]

/-- Natural-number form of `two_mul_hammingDist_eq` for orthogonal `(0, ±1)` vectors. -/
theorem two_mul_hammingDist_of_dotProduct_zero {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) (horth : u ⬝ᵥ v = 0) :
    2 * hammingDist u v = 2 * hammingNorm u + 2 * hammingNorm v - 3 * commonSupport u v := by
  have h := two_mul_hammingDist_eq hu hv
  rw [horth, sub_zero] at h
  have ho1 := commonSupport_le_hammingNorm_left u v
  have ho2 := commonSupport_le_hammingNorm_right u v
  omega

/-- For orthogonal `(0, ±1)` vectors `u, v`, `d_H(u, -v) = d_H(u, v)`. -/
theorem hammingDist_neg_right_of_dotProduct_zero {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) (horth : u ⬝ᵥ v = 0) :
    hammingDist u (-v) = hammingDist u v := by
  have h1 := two_mul_hammingDist_of_dotProduct_zero hu hv horth
  have h2 := two_mul_hammingDist_of_dotProduct_zero hu hv.neg
    (by simp [dotProduct_neg, horth])
  have hnorm : hammingNorm (-v) = hammingNorm v :=
    hammingNorm_comp (fun _ (x : ℤ) ↦ -x) (fun _ ↦ neg_injective) (fun _ ↦ neg_zero)
  have heq : 2 * hammingDist u (-v) = 2 * hammingDist u v := by
    rw [h2, hnorm, commonSupport_neg_right, ← h1]
  omega

/-- For any `(0, ±1)` vector `u`, `d_H(u, -u) = w(u)`. -/
theorem hammingDist_self_neg {ι : Type*} [Fintype ι] {u : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) : hammingDist u (-u) = hammingNorm u := by
  have h := two_mul_hammingDist_eq hu hu.neg
  have hdot : u ⬝ᵥ (-u) = -(hammingNorm u : ℤ) := by
    rw [dotProduct_neg, dotProduct]
    have hsq : ∑ i : ι, u i * u i = (hammingNorm u : ℤ) := by
      simp only [hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hu i with hui | hui | hui <;> simp [hui]
    rw [hsq]
  have hnorm : hammingNorm (-u) = hammingNorm u :=
    hammingNorm_comp (fun _ (x : ℤ) ↦ -x) (fun _ ↦ neg_injective) (fun _ ↦ neg_zero)
  rw [hnorm, commonSupport_neg_right, commonSupport_self, hdot] at h
  omega

/-- Binary Hamming distance between coordinatewise absolute values of two `(0, ±1)` vectors. -/
theorem hammingDist_abs_eq {ι : Type*} [Fintype ι] {u v : ι → ℤ}
    (hu : IsZeroOneNegOneVec u) (hv : IsZeroOneNegOneVec v) :
    hammingDist (fun i ↦ |u i|) (fun i ↦ |v i|) =
      hammingNorm u + hammingNorm v - 2 * commonSupport u v := by
  classical
  have hu_norm : hammingNorm u = #{i | u i ≠ 0 ∧ v i = 0} + commonSupport u v := by
    rw [hammingNorm, commonSupport_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hi2.2 hi1.2
  have hv_norm : hammingNorm v = #{i | u i = 0 ∧ v i ≠ 0} + commonSupport u v := by
    rw [hammingNorm, commonSupport_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hi2.1 hi1.1
  have hd : hammingDist (fun i ↦ |u i|) (fun i ↦ |v i|) =
      #{i | u i ≠ 0 ∧ v i = 0} + #{i | u i = 0 ∧ v i ≠ 0} := by
    rw [hammingDist, ← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq]
      rcases hu i with h1 | h1 | h1 <;> rcases hv i with h2 | h2 | h2 <;> simp [h1, h2]
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hi1.1 hi2.1
  omega

end TernaryVectors

section WeighingAndConference

/-- Predicate asserting that all entries of `W : Matrix m n ℤ` lie in `{0, 1, -1}`. -/
def IsZeroOneNegOneMatrix {m n : Type*} (W : Matrix m n ℤ) : Prop :=
  ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1

/-- Definitional unfolding of `IsZeroOneNegOneMatrix`. -/
theorem isZeroOneNegOneMatrix_def {m n : Type*} (W : Matrix m n ℤ) :
    IsZeroOneNegOneMatrix W ↔ ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1 := Iff.rfl

@[simp]
theorem isZeroOneNegOneMatrix_iff {m n : Type*} {W : Matrix m n ℤ} :
    IsZeroOneNegOneMatrix W ↔ ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1 := Iff.rfl

theorem IsZeroOneNegOneMatrix.row {m n : Type*} {W : Matrix m n ℤ} (hW : IsZeroOneNegOneMatrix W)
    (i : m) : IsZeroOneNegOneVec (W i) := hW i

theorem IsZeroOneNegOneMatrix.neg {m n : Type*} {W : Matrix m n ℤ} (hW : IsZeroOneNegOneMatrix W) :
    IsZeroOneNegOneMatrix (-W) := fun i j ↦ by
  rcases hW i j with h | h | h <;> simp [h]

theorem IsZeroOneNegOneMatrix.transpose {m n : Type*} {W : Matrix m n ℤ}
    (hW : IsZeroOneNegOneMatrix W) : IsZeroOneNegOneMatrix Wᵀ := fun i j ↦ hW j i

/-- A `(0, ±1)` square matrix `W : Matrix n n ℤ` is a *weighing matrix* $W(|n|, p)$ if
`W * Wᵀ = (p : ℤ) • 1`. -/
def IsWeighingMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℤ) (p : ℕ) : Prop :=
  IsZeroOneNegOneMatrix W ∧ W * Wᵀ = (p : ℤ) • (1 : Matrix n n ℤ)

/-- Definitional unfolding of `IsWeighingMatrix`. -/
theorem isWeighingMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℤ) (p : ℕ) :
    IsWeighingMatrix W p ↔ IsZeroOneNegOneMatrix W ∧ W * Wᵀ = (p : ℤ) • (1 : Matrix n n ℤ) :=
  Iff.rfl

@[simp]
theorem isWeighingMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} :
    IsWeighingMatrix W p ↔ IsZeroOneNegOneMatrix W ∧ W * Wᵀ = (p : ℤ) • (1 : Matrix n n ℤ) :=
  Iff.rfl

theorem IsWeighingMatrix.zeroOneNegOne {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) : IsZeroOneNegOneMatrix W := hW.1

theorem IsWeighingMatrix.mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) :
    W * Wᵀ = (p : ℤ) • (1 : Matrix n n ℤ) := hW.2

theorem IsWeighingMatrix.neg {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) : IsWeighingMatrix (-W) p :=
  ⟨hW.1.neg, by simp [hW.2]⟩

theorem IsWeighingMatrix.row_dotProduct_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) (i : n) :
    W i ⬝ᵥ W i = (p : ℤ) := by
  have h := congrFun (congrFun hW.2 i) i
  simpa [Matrix.mul_apply, dotProduct] using h

theorem IsWeighingMatrix.row_dotProduct_ne {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) {i j : n} (hij : i ≠ j) :
    W i ⬝ᵥ W j = 0 := by
  have h := congrFun (congrFun hW.2 i) j
  simpa [Matrix.mul_apply, dotProduct, hij] using h

theorem IsWeighingMatrix.row_hammingNorm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) (i : n) :
    hammingNorm (W i) = p := by
  have hdot := hW.row_dotProduct_self i
  have hsum : W i ⬝ᵥ W i = (hammingNorm (W i) : ℤ) := by
    simp only [dotProduct, hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hW.1 i j with h | h | h <;> simp [h]
  omega

theorem IsWeighingMatrix.weight_le_card {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) (hn : 0 < Fintype.card n) :
    p ≤ Fintype.card n := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  rw [← hW.row_hammingNorm_eq i]
  exact hammingNorm_le_card_fintype

/-- The transpose of a weighing matrix $W(n, p)$ is again $W(n, p)$ (`Wᵀ * W = p • 1`). -/
theorem IsWeighingMatrix.transpose {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) : IsWeighingMatrix Wᵀ p := by
  refine ⟨hW.1.transpose, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hzero : W = 0 := by
      ext i j
      by_contra hij
      have hnorm : hammingNorm (W i) = 0 := hW.row_hammingNorm_eq i
      have hpos : 0 < hammingNorm (W i) := by
        rw [hammingNorm_pos_iff]
        intro hrow; exact hij (congrFun hrow j)
      omega
    simp [hzero]
  · have hmul_q : (W.map (Int.cast : ℤ → ℚ)) * (Wᵀ.map (Int.cast : ℤ → ℚ)) = (p : ℚ) • 1 := by
      ext i j
      have h := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hW.2 i) j)
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
    have hq : (W.map (Int.cast : ℤ → ℚ)) * ((p : ℚ)⁻¹ • (Wᵀ.map (Int.cast : ℤ → ℚ))) = 1 := by
      rw [Matrix.mul_smul, hmul_q, smul_smul, inv_mul_cancel₀ (by positivity : (p : ℚ) ≠ 0),
        one_smul]
    have hq' := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).mp hq
    ext i j
    have hij := congrFun (congrFun hq' i) j
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
    have hpq : (p : ℚ) ≠ 0 := by positivity
    have hmul_q' : (Wᵀ.map (Int.cast : ℤ → ℚ) * W.map (Int.cast : ℤ → ℚ)) i j =
        ((Wᵀ * Wᵀᵀ) i j : ℚ) := by
      simp [Matrix.mul_apply]
    rw [hmul_q'] at hij
    have hij' : ((Wᵀ * Wᵀᵀ) i j : ℚ) = (p : ℚ) * (if i = j then 1 else 0) :=
      (inv_mul_eq_iff_eq_mul₀ hpq).mp hij
    have hij_int : (Wᵀ * Wᵀᵀ) i j = (p : ℤ) * (if i = j then 1 else 0) := by
      exact_mod_cast hij'
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hij_int

theorem IsWeighingMatrix.col_hammingNorm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {p : ℕ} (hW : IsWeighingMatrix W p) (j : n) :
    hammingNorm (fun i ↦ W i j) = p :=
  hW.transpose.row_hammingNorm_eq j

theorem IsWeighingMatrix.reindex {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e₁ e₂ : n ≃ m) {W : Matrix n n ℤ} {p : ℕ}
    (hW : IsWeighingMatrix W p) : IsWeighingMatrix (Matrix.reindex e₁ e₂ W) p := by
  refine ⟨fun i j ↦ hW.1 _ _, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Equiv.sum_comp e₂.symm (fun k ↦ W (e₁.symm i) k * W (e₁.symm j) k)]
  have h := congrFun (congrFun hW.2 (e₁.symm i)) (e₁.symm j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  simpa [e₁.symm.apply_eq_iff_eq] using h

/-- A weighing matrix of order `|n|` and weight `|n|` is equivalent to `Matrix.IsHadamard`. -/
theorem isWeighingMatrix_self_iff_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℤ) : IsWeighingMatrix W (Fintype.card n) ↔ W.IsHadamard := by
  constructor
  · intro hW
    rcases isEmpty_or_nonempty n with hne | hne
    · exact ⟨fun i _ ↦ isEmptyElim i, by ext i; exact isEmptyElim i,
        by ext i; exact isEmptyElim i⟩
    · refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_ ?_
      · have hcol : hammingNorm (fun r ↦ W r j) = Fintype.card n := hW.col_hammingNorm_eq j
        have huniv : Finset.univ.filter (fun r ↦ W r j ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ hcol
        have hmem : W i j ≠ 0 := by
          have hi : i ∈ Finset.univ.filter (fun r ↦ W r j ≠ 0) := by
            rw [huniv]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2
        rcases hW.1 i j with h | h | h
        · exact absurd h hmem
        · rw [h]; exact Unitary.mem_iff.mpr ⟨by simp, by simp⟩
        · rw [h]; exact Unitary.mem_iff.mpr ⟨by simp, by simp⟩
      · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.2
      · rw [isRegular_iff]
        have hpos : 0 < Fintype.card n := Fintype.card_pos
        have hnz : (Fintype.card n : ℤ) ≠ 0 := by omega
        exact ⟨fun _ _ h ↦ mul_left_cancel₀ hnz h, fun _ _ h ↦ mul_right_cancel₀ hnz h⟩
  · intro hH
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have hmem := Unitary.mem_iff.mp (hH.apply_mem i j)
      have hsq : W i j * W i j = 1 := by simpa using hmem.1
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hsq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose

/-- A weighing matrix `W` of order `n ≥ 1` and weight `p` is in *normal form* if the first column
starts with `n - p` zeros followed by `p` ones. -/
def IsNormalForm {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrix W p ∧ ∃ hn : 1 ≤ n,
    ∀ i : Fin n, W i ⟨0, hn⟩ = if i.val < n - p then 0 else 1

/-- Definitional unfolding of `IsNormalForm`. -/
theorem isNormalForm_def {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) :
    IsNormalForm p W ↔ IsWeighingMatrix W p ∧ ∃ hn : 1 ≤ n,
      ∀ i : Fin n, W i ⟨0, hn⟩ = if i.val < n - p then 0 else 1 := Iff.rfl

/-- Every weighing matrix of order `n ≥ 1` can be put into normal form by permuting and negating
rows. -/
theorem exists_normalForm_of_isWeighingMatrix {n p : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℤ} (hW : IsWeighingMatrix W p) :
    ∃ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      IsNormalForm p (Matrix.of fun i j ↦ s i * W (σ i) j) := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  let S0 : Finset (Fin n) := Finset.univ.filter fun i ↦ W i z0 = 0
  let S1 : Finset (Fin n) := Finset.univ.filter fun i ↦ W i z0 ≠ 0
  have hS1_card : S1.card = p := by
    simpa [S1, hammingNorm] using hW.col_hammingNorm_eq z0
  have hS0_card : S0.card = n - p := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i ↦ W i z0 = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change S0.card + S1.card = n at hsum
    omega
  have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext i
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using eq_or_ne (W i z0) 0
  let e0 : Fin (n - p) ≃ (S0 : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simp [hS0_card])).symm
  let e1 : Fin p ≃ (S1 : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simp [hS1_card])).symm
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hpn : p ≤ n := by simpa [Fintype.card_fin] using hW.weight_le_card (by simpa using hn0)
  have hnp : n - p + p = n := Nat.sub_add_cancel hpn
  have hcoe_union : ((S0 : Set (Fin n)) ∪ (S1 : Set (Fin n))) = Set.univ := by
    rw [← Finset.coe_union, hunion, Finset.coe_univ]
  let eSum : Fin (n - p) ⊕ Fin p ≃ Fin n :=
    { toFun := fun x ↦ match x with
        | Sum.inl a => (e0 a).1
        | Sum.inr b => (e1 b).1
      invFun := fun i ↦ if hi : i ∈ S0 then Sum.inl (e0.symm ⟨i, hi⟩)
        else Sum.inr (e1.symm ⟨i, by
          have := Finset.mem_univ i; rw [← hunion, Finset.mem_union] at this
          exact this.resolve_left hi⟩)
      left_inv := fun x ↦ by
        cases x with
        | inl a => simp
        | inr b =>
          have hb1 : (e1 b).1 ∈ S1 := (e1 b).2
          have hb0 : (e1 b).1 ∉ S0 := Finset.disjoint_right.mp hdisj hb1
          simp [hb0]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ S0 <;> simp [hi] }
  let eFin : Fin (n - p) ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hnp)
  let σ : Equiv.Perm (Fin n) := eFin.symm.trans eSum
  let s : Fin n → ℤ := fun i ↦ if W (σ i) z0 = 0 then 1 else W (σ i) z0
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by
    rcases hW.1 (σ i) z0 with h | h | h <;> simp [s, h]
  let W' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ s i * W (σ i) j
  refine ⟨σ, s, hs, ⟨fun i j ↦ ?_, ?_⟩, hn, fun i ↦ ?_⟩
  · change s i * W (σ i) j = 0 ∨ s i * W (σ i) j = 1 ∨ s i * W (σ i) j = -1
    rcases hs i with hsi | hsi <;> rcases hW.1 (σ i) j with hw | hw | hw <;> simp [hsi, hw]
  · ext i j
    change (∑ k : Fin n, (s i * W (σ i) k) * (s j * W (σ j) k)) =
      ((p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    calc ∑ k : Fin n, (s i * W (σ i) k) * (s j * W (σ j) k)
        = s i * s j * ∑ k : Fin n, W (σ i) k * W (σ j) k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = s i * s j * ((p : ℤ) * (if σ i = σ j then 1 else 0)) := by
          have h := congrFun (congrFun hW.2 (σ i)) (σ j)
          rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
          simp only [Matrix.transpose_apply] at h
          rw [h]
      _ = (p : ℤ) * if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst hij; rcases hs i with h | h <;> simp [h]
          · simp [hij, σ.injective.ne hij]
  · have hσ_mem : (i.val < n - p → σ i ∈ S0) ∧ (¬ i.val < n - p → σ i ∈ S1) := by
      have hi_eq : σ i = eSum (eFin.symm i) := rfl
      cases hcase : eFin.symm i with
      | inl a =>
        have hlt : i.val < n - p := by
          have hfe : eFin (eFin.symm i) = i := eFin.apply_symm_apply i
          rw [hcase] at hfe
          have hval : (eFin (Sum.inl a)).val = a.val := by simp [eFin]
          omega
        refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd hlt hnot⟩
        rw [hi_eq, hcase]
        exact (e0 a).2
      | inr b =>
        have hge : ¬ i.val < n - p := by
          have hfe : eFin (eFin.symm i) = i := eFin.apply_symm_apply i
          rw [hcase] at hfe
          have hval : (eFin (Sum.inr b)).val = n - p + b.val := by simp [eFin]
          omega
        refine ⟨fun hlt ↦ absurd hlt hge, fun _ ↦ ?_⟩
        rw [hi_eq, hcase]
        exact (e1 b).2
    change s i * W (σ i) z0 = if i.val < n - p then 0 else 1
    by_cases hlt : i.val < n - p
    · have hw0 : W (σ i) z0 = 0 := (Finset.mem_filter.mp (hσ_mem.1 hlt)).2
      simp [s, hw0, hlt]
    · have hwne : W (σ i) z0 ≠ 0 := (Finset.mem_filter.mp (hσ_mem.2 hlt)).2
      rcases hW.1 (σ i) z0 with h | h | h
      · exact absurd h hwne
      · simp [s, h, hlt]
      · simp [s, h, hlt]

/-- Residual part $R$ (`(n - p) × (n - 1)`) of a weighing matrix in normal form. -/
def normalFormResidual {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n - p)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j ↦ W ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n p)⟩
    ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- Derived part $D$ (`p × (n - 1)`) of a weighing matrix in normal form. -/
def normalFormDerived {n p : ℕ} (hp : p ≤ n) (W : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin p) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j ↦ W ⟨n - p + i.val, by omega⟩
    ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

@[simp]
theorem normalFormResidual_apply {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin (n - p)) (j : Fin (n - 1)) :
    normalFormResidual p W i j = W ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n p)⟩
      ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
  rw [normalFormResidual.eq_1]; rfl

@[simp]
theorem normalFormDerived_apply {n p : ℕ} (hp : p ≤ n) (W : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin p) (j : Fin (n - 1)) :
    normalFormDerived hp W i j = W ⟨n - p + i.val, by omega⟩
      ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
  rw [normalFormDerived.eq_1]; rfl

theorem normalFormResidual_zeroOneNegOne {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsNormalForm p W) : IsZeroOneNegOneMatrix (normalFormResidual p W) :=
  fun i j ↦ by simp only [normalFormResidual_apply]; exact hW.1.1 _ _

theorem normalFormDerived_zeroOneNegOne {n p : ℕ} (hp : p ≤ n) {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsNormalForm p W) : IsZeroOneNegOneMatrix (normalFormDerived hp W) :=
  fun i j ↦ by simp only [normalFormDerived_apply]; exact hW.1.1 _ _

private lemma sum_fin_split_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℤ) :
    ∑ j : Fin n, f j = f ⟨0, hn⟩ +
      ∑ j : Fin (n - 1), f ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
  let e : Fin (1 + (n - 1)) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg f ?_) (Finset.sum_congr rfl fun j _ ↦ congrArg f ?_)
  · ext; simp [e]
  · ext; simp [e]; omega

theorem normalFormResidual_mul_transpose {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsNormalForm p W) :
    normalFormResidual p W * (normalFormResidual p W)ᵀ =
      (p : ℤ) • (1 : Matrix (Fin (n - p)) (Fin (n - p)) ℤ) := by
  obtain ⟨hweigh, hn, hcol0⟩ := hW
  ext i k
  let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n p)⟩
  let k' : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le n p)⟩
  have hmul := congrFun (congrFun hweigh.2 i') k'
  rw [Matrix.mul_apply, sum_fin_split_zero hn] at hmul
  have hi0 : W i' ⟨0, hn⟩ = 0 := by rw [hcol0 i']; simp [i', i.isLt]
  have hk0 : W k' ⟨0, hn⟩ = 0 := by rw [hcol0 k']; simp [k', k.isLt]
  simp only [Matrix.transpose_apply, hi0, hk0, mul_zero, zero_add] at hmul
  have hik : i' = k' ↔ i = k := by simp [i', k', Fin.ext_iff]
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, i', k', hik]
    using hmul

theorem normalFormDerived_mul_transpose {n p : ℕ} (hp : p ≤ n) {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsNormalForm p W) :
    normalFormDerived hp W * (normalFormDerived hp W)ᵀ =
      (p : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) - Matrix.of (fun _ _ ↦ 1) := by
  obtain ⟨hweigh, hn, hcol0⟩ := hW
  ext i k
  let i' : Fin n := ⟨n - p + i.val, by omega⟩
  let k' : Fin n := ⟨n - p + k.val, by omega⟩
  have hmul := congrFun (congrFun hweigh.2 i') k'
  rw [Matrix.mul_apply, sum_fin_split_zero hn] at hmul
  have hi0 : W i' ⟨0, hn⟩ = 1 := by
    rw [hcol0 i']; simp [i', show ¬ (n - p + i.val < n - p) by omega]
  have hk0 : W k' ⟨0, hn⟩ = 1 := by
    rw [hcol0 k']; simp [k', show ¬ (n - p + k.val < n - p) by omega]
  simp only [Matrix.transpose_apply, hi0, hk0, mul_one] at hmul
  have hik : i' = k' ↔ i = k := by simp [i', k', Fin.ext_iff]
  have hsub : (∑ j : Fin (n - 1), W i' ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ *
      W k' ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) =
      (if i = k then (p : ℤ) else 0) - 1 := by
    simp only [Matrix.smul_apply, Matrix.one_apply, hik, smul_eq_mul, mul_ite, mul_one, mul_zero]
      at hmul
    omega
  simp only [Matrix.mul_apply, Matrix.transpose_apply, normalFormDerived_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  exact hsub

theorem normalFormResidual_mul_derived_transpose {n p : ℕ} (hp : p ≤ n)
    {W : Matrix (Fin n) (Fin n) ℤ} (hW : IsNormalForm p W) :
    normalFormResidual p W * (normalFormDerived hp W)ᵀ = 0 := by
  obtain ⟨hweigh, hn, hcol0⟩ := hW
  ext i k
  let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n p)⟩
  let k' : Fin n := ⟨n - p + k.val, by omega⟩
  have hne : i' ≠ k' := by simp [i', k', Fin.ext_iff]; omega
  have hmul := congrFun (congrFun hweigh.2 i') k'
  rw [Matrix.mul_apply, sum_fin_split_zero hn] at hmul
  have hi0 : W i' ⟨0, hn⟩ = 0 := by rw [hcol0 i']; simp [i', i.isLt]
  simp only [Matrix.transpose_apply, hi0, zero_mul, zero_add, Matrix.smul_apply, Matrix.one_apply,
    hne, ↓reduceIte, smul_eq_mul, mul_zero] at hmul
  simpa [Matrix.mul_apply, i', k'] using hmul

theorem normalFormDerived_row_hammingNorm {n p : ℕ} (hp : p ≤ n) {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsNormalForm p W) (i : Fin p) :
    hammingNorm (normalFormDerived hp W i) = p - 1 := by
  have hdiag := congrFun (congrFun (normalFormDerived_mul_transpose hp hW) i) i
  have hsum : (normalFormDerived hp W * (normalFormDerived hp W)ᵀ) i i =
      (hammingNorm (normalFormDerived hp W i) : ℤ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hammingNorm, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases normalFormDerived_zeroOneNegOne hp hW i j with h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
  rw [hsum] at hdiag
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one, Matrix.of_apply] at hdiag
  omega

/-- A square matrix `C` is a *conference matrix* if `1 ≤ |n|` and `C` is `W(|n|, |n| - 1)`. -/
def IsConferenceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℤ) : Prop :=
  1 ≤ Fintype.card n ∧ IsWeighingMatrix C (Fintype.card n - 1)

/-- Definitional unfolding of `IsConferenceMatrix`. -/
theorem isConferenceMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℤ) :
    IsConferenceMatrix C ↔ 1 ≤ Fintype.card n ∧ IsWeighingMatrix C (Fintype.card n - 1) :=
  Iff.rfl

@[simp]
theorem isConferenceMatrix_fin_succ {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    IsConferenceMatrix C ↔ IsWeighingMatrix C n := by
  simp [IsConferenceMatrix]

/-- If a conference matrix of order `n + 1` exists with `1 ≤ n`, then `Odd n`. -/
theorem IsConferenceMatrix.odd_sub_one {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C) : Odd n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨0, rfl⟩
  · have hCn : IsWeighingMatrix C n := (isConferenceMatrix_fin_succ C).mp hC
    obtain ⟨σ, s, hs, hnf⟩ := exists_normalForm_of_isWeighingMatrix (by omega : 1 ≤ n + 1) hCn
    let C' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ s i * C (σ i) j
    change IsNormalForm n C' at hnf
    let R := normalFormResidual n C'
    let D := normalFormDerived (Nat.le_succ n) C'
    have hR_mul := normalFormResidual_mul_transpose hnf
    have hD_mul := normalFormDerived_mul_transpose (Nat.le_succ n) hnf
    have hR_nz : ∀ j : Fin n, R ⟨0, by omega⟩ j ≠ 0 := by
      intro j hj0
      have hdiag := congrFun (congrFun hR_mul ⟨0, by omega⟩) ⟨0, by omega⟩
      have hsq : ∑ k : Fin n, (R ⟨0, by omega⟩ k) ^ 2 = (n : ℤ) := by
        simpa [R, Matrix.mul_apply, sq] using hdiag
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ (R ⟨0, by omega⟩ k) ^ 2)
        (Finset.mem_univ j)
      rw [hj0, zero_pow two_ne_zero, zero_add] at hsplit
      have hsum_le : ∑ k ∈ Finset.univ.erase j, (R ⟨0, by omega⟩ k) ^ 2 ≤
          ∑ _k ∈ Finset.univ.erase j, (1 : ℤ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hval := normalFormResidual_zeroOneNegOne hnf ⟨0, by omega⟩ k
        change R ⟨0, by omega⟩ k = 0 ∨ R ⟨0, by omega⟩ k = 1 ∨ R ⟨0, by omega⟩ k = -1 at hval
        rcases hval with h | h | h <;> simp [h]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at hsum_le
      omega
    have hD_no_common_zero : ∀ j : Fin n, D ⟨0, by omega⟩ j ≠ 0 ∨ D ⟨1, by omega⟩ j ≠ 0 := by
      intro j
      by_contra hboth
      push Not at hboth
      have hcol : hammingNorm (fun i : Fin (n + 1) ↦ C' i j.succ) = n :=
        hnf.1.col_hammingNorm_eq j.succ
      let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ C' i j.succ = 0
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i ↦ C' i j.succ = 0)
      have hnz : (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬ C' i j.succ = 0).card = n := hcol
      rw [hnz, Finset.card_univ, Fintype.card_fin] at hpart
      have hZ_card : Z.card = 1 := by change Z.card + n = n + 1 at hpart; omega
      let i0 : Fin (n + 1) := ⟨n + 1 - n + 0, by omega⟩
      let i1 : Fin (n + 1) := ⟨n + 1 - n + 1, by omega⟩
      have hi0_mem : i0 ∈ Z := by
        simpa [Z, D, normalFormDerived_apply, i0, Fin.succ] using hboth.1
      have hi1_mem : i1 ∈ Z := by
        simpa [Z, D, normalFormDerived_apply, i1, Fin.succ] using hboth.2
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have hlt1 : 1 < Z.card := Finset.one_lt_card.mpr ⟨i0, hi0_mem, i1, hi1_mem, hne⟩
      omega
    let S0 : Finset (Fin n) := Finset.univ.filter fun j ↦ D ⟨0, by omega⟩ j ≠ 0
    let S1 : Finset (Fin n) := Finset.univ.filter fun j ↦ D ⟨1, by omega⟩ j ≠ 0
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext j; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hD_no_common_zero j
    have hinter : S0 ∩ S1 = Finset.univ.filter fun j ↦
        D ⟨0, by omega⟩ j ≠ 0 ∧ D ⟨1, by omega⟩ j ≠ 0 := by
      ext j; simp [S0, S1]
    have hcard_ui := Finset.card_union_add_card_inter S0 S1
    rw [hunion, Finset.card_univ, Fintype.card_fin, hinter] at hcard_ui
    have hS0 : S0.card = n - 1 :=
      normalFormDerived_row_hammingNorm (Nat.le_succ n) hnf ⟨0, by omega⟩
    have hS1 : S1.card = n - 1 :=
      normalFormDerived_row_hammingNorm (Nat.le_succ n) hnf ⟨1, by omega⟩
    have hcomm : commonSupport (D ⟨0, by omega⟩) (D ⟨1, by omega⟩) = n - 2 := by
      rw [commonSupport_def]
      change (Finset.univ.filter fun j ↦ D ⟨0, by omega⟩ j ≠ 0 ∧ D ⟨1, by omega⟩ j ≠ 0).card =
        n - 2
      omega
    have hdot : D ⟨0, by omega⟩ ⬝ᵥ D ⟨1, by omega⟩ = -1 := by
      have h := congrFun (congrFun hD_mul ⟨0, by omega⟩) ⟨1, by omega⟩
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, zero_sub] at h
      exact h
    have hdist := two_mul_hammingDist_eq
      ((normalFormDerived_zeroOneNegOne (Nat.le_succ n) hnf).row ⟨0, by omega⟩)
      ((normalFormDerived_zeroOneNegOne (Nat.le_succ n) hnf).row ⟨1, by omega⟩)
    change 2 * (hammingDist (D ⟨0, by omega⟩) (D ⟨1, by omega⟩) : ℤ) =
      2 * (hammingNorm (D ⟨0, by omega⟩) : ℤ) + 2 * (hammingNorm (D ⟨1, by omega⟩) : ℤ) -
        3 * (commonSupport (D ⟨0, by omega⟩) (D ⟨1, by omega⟩) : ℤ) -
          D ⟨0, by omega⟩ ⬝ᵥ D ⟨1, by omega⟩ at hdist
    have hn0' : hammingNorm (D ⟨0, by omega⟩) = n - 1 :=
      normalFormDerived_row_hammingNorm (Nat.le_succ n) hnf ⟨0, by omega⟩
    have hn1' : hammingNorm (D ⟨1, by omega⟩) = n - 1 :=
      normalFormDerived_row_hammingNorm (Nat.le_succ n) hnf ⟨1, by omega⟩
    rw [hn0', hn1', hcomm, hdot, Int.ofNat_sub (by omega : 1 ≤ n),
      Int.ofNat_sub (by omega : 2 ≤ n)] at hdist
    have hdvd : 2 ∣ (n + 3) := by
      refine ⟨hammingDist (D ⟨0, by omega⟩) (D ⟨1, by omega⟩), ?_⟩
      omega
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k - 2, by omega⟩

end WeighingAndConference

section OrthogonalArrays

/-- An *orthogonal array* `OA_lam(|ρ|, |col|, |α|, t)`: in every `t`-column subarray, each
`t`-tuple over `α` appears in `lam` rows. -/
def IsOrthogonalArray {ρ col α : Type*} [Fintype ρ] [DecidableEq α]
    (lam t : ℕ) (A : Matrix ρ col α) : Prop :=
  ∀ (f : Fin t ↪ col) (x : Fin t → α),
    (Finset.univ.filter fun r : ρ ↦ (fun i ↦ A r (f i)) = x).card = lam

/-- Definitional unfolding of `IsOrthogonalArray`. -/
theorem isOrthogonalArray_def {ρ col α : Type*} [Fintype ρ] [DecidableEq α]
    (lam t : ℕ) (A : Matrix ρ col α) :
    IsOrthogonalArray lam t A ↔
      ∀ (f : Fin t ↪ col) (x : Fin t → α),
        (Finset.univ.filter fun r : ρ ↦ (fun i ↦ A r (f i)) = x).card = lam := Iff.rfl

@[simp]
theorem isOrthogonalArray_iff {ρ col α : Type*} [Fintype ρ] [DecidableEq α]
    {lam t : ℕ} {A : Matrix ρ col α} :
    IsOrthogonalArray lam t A ↔
      ∀ (f : Fin t ↪ col) (x : Fin t → α),
        (Finset.univ.filter fun r : ρ ↦ (fun i ↦ A r (f i)) = x).card = lam := Iff.rfl

end OrthogonalArrays

section BalancedWeighing

/-- Support of row `i` of a matrix `W` (set of columns with nonzero entry). -/
def rowSupport {v m : Type*} [Fintype m] (W : Matrix v m ℤ) (i : v) : Finset m :=
  Finset.univ.filter fun j ↦ W i j ≠ 0

/-- Definitional unfolding of `rowSupport`. -/
theorem rowSupport_def {v m : Type*} [Fintype m] (W : Matrix v m ℤ) (i : v) :
    rowSupport W i = Finset.univ.filter fun j ↦ W i j ≠ 0 := by
  rw [rowSupport.eq_1]

@[simp]
theorem mem_rowSupport_iff {v m : Type*} [Fintype m] {W : Matrix v m ℤ} {i : v} {j : m} :
    j ∈ rowSupport W i ↔ W i j ≠ 0 := by
  simp [rowSupport_def]

@[simp]
theorem card_rowSupport_eq_hammingNorm {v m : Type*} [Fintype m] (W : Matrix v m ℤ) (i : v) :
    (rowSupport W i).card = hammingNorm (W i) := by
  simp [rowSupport_def, hammingNorm]

@[simp]
theorem card_inter_rowSupport_eq_commonSupport {v m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix v m ℤ) (i j : v) :
    (rowSupport W i ∩ rowSupport W j).card = commonSupport (W i) (W j) := by
  rw [commonSupport_def]
  congr 1; ext k; simp [mem_rowSupport_iff]

/-- A weighing matrix `W : Matrix (Fin v) (Fin v) ℤ` of weight `k` is *balanced*
(`BW(v, k, l)`) if `2 ≤ v` and the supports of its rows form a symmetric `(v, k, l)`-BIBD. -/
def IsBalancedWeighingMatrix (v k l : ℕ) (W : Matrix (Fin v) (Fin v) ℤ) : Prop :=
  IsWeighingMatrix W k ∧ 2 ≤ v ∧
    (Finset.univ.image (rowSupport W)).IsSymmetricBIBD v k l

/-- Definitional unfolding of `IsBalancedWeighingMatrix`. -/
theorem isBalancedWeighingMatrix_def (v k l : ℕ) (W : Matrix (Fin v) (Fin v) ℤ) :
    IsBalancedWeighingMatrix v k l W ↔
      IsWeighingMatrix W k ∧ 2 ≤ v ∧
        (Finset.univ.image (rowSupport W)).IsSymmetricBIBD v k l := Iff.rfl

@[simp]
theorem isBalancedWeighingMatrix_iff {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ} :
    IsBalancedWeighingMatrix v k l W ↔
      IsWeighingMatrix W k ∧ 2 ≤ v ∧
        (Finset.univ.image (rowSupport W)).IsSymmetricBIBD v k l := Iff.rfl

theorem IsBalancedWeighingMatrix.isWeighingMatrix {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) :
    IsWeighingMatrix W k := hW.1

theorem IsBalancedWeighingMatrix.two_le_order {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : 2 ≤ v := hW.2.1

theorem IsBalancedWeighingMatrix.isSymmetricBIBD {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) :
    (Finset.univ.image (rowSupport W)).IsSymmetricBIBD v k l := hW.2.2

theorem IsBalancedWeighingMatrix.lambda_pos {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : 0 < l :=
  hW.isSymmetricBIBD.isBIBD.pos

theorem IsBalancedWeighingMatrix.injective_rowSupport {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) :
    Function.Injective (rowSupport W) := by
  have hcard : (Finset.univ.image (rowSupport W)).card = (Finset.univ : Finset (Fin v)).card := by
    simpa [Fintype.card_fin] using hW.isSymmetricBIBD.card_blocks
  exact fun i j hij ↦ Finset.card_image_iff.mp hcard (Finset.mem_univ i) (Finset.mem_univ j) hij

theorem IsBalancedWeighingMatrix.lt_order {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : k < v := by
  have hvpos : 0 < v := lt_of_lt_of_le Nat.zero_lt_two hW.2.1
  have hle : k ≤ v := by
    simpa [Fintype.card_fin] using hW.1.weight_le_card (by simpa [Fintype.card_fin] using hvpos)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let i0 : Fin v := ⟨0, hvpos⟩
  let i1 : Fin v := ⟨1, hW.2.1⟩
  have h01 : rowSupport W i0 = rowSupport W i1 := by
    have h0 : (rowSupport W i0).card = v := by
      rw [card_rowSupport_eq_hammingNorm, hW.1.row_hammingNorm_eq, heq]
    have h1 : (rowSupport W i1).card = v := by
      rw [card_rowSupport_eq_hammingNorm, hW.1.row_hammingNorm_eq, heq]
    have hu0 : rowSupport W i0 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using h0)
    have hu1 : rowSupport W i1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using h1)
    rw [hu0, hu1]
  have hinj := hW.injective_rowSupport h01
  simp [i0, i1, Fin.ext_iff] at hinj

theorem IsBalancedWeighingMatrix.lambda_mul_sub_one_eq {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) :
    l * (v - 1) = k * (k - 1) := by
  have hchoose := hW.isSymmetricBIBD.isBIBD.card_mul_choose_eq
  rw [hW.isSymmetricBIBD.card_blocks, Nat.choose_two_right, Nat.choose_two_right] at hchoose
  have hv_even : 2 ∣ v * (v - 1) := (Nat.even_mul_pred_self v).two_dvd
  have hk_even : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  have hmul2 := congrArg (2 * ·) hchoose
  rw [show 2 * (v * (k * (k - 1) / 2)) = v * (2 * (k * (k - 1) / 2)) by ring,
    Nat.mul_div_cancel' hk_even,
    show 2 * (l * (v * (v - 1) / 2)) = l * (2 * (v * (v - 1) / 2)) by ring,
    Nat.mul_div_cancel' hv_even] at hmul2
  have hvpos : 0 < v := lt_of_lt_of_le Nat.zero_lt_two hW.2.1
  exact Nat.eq_of_mul_eq_mul_left hvpos (by linarith)

theorem IsBalancedWeighingMatrix.commonSupport_eq {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W)
    {i j : Fin v} (hij : i ≠ j) :
    commonSupport (W i) (W j) = l := by
  rw [← card_inter_rowSupport_eq_commonSupport]
  exact hW.isSymmetricBIBD.card_inter_eq hW.lt_order
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun heq ↦ hij (hW.injective_rowSupport heq))

theorem IsBalancedWeighingMatrix.lambda_lt_weight {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : l < k := by
  have hmul := hW.lambda_mul_sub_one_eq
  have hv : 2 ≤ v := hW.2.1
  have hkv : k < v := hW.lt_order
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', zero_mul] at hmul
    have hlpos : 0 < l := hW.lambda_pos
    have hpos : 0 < l * (v - 1) := Nat.mul_pos hlpos (by omega)
    omega
  by_contra hle
  have hkl : k ≤ l := Nat.le_of_not_lt hle
  have h1 : k * k ≤ k * (v - 1) := Nat.mul_le_mul_left k (by omega)
  have h2 : k * (v - 1) ≤ l * (v - 1) := Nat.mul_le_mul_right (v - 1) hkl
  have h3 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hkpos
  omega

theorem IsBalancedWeighingMatrix.two_le_weight {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : 2 ≤ k := by
  have hl := hW.lambda_pos
  have hlk := hW.lambda_lt_weight
  omega

theorem IsBalancedWeighingMatrix.even_lambda {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) : Even l := by
  have hvpos : 0 < v := lt_of_lt_of_le Nat.zero_lt_two hW.2.1
  let i0 : Fin v := ⟨0, hvpos⟩
  let i1 : Fin v := ⟨1, hW.2.1⟩
  have hi0 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h1 := two_mul_hammingDist_of_dotProduct_zero (hW.1.1.row i0) (hW.1.1.row i1)
    (hW.1.row_dotProduct_ne hi0)
  rw [hW.1.row_hammingNorm_eq i0, hW.1.row_hammingNorm_eq i1, hW.commonSupport_eq hi0] at h1
  have hlk := hW.lambda_lt_weight
  rw [Nat.even_iff]
  omega

/-- Normalizing a balanced weighing matrix preserves `IsBalancedWeighingMatrix v k l`. -/
theorem IsBalancedWeighingMatrix.perm_negRows {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W)
    (σ : Equiv.Perm (Fin v)) {s : Fin v → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hW' : IsWeighingMatrix (Matrix.of fun i j ↦ s i * W (σ i) j) k) :
    IsBalancedWeighingMatrix v k l (Matrix.of fun i j ↦ s i * W (σ i) j) := by
  refine ⟨hW', hW.2.1, ?_⟩
  let W' : Matrix (Fin v) (Fin v) ℤ := Matrix.of fun i j ↦ s i * W (σ i) j
  have himg : Finset.univ.image (rowSupport W') = Finset.univ.image (rowSupport W) := by
    ext β
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hrow : ∀ i, rowSupport W' i = rowSupport W (σ i) := fun i ↦ by
      ext j
      rcases hs i with h | h <;> simp [W', h]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, (hrow i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by rw [hrow, σ.apply_symm_apply]⟩
  rw [himg]
  exact hW.2.2

end BalancedWeighing

end Papers.arxiv_2109_14995
