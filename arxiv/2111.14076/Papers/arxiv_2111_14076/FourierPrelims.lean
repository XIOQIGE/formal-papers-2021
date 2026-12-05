module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, Minh Quy Pham, Thang Pham,
   "Structural theorems on the distance sets over finite fields", arXiv:2111.14076,
   https://arxiv.org/abs/2111.14076. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FiniteFieldRestriction.GaussKernel
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import PaperLib.NumberTheory.MulChar.DavenportHasse

/-!
# Discrete Fourier Analysis and Quadratic Gauss Sums over Finite Fields

This module develops finite-field discrete Fourier analysis, quadratic norm and distance-set
combinatorics, and explicit quadratic Gauss sum evaluations for structural bounds on square and
zero distances in finite-field vector spaces.

## Main declarations

- **Quadratic norm, distance, and counts**: `FiniteFieldDistance.sqNorm`, `sqNorm_def`,
  `sqNorm_eq_sum_sq`, `sqNorm_zero`, `sqNorm_neg`, `sqNorm_add`, `sqNorm_sub`, `sqNorm_smul`,
  `sqNorm_snoc`, `sqNorm_fin_zero`, `FiniteFieldDistance.sqDist`, `sqDist_def`, `sqDist_self`,
  `sqDist_comm`, `sqDist_fin_zero`, `sqDist_zero_right`, `sqDist_zero_left`, `sqDist_snoc`,
  `FiniteFieldDistance.distSet`, `distSet_def`, `mem_distSet_iff`,
  `FiniteFieldDistance.pinnedDistSet`, `pinnedDistSet_def`, `mem_pinnedDistSet_iff`,
  `pinnedDistSet_subset_distSet`, `FiniteFieldDistance.sqDistCount`, `sqDistCount_def`,
  `sqDistCount_eq_card_filter_isSquare_ne_zero`, `sqDistCount_fin_zero`, `sqDistCount_empty`,
  `sqDistCount_singleton`, `FiniteFieldDistance.zeroDistCount`, `zeroDistCount_def`,
  `zeroDistCount_eq_card_filter_sqDist_eq_zero`, `zeroDistCount_fin_zero`, `zeroDistCount_empty`,
  `zeroDistCount_singleton`, `card_le_zeroDistCount`, `sqDistCount_add_zeroDistCount_le_sq`,
  `two_mul_sqDistCount_add_zeroDistCount_eq_sum_card_sqDist_eq_sq`,
  `FiniteFieldDistance.IsSquareDistSet`, `isSquareDistSet_def`, `isSquareDistSet_iff_isSquare`,
  `isSquareDistSet_iff_quadraticChar`, `sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet`,
  `card_le_one_of_fin_zero`.
- **Congruence and exponent helpers**: `FiniteFieldDistance.card_mod_four_eq_one_or_three`,
  `two_lt_card_of_ringChar_ne_two`, `four_ne_zero`,
  `ringChar_ne_two_of_card_mod_four_eq_one_or_three`, `quadraticChar_neg_one_of_mod_four_eq_one`,
  `quadraticChar_neg_one_of_mod_four_eq_three`, `rpow_nat_div_two_of_even`,
  `ofReal_rpow_nat_div_two_of_even`.
- **Quadratic Gauss sums and completing the square**:
  `FiniteFieldDistance.quadGaussSum_traceAddChar_one`, `sum_addChar_mul_sq_add_mul`,
  `quadGaussSum_traceAddChar_mul`, `quadGaussSum_pow_of_mod_four_eq_zero`,
  `quadGaussSum_pow_of_mod_four_eq_two`, `quadraticChar_neg_one_mul_quadGaussSum_pow_of_zero_three`,
  `quadraticChar_neg_one_mul_quadGaussSum_pow_of_two_or_one`, `quadGaussSum_pow_of_two_three`,
  `quadGaussSum_pow_of_zero_or_one`, `quadGaussSum_one_pow`, `quadGaussSum_traceAddChar_one_pow`.
- **Normalized discrete Fourier transform and variety pairs**: `FiniteFieldDistance.normFourier`,
  `normFourier_def`, `normFourier_zero`, `normFourier_add`, `normFourier_sub`, `normFourier_neg`,
  `normFourier_smul`, `normFourier_at_zero`, `FiniteFieldDistance.setIndicator`,
  `setIndicator_def`, `setIndicator_apply`, `setIndicator_of_mem`, `setIndicator_of_notMem`,
  `sum_setIndicator`, `norm_setIndicator_sq`, `sum_norm_setIndicator_sq`,
  `normFourier_setIndicator_at_zero`, `normFourier_inversion`, `sum_normFourier_mul_star`,
  `plancherel_normFourier`, `plancherel_normFourier_setIndicator`,
  `FiniteFieldDistance.varietyZeroSet`, `varietyZeroSet_def`, `mem_varietyZeroSet_iff`,
  `pair_sub_mem_count_eq_fourier`, `pair_mvPolynomial_sub_zero_count_eq_fourier`.
- **Witnesses**: `isSquareDistSet_witness_zmod5`, `quadGaussSum_traceAddChar_one_zmod3`,
  `quadGaussSum_traceAddChar_one_zmod5`, `quadGaussSum_traceAddChar_one_galoisField_three_two`,
  `pair_mvPolynomial_sub_zero_count_witness_zmod3`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\Delta(A)`, `\Delta_x(A)`, `\mathcal{SQ}(A)`, `\mathcal{ZR}(A)`, square distance
    set): `sqNorm`, `sqDist`, `distSet`, `pinnedDistSet`, `sqDistCount`, `zeroDistCount`,
    `IsSquareDistSet`.
  - Section 2 (`\widehat{f}`, Fourier inversion, Plancherel): `normFourier`, `setIndicator`,
    `normFourier_inversion`, `plancherel_normFourier`, `plancherel_normFourier_setIndicator`.
  - ``, ``, `\eqref{ComSqu}`, ``:
    `quadGaussSum_traceAddChar_one`, `quadGaussSum_one_pow`, `quadGaussSum_traceAddChar_one_pow`,
    `sum_addChar_mul_sq_add_mul`, `quadGaussSum_traceAddChar_mul`, `varietyZeroSet`,
    `pair_sub_mem_count_eq_fourier`, `pair_mvPolynomial_sub_zero_count_eq_fourier`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_14076.FiniteFieldDistance

open FiniteFieldRestriction (dotProd quadGaussSum)

/-! ### 1. Quadratic Norm, Distance, Distance Sets, and Square/Zero Distance Counts -/

section SqNormSemiring

variable {F : Type*} [CommSemiring F] {d : ℕ}

/-- The algebraic quadratic norm $\|x\| = \sum_{i = 1}^d x_i^2$ on $F^d$. -/
def sqNorm (x : Fin d → F) : F := dotProd x x

/-- Definitional expansion of `FiniteFieldDistance.sqNorm`. -/
theorem sqNorm_def (x : Fin d → F) : sqNorm x = dotProd x x := rfl

/-- Coordinate-sum formula for `FiniteFieldDistance.sqNorm`. -/
theorem sqNorm_eq_sum_sq (x : Fin d → F) : sqNorm x = ∑ i : Fin d, x i ^ 2 := by
  simp only [sqNorm_def, FiniteFieldRestriction.dotProd_def, sq]

@[simp, grind =] theorem sqNorm_zero : sqNorm (0 : Fin d → F) = 0 := by simp [sqNorm_def]

@[simp, grind =] theorem sqNorm_smul (c : F) (x : Fin d → F) :
    sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm_def, FiniteFieldRestriction.dotProd_smul_left,
    FiniteFieldRestriction.dotProd_smul_right, sq, mul_assoc]

@[simp, grind =] theorem sqNorm_snoc (v : Fin d → F) (t : F) :
    sqNorm (Fin.snoc v t) = sqNorm v + t ^ 2 := by
  rw [sqNorm_def, ← FiniteFieldRestriction.coordSplitEquiv_apply (F := F) (m := d) (v, t),
    FiniteFieldRestriction.dotProd_coordSplitEquiv, FiniteFieldRestriction.dotProdExt_mk,
    sqNorm_def, sq]

@[simp, grind =] theorem sqNorm_fin_zero (x : Fin 0 → F) : sqNorm x = 0 := by
  simp [sqNorm_eq_sum_sq]

/-- Expansion of `sqNorm (x + y)` via `FiniteFieldRestriction.dotProd`. -/
theorem sqNorm_add (x y : Fin d → F) :
    sqNorm (x + y) = sqNorm x + 2 * dotProd x y + sqNorm y := by
  simp only [sqNorm_def, FiniteFieldRestriction.dotProd_add_left,
    FiniteFieldRestriction.dotProd_add_right, FiniteFieldRestriction.dotProd_comm y x]; ring

end SqNormSemiring

section SqNormRing

variable {F : Type*} [CommRing F] {d : ℕ}

@[simp, grind =] theorem sqNorm_neg (x : Fin d → F) : sqNorm (-x) = sqNorm x := by simp [sqNorm_def]

/-- Expansion of `sqNorm (x - y)` via `FiniteFieldRestriction.dotProd`. -/
theorem sqNorm_sub (x y : Fin d → F) :
    sqNorm (x - y) = sqNorm x - 2 * dotProd x y + sqNorm y := by
  simp only [sqNorm_def, FiniteFieldRestriction.dotProd_sub_left,
    FiniteFieldRestriction.dotProd_sub_right, FiniteFieldRestriction.dotProd_comm y x]; ring

/-- The algebraic quadratic distance $\|x - y\| = \sum_{i = 1}^d (x_i - y_i)^2$ on $F^d$. -/
def sqDist (x y : Fin d → F) : F := sqNorm (x - y)

/-- Definitional expansion of `FiniteFieldDistance.sqDist`. -/
theorem sqDist_def (x y : Fin d → F) : sqDist x y = sqNorm (x - y) := rfl

@[simp, grind =] theorem sqDist_self (x : Fin d → F) : sqDist x x = 0 := by simp [sqDist_def]

/-- Symmetry of the algebraic quadratic distance `sqDist`. -/
theorem sqDist_comm (x y : Fin d → F) : sqDist x y = sqDist y x := by
  rw [sqDist_def, ← sqNorm_neg (x - y), neg_sub, ← sqDist_def]

@[simp, grind =] theorem sqDist_fin_zero (x y : Fin 0 → F) : sqDist x y = 0 := by simp [sqDist_def]
@[simp, grind =] theorem sqDist_zero_right (x : Fin d → F) : sqDist x 0 = sqNorm x := by
  simp [sqDist_def]
@[simp, grind =] theorem sqDist_zero_left (y : Fin d → F) : sqDist 0 y = sqNorm y := by
  simp [sqDist_def]

/-- Coordinate-splitting formula for `sqDist` on `Fin (d + 1) → F`. -/
theorem sqDist_snoc (u v : Fin d → F) (s t : F) :
    sqDist (Fin.snoc u s) (Fin.snoc v t) = sqDist u v + (s - t) ^ 2 := by
  rw [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, sqDist_def, sqNorm_eq_sum_sq]

end SqNormRing

section DistSet

variable {F : Type*} [CommRing F] [DecidableEq F] {d : ℕ}

/-- Set of quadratic distances $\Delta(A) = \{\|x - y\| : x, y \in A\}$ for $A \subseteq F^d$. -/
def distSet (A : Finset (Fin d → F)) : Finset F := (A ×ˢ A).image fun p ↦ sqDist p.1 p.2

/-- Definitional expansion of `FiniteFieldDistance.distSet`. -/
theorem distSet_def (A : Finset (Fin d → F)) :
    distSet A = (A ×ˢ A).image fun p ↦ sqDist p.1 p.2 := rfl

/-- Membership characterization for `FiniteFieldDistance.distSet`. -/
@[simp, grind =] theorem mem_distSet_iff {A : Finset (Fin d → F)} {t : F} :
    t ∈ distSet A ↔ ∃ x ∈ A, ∃ y ∈ A, sqDist x y = t := by
  simp only [distSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hxy⟩⟩

/-- Pinned quadratic distance set $\Delta_x(A) = \{\|x - a\| : a \in A\}$ for $x \in F^d$ and
$A \subseteq F^d$. -/
def pinnedDistSet (A : Finset (Fin d → F)) (x : Fin d → F) : Finset F := A.image fun a ↦ sqDist x a

/-- Definitional expansion of `FiniteFieldDistance.pinnedDistSet`. -/
theorem pinnedDistSet_def (A : Finset (Fin d → F)) (x : Fin d → F) :
    pinnedDistSet A x = A.image fun a ↦ sqDist x a := rfl

/-- Membership characterization for `FiniteFieldDistance.pinnedDistSet`. -/
@[simp, grind =] theorem mem_pinnedDistSet_iff {A : Finset (Fin d → F)} {x : Fin d → F} {t : F} :
    t ∈ pinnedDistSet A x ↔ ∃ a ∈ A, sqDist x a = t := by simp [pinnedDistSet_def]

/-- For $x \in A$, the pinned distance set $\Delta_x(A)$ is contained in $\Delta(A)$. -/
theorem pinnedDistSet_subset_distSet {A : Finset (Fin d → F)} {x : Fin d → F} (hx : x ∈ A) :
    pinnedDistSet A x ⊆ distSet A := fun _ ht ↦
  let ⟨a, ha, h⟩ := mem_pinnedDistSet_iff.mp ht; mem_distSet_iff.mpr ⟨x, hx, a, ha, h⟩

end DistSet

section SquareAndZeroCounts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Number of ordered pairs $(x, y) \in A \times A$ with nonzero square distance $\|x - y\|$. -/
def sqDistCount (A : Finset (Fin d → F)) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 1).card

/-- Definitional expansion of `FiniteFieldDistance.sqDistCount`. -/
theorem sqDistCount_def (A : Finset (Fin d → F)) :
    sqDistCount A = ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 1).card := rfl

/-- Number of ordered pairs $(x, y) \in A \times A$ with zero quadratic distance $\|x - y\| = 0$. -/
def zeroDistCount (A : Finset (Fin d → F)) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 0).card

/-- Definitional expansion of `FiniteFieldDistance.zeroDistCount`. -/
theorem zeroDistCount_def (A : Finset (Fin d → F)) :
    zeroDistCount A = ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 0).card := rfl

/-- Characterization of `sqDistCount` as pairs with nonzero square quadratic distance. -/
theorem sqDistCount_eq_card_filter_isSquare_ne_zero (A : Finset (Fin d → F)) :
    sqDistCount A =
      ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 ≠ 0 ∧ IsSquare (sqDist p.1 p.2)).card := by
  rw [sqDistCount_def]; congr 1; ext p
  simp only [Finset.mem_filter, and_congr_right_iff]; intro _
  by_cases hp : sqDist p.1 p.2 = 0
  · simp [hp]
  · rw [quadraticChar_one_iff_isSquare hp]; simp [hp]

/-- Characterization of `zeroDistCount` as pairs in $A \times A$ with `sqDist p.1 p.2 = 0`. -/
theorem zeroDistCount_eq_card_filter_sqDist_eq_zero (A : Finset (Fin d → F)) :
    zeroDistCount A = ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = 0).card := by
  rw [zeroDistCount_def]; congr 1; ext p
  simp only [Finset.mem_filter, and_congr_right_iff]; intro _; exact quadraticChar_eq_zero_iff

@[simp, grind =] theorem sqDistCount_fin_zero (A : Finset (Fin 0 → F)) : sqDistCount A = 0 := by
  rw [sqDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; simp

@[simp, grind =] theorem sqDistCount_empty : sqDistCount (∅ : Finset (Fin d → F)) = 0 := by
  simp [sqDistCount_def]

@[simp, grind =] theorem sqDistCount_singleton (x : Fin d → F) :
    sqDistCount ({x} : Finset (Fin d → F)) = 0 := by simp [sqDistCount_def]

@[simp, grind =] theorem zeroDistCount_fin_zero (A : Finset (Fin 0 → F)) :
    zeroDistCount A = A.card ^ 2 := by
  rw [zeroDistCount_eq_card_filter_sqDist_eq_zero]
  rw [show (A ×ˢ A).filter (fun p ↦ sqDist p.1 p.2 = 0) = A ×ˢ A by ext p; simp]
  rw [Finset.card_product, sq]

@[simp, grind =] theorem zeroDistCount_empty : zeroDistCount (∅ : Finset (Fin d → F)) = 0 := by
  simp [zeroDistCount_def]

@[simp, grind =] theorem zeroDistCount_singleton (x : Fin d → F) :
    zeroDistCount ({x} : Finset (Fin d → F)) = 1 := by
  rw [zeroDistCount_eq_card_filter_sqDist_eq_zero, Finset.singleton_product_singleton,
    Finset.filter_singleton]; simp [sqDist_self]

/-- Every diagonal pair $(a, a)$ with $a \in A$ has zero distance, so $|A| \le \mathcal{ZR}(A)$. -/
theorem card_le_zeroDistCount (A : Finset (Fin d → F)) : A.card ≤ zeroDistCount A := by
  rw [zeroDistCount_eq_card_filter_sqDist_eq_zero]
  refine Finset.card_le_card_of_injOn (fun a ↦ (a, a)) (fun a ha ↦ Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, sqDist_self a⟩))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)

/-- Disjointness gives $\mathcal{SQ}(A) + \mathcal{ZR}(A) \le |A|^2$. -/
theorem sqDistCount_add_zeroDistCount_le_sq (A : Finset (Fin d → F)) :
    sqDistCount A + zeroDistCount A ≤ A.card ^ 2 := by
  rw [sqDistCount_def, zeroDistCount_def, ← Finset.card_union_of_disjoint, sq,
    ← Finset.card_product]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]; intro p hp1 hp0; simp only [Finset.mem_filter] at hp1 hp0
    linarith [hp1.2, hp0.2]

/-- Over a finite field of odd characteristic,
$2\,\mathcal{SQ}(A) + \mathcal{ZR}(A) =
\sum_{r \in F} |\{(x, y) \in A \times A : \|x - y\| = r^2\}|$. -/
theorem two_mul_sqDistCount_add_zeroDistCount_eq_sum_card_sqDist_eq_sq
    (hF : ringChar F ≠ 2) (A : Finset (Fin d → F)) :
    2 * sqDistCount A + zeroDistCount A =
      ∑ r : F, ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = r ^ 2).card := by
  have hrhs :
      ∑ r : F, ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = r ^ 2).card =
        ∑ p ∈ A ×ˢ A, (Finset.univ.filter fun r : F ↦ r ^ 2 = sqDist p.1 p.2).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by simp [eq_comm]
  have hfib : ∀ p : (Fin d → F) × (Fin d → F),
      (Finset.univ.filter fun r : F ↦ r ^ 2 = sqDist p.1 p.2).card =
        (if quadraticChar F (sqDist p.1 p.2) = 1 then 2 else 0) +
          (if quadraticChar F (sqDist p.1 p.2) = 0 then 1 else 0) := fun p ↦ by
    have hZ : ((Finset.univ.filter fun r : F ↦ r ^ 2 = sqDist p.1 p.2).card : ℤ) =
        quadraticChar F (sqDist p.1 p.2) + 1 := by
      have hset : {r : F | r ^ 2 = sqDist p.1 p.2}.toFinset =
          Finset.univ.filter fun r : F ↦ r ^ 2 = sqDist p.1 p.2 := by ext r; simp
      rw [← hset]; exact quadraticChar_card_sqrts hF (sqDist p.1 p.2)
    by_cases hp0 : sqDist p.1 p.2 = 0
    · have hχ : quadraticChar F (sqDist p.1 p.2) = 0 := quadraticChar_eq_zero_iff.mpr hp0
      rw [hχ] at hZ ⊢; simp only [zero_add, Nat.cast_eq_one] at hZ; simp [hZ]
    · rcases quadraticChar_dichotomy hp0 with hχ | hχ
      · rw [hχ] at hZ ⊢; simp only [ite_true, one_ne_zero, ite_false, add_zero]; omega
      · rw [hχ] at hZ ⊢; simp only [Int.reduceNeg, reduceCtorEq, ite_false, add_zero]; omega
  rw [hrhs, Finset.sum_congr rfl (fun p _ ↦ hfib p), Finset.sum_add_distrib,
    sqDistCount_def, zeroDistCount_def, Finset.card_filter, Finset.card_filter, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

end SquareAndZeroCounts

section SquareDistSet

/-- A subset $A \subseteq F^d$ is a square distance set if every pairwise quadratic distance
$\|x - y\|$ ($x, y \in A$) is either zero or a square in $F$. -/
def IsSquareDistSet {F : Type*} [CommRing F] {d : ℕ} (A : Finset (Fin d → F)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, sqDist x y = 0 ∨ IsSquare (sqDist x y)

/-- Definitional expansion of `FiniteFieldDistance.IsSquareDistSet`. -/
theorem isSquareDistSet_def {F : Type*} [CommRing F] {d : ℕ} (A : Finset (Fin d → F)) :
    IsSquareDistSet A ↔ ∀ x ∈ A, ∀ y ∈ A, sqDist x y = 0 ∨ IsSquare (sqDist x y) := Iff.rfl

/-- `IsSquareDistSet A` is equivalent to every pairwise quadratic distance being a square. -/
@[simp, grind =] theorem isSquareDistSet_iff_isSquare {F : Type*} [CommRing F] {d : ℕ}
    (A : Finset (Fin d → F)) :
    IsSquareDistSet A ↔ ∀ x ∈ A, ∀ y ∈ A, IsSquare (sqDist x y) := by
  rw [isSquareDistSet_def]
  exact ⟨fun h x hx y hy ↦ (h x hx y hy).elim (fun h0 ↦ h0 ▸ IsSquare.zero) id,
    fun h x hx y hy ↦ Or.inr (h x hx y hy)⟩

/-- Characterization of `IsSquareDistSet` via the quadratic character over a finite field. -/
theorem isSquareDistSet_iff_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (A : Finset (Fin d → F)) :
    IsSquareDistSet A ↔ ∀ x ∈ A, ∀ y ∈ A,
      quadraticChar F (sqDist x y) = 1 ∨ quadraticChar F (sqDist x y) = 0 := by
  rw [isSquareDistSet_def]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rcases h x hx y hy with h0 | hsq
    · exact Or.inr (quadraticChar_eq_zero_iff.mpr h0)
    · by_cases h0 : sqDist x y = 0
      · exact Or.inr (quadraticChar_eq_zero_iff.mpr h0)
      · exact Or.inl ((quadraticChar_one_iff_isSquare h0).mpr hsq)
  · rcases h x hx y hy with h1 | h0
    · by_cases hxy : sqDist x y = 0
      · exact Or.inl hxy
      · exact Or.inr ((quadraticChar_one_iff_isSquare hxy).mp h1)
    · exact Or.inl (quadraticChar_eq_zero_iff.mp h0)

/-- For a square distance set $A \subseteq F^d$, $\mathcal{SQ}(A) + \mathcal{ZR}(A) = |A|^2$. -/
theorem sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} {A : Finset (Fin d → F)} (hA : IsSquareDistSet A) :
    sqDistCount A + zeroDistCount A = A.card ^ 2 := by
  have hχ := (isSquareDistSet_iff_quadraticChar A).mp hA
  rw [sqDistCount_def, zeroDistCount_def, ← Finset.card_union_of_disjoint]
  · have hunion :
        ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 1) ∪
            ((A ×ˢ A).filter fun p ↦ quadraticChar F (sqDist p.1 p.2) = 0) = A ×ˢ A := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h0 ↦ h0.1), fun ⟨hx, hy⟩ ↦
        (hχ p.1 hx p.2 hy).elim (fun h1 ↦ Or.inl ⟨⟨hx, hy⟩, h1⟩) (fun h0 ↦ Or.inr ⟨⟨hx, hy⟩, h0⟩)⟩
    rw [hunion, Finset.card_product, sq]
  · rw [Finset.disjoint_left]; intro p hp1 hp0; simp only [Finset.mem_filter] at hp1 hp0
    linarith [hp1.2, hp0.2]

/-- Any subset of the zero-dimensional space `Fin 0 → F` has cardinality at most `1`. -/
theorem card_le_one_of_fin_zero {F : Type*} (A : Finset (Fin 0 → F)) : A.card ≤ 1 :=
  Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b

end SquareDistSet

/-! ### 2. Finite-Field Odd-Characteristic Congruence and Exponent Helpers -/

section OddCharHelpers

/-- Any finite field of odd characteristic has cardinality congruent to `1` or `3` modulo `4`. -/
theorem card_mod_four_eq_one_or_three {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF; omega

/-- Any finite field of odd characteristic has strictly more than `2` elements. -/
theorem two_lt_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 2 < Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF; omega

/-- Over any domain of characteristic not equal to `2`, the element `4` is nonzero. -/
theorem four_ne_zero {F : Type*} [Ring F] [IsDomain F] (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)

/-- A finite field whose cardinality is `1` or `3` modulo `4` has odd characteristic. -/
theorem ringChar_ne_two_of_card_mod_four_eq_one_or_three {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2; have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2; omega

/-- When `|F| % 4 = 1`, `-1` is a square in `F` and `quadraticChar F (-1) = 1`. -/
theorem quadraticChar_neg_one_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inl hmod)),
    ZMod.χ₄_nat_one_mod_four hmod]

/-- When `|F| % 4 = 3`, `-1` is a non-square in `F` and `quadraticChar F (-1) = -1`. -/
theorem quadraticChar_neg_one_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hmod)),
    ZMod.χ₄_nat_three_mod_four hmod]

/-- Real half-integer power reduction `x ^ ((n : ℝ) / 2) = x ^ (n / 2)` for even `n`. -/
theorem rpow_nat_div_two_of_even (x : ℝ) {n : ℕ} (hn : Even n) :
    x ^ ((n : ℝ) / 2) = x ^ (n / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (((k + k : ℕ) : ℝ) / 2) = (k : ℝ) by push_cast; ring,
    show (k + k) / 2 = k by omega, Real.rpow_natCast]

/-- Complex cast of a real half-integer power for even `n`. -/
theorem ofReal_rpow_nat_div_two_of_even (x : ℝ) {n : ℕ} (hn : Even n) :
    ((x ^ ((n : ℝ) / 2) : ℝ) : ℂ) = (x : ℂ) ^ (n / 2) := by
  rw [rpow_nat_div_two_of_even x hn, Complex.ofReal_pow]

end OddCharHelpers

/-! ### 3. Explicit Quadratic Gauss Sums, Powers, and Completing the Square -/

section TraceGaussSum

private lemma normLift_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] (hp : p ≠ 2) :
    (quadraticChar (ZMod p)).normLift F = quadraticChar F := by
  have hF : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  have hprim : (quadraticChar (ZMod p)).normLift F ≠ 1 :=
    MulChar.normLift_ne_one_iff.mpr (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))
  have hquad : ((quadraticChar (ZMod p)).normLift F).IsQuadratic :=
    MulChar.isQuadratic_normLift_iff.mpr (quadraticChar_isQuadratic (ZMod p))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have pow_nat_of_mem : ∀ u : Fˣ, ∃ k : ℕ, g ^ k = u := fun u ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hm_pos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hm_pos.ne')]
    exact zpow_mod_orderOf g m
  have hgen : ∀ χ : MulChar F ℤ, χ ≠ 1 → χ (g : F) ≠ 1 := fun χ hne h1 ↦ hne <| by
    ext u; obtain ⟨k, hk⟩ := pow_nat_of_mem u
    rw [← hk, MulChar.one_apply_coe, Units.val_pow_eq_pow_val, map_pow, h1, one_pow]
  have hval_lift : ((quadraticChar (ZMod p)).normLift F) (g : F) = -1 := by
    rcases hquad (g : F) with h0 | h1 | hneg
    · rw [MulChar.normLift_apply, quadraticChar_eq_zero_iff] at h0
      exact absurd h0 (Algebra.norm_ne_zero_iff.mpr g.ne_zero)
    · exact absurd h1 (hgen _ hprim)
    · exact hneg
  have hval_F : quadraticChar F (g : F) = -1 :=
    (or_iff_right (hgen _ (quadraticChar_ne_one hF))).mp (quadraticChar_dichotomy g.ne_zero)
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨k, hk⟩ := pow_nat_of_mem u
  rw [← hk, Units.val_pow_eq_pow_val, map_pow, map_pow, hval_lift, hval_F]

private lemma quadGaussSum_traceAddChar_one_aux {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [alg : Algebra (ZMod p) F] {ℓ : ℕ} (hp : p ≠ 2)
    (hcard : Fintype.card F = p ^ ℓ) :
    quadGaussSum (FiniteField.traceAddChar p F) 1 =
      if p % 4 = 1 then (-1 : ℂ) ^ (ℓ - 1) * (Real.sqrt (Fintype.card F) : ℂ)
      else (-1 : ℂ) ^ (ℓ - 1) * Complex.I ^ ℓ * (Real.sqrt (Fintype.card F) : ℂ) := by
  classical
  have halg : alg = ZMod.algebra F p := Subsingleton.elim _ _
  have hF : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  let χp : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let χF : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hψ_ne : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    simpa only [AddChar.mulShift_one] using (ZMod.isPrimitive_stdAddChar p) one_ne_zero
  have hDH := MulChar.gaussSum_normLift_traceLift (E := F) (χ := χp)
    (ψ := ZMod.stdAddChar (N := p)) (Or.inr hψ_ne)
  have hG_lhs : gaussSum (χp.normLift F) ((ZMod.stdAddChar (N := p)).traceLift F) =
      quadGaussSum (FiniteField.traceAddChar p F) 1 := by
    rw [MulChar.normLift_ringHomComp, normLift_quadraticChar_eq p hp,
      show (ZMod.stdAddChar (N := p)).traceLift F = FiniteField.traceAddChar p F from by
        cases halg; ext x; rw [AddChar.traceLift_apply, FiniteField.traceAddChar_apply]]
    simpa [χF, AddChar.mulShift_one] using (FiniteFieldRestriction.quadGaussSum_eq_gaussSum hF
      (FiniteField.isPrimitive_traceAddChar p F) one_ne_zero).symm
  have hG_base : gaussSum χp (ZMod.stdAddChar (N := p)) =
      Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
    rw [show gaussSum χp (ZMod.stdAddChar (N := p)) = ZMod.quadGaussSum 1 p from
        ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp,
      ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd]
  have hfin : Module.finrank (ZMod p) F = ℓ := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_zmod, ← Fintype.card_eq_nat_card, hcard] at hnat
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hnat.symm
  have hsqrt_pow :
      (Real.sqrt p : ℂ) ^ Module.finrank (ZMod p) F = (Real.sqrt (Fintype.card F) : ℂ) := by
    rw [← Complex.ofReal_pow, hfin, hcard, Nat.cast_pow]; congr 1
    exact ((Real.sqrt_eq_iff_eq_sq (pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Real.sqrt_nonneg p) _)).mpr (by
        rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)])).symm
  rw [hG_lhs, hG_base, mul_pow, hsqrt_pow, hfin] at hDH
  change quadGaussSum (FiniteField.traceAddChar p F) 1 = _; rw [hDH]
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hp_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp_cases with hp1 | hp3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h), show (p - 1) / 2 % 2 = 0 by omega,
      pow_zero, one_pow, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), show (p - 1) / 2 % 2 = 1 by omega,
      pow_one, mul_assoc]

/-- Explicit evaluation of `quadGaussSum (FiniteField.traceAddChar p F) 1` over a finite field `F`
of odd characteristic `p` and cardinality `|F| = p ^ ℓ`:
`G₁ = (-1) ^ (ℓ - 1) * √|F|` if `p ≡ 1 (mod 4)`, and
`G₁ = (-1) ^ (ℓ - 1) * i ^ ℓ * √|F|` if `p ≡ 3 (mod 4)`. -/
theorem quadGaussSum_traceAddChar_one {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {ℓ : ℕ} (hp : p ≠ 2) (hcard : Fintype.card F = p ^ ℓ) :
    quadGaussSum (FiniteField.traceAddChar p F) 1 =
      if p % 4 = 1 then (-1 : ℂ) ^ (ℓ - 1) * (Real.sqrt (Fintype.card F) : ℂ)
      else (-1 : ℂ) ^ (ℓ - 1) * Complex.I ^ ℓ * (Real.sqrt (Fintype.card F) : ℂ) :=
  @quadGaussSum_traceAddChar_one_aux F _ _ p _ _ (ZMod.algebra F p) ℓ hp hcard

end TraceGaussSum

section CompleteSquareAndPowers

/-- For `n ≡ 0 (mod 4)` and any primitive additive character `e` over a finite field of odd
characteristic, `quadGaussSum e 1 ^ n = |F| ^ (n / 2)`. -/
theorem quadGaussSum_pow_of_mod_four_eq_zero {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {n : ℕ} (hn : n % 4 = 0) :
    quadGaussSum e 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [show 4 * k / 2 = 2 * k by omega, pow_mul,
    FiniteFieldRestriction.quadGaussSum_pow_four hF he one_ne_zero, ← pow_mul]

section WithDecidableEq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Complete-the-square identity for a quadratic exponential sum with an arbitrary primitive
additive character `e : AddChar F ℂ` over a finite field of odd characteristic:
`∑ s : F, e (a * s ^ 2 + b * s) = quadraticChar F a * quadGaussSum e 1 * e (-(b ^ 2 / (4 * a)))`
for every `a ≠ 0` and `b : F`. -/
theorem sum_addChar_mul_sq_add_mul (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ s : F, e (a * s ^ 2 + b * s) =
      (quadraticChar F a : ℂ) * quadGaussSum e 1 * e (-(b ^ 2 / (4 * a))) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have hsq : ∀ s : F, a * s ^ 2 + b * s = a * (s + b / (2 * a)) ^ 2 + -(b ^ 2 / (4 * a)) :=
    fun s ↦ by field_simp [h2, h4, ha]; ring
  have hshift : ∑ s : F, e (a * (s + b / (2 * a)) ^ 2) = quadGaussSum e a := by
    rw [FiniteFieldRestriction.quadGaussSum_def]
    exact Equiv.sum_comp (Equiv.addRight (b / (2 * a))) (fun t : F ↦ e (a * t ^ 2))
  calc ∑ s : F, e (a * s ^ 2 + b * s)
      = ∑ s : F, e (a * (s + b / (2 * a)) ^ 2) * e (-(b ^ 2 / (4 * a))) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hsq s, e.map_add_eq_mul]
    _ = (∑ s : F, e (a * (s + b / (2 * a)) ^ 2)) * e (-(b ^ 2 / (4 * a))) :=
        (Finset.sum_mul _ _ _).symm
    _ = (quadraticChar F a : ℂ) * quadGaussSum e 1 * e (-(b ^ 2 / (4 * a))) := by
        rw [hshift, FiniteFieldRestriction.quadGaussSum_eq_quadraticChar_mul hF he ha]

/-- Complete-the-square identity specialized to `FiniteField.traceAddChar p F`. -/
theorem quadGaussSum_traceAddChar_mul (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    {a : F} (ha : a ≠ 0) (b : F) :
    ∑ s : F, FiniteField.traceAddChar p F (a * s ^ 2 + b * s) =
      (quadraticChar F a : ℂ) * quadGaussSum (FiniteField.traceAddChar p F) 1 *
        FiniteField.traceAddChar p F (-(b ^ 2 / (4 * a))) :=
  sum_addChar_mul_sq_add_mul (by rwa [ringChar.eq F p])
    (FiniteField.isPrimitive_traceAddChar p F) ha b

/-- For `n ≡ 2 (mod 4)` and any primitive additive character `e` over a finite field of odd
characteristic, `quadGaussSum e 1 ^ n = quadraticChar F (-1) * |F| ^ (n / 2)`. -/
theorem quadGaussSum_pow_of_mod_four_eq_two (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {n : ℕ} (hn : n % 4 = 2) :
    quadGaussSum e 1 ^ n = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) ^ (n / 2) := by
  conv_lhs =>
    rw [show n = 4 * (n / 4) + 2 by omega, pow_add, pow_mul,
      FiniteFieldRestriction.quadGaussSum_pow_four hF he one_ne_zero,
      FiniteFieldRestriction.quadGaussSum_sq hF he one_ne_zero]
  rw [show n / 2 = 2 * (n / 4) + 1 by omega, pow_add, pow_one, ← pow_mul]; ring

/-- When `n ≡ 0 (mod 4)` and `|F| ≡ 3 (mod 4)`,
`quadraticChar F (-1) * quadGaussSum e 1 ^ n = -(|F| ^ (n / 2))`. -/
theorem quadraticChar_neg_one_mul_quadGaussSum_pow_of_zero_three {e : AddChar F ℂ}
    (he : e.IsPrimitive) {n : ℕ} (hn : n % 4 = 0) (hq : Fintype.card F % 4 = 3) :
    (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ n = -((Fintype.card F : ℂ) ^ (n / 2)) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  rw [quadGaussSum_pow_of_mod_four_eq_zero hF he hn, quadraticChar_neg_one_of_mod_four_eq_three hq]
  simp

/-- When `n ≡ 2 (mod 4)`, or `n ≡ 0 (mod 4)` and `|F| ≡ 1 (mod 4)`,
`quadraticChar F (-1) * quadGaussSum e 1 ^ n = |F| ^ (n / 2)`. -/
theorem quadraticChar_neg_one_mul_quadGaussSum_pow_of_two_or_one (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {n : ℕ}
    (hcase : n % 4 = 2 ∨ (n % 4 = 0 ∧ Fintype.card F % 4 = 1)) :
    (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2) := by
  rcases hcase with hn2 | ⟨hn0, hq1⟩
  · rw [quadGaussSum_pow_of_mod_four_eq_two hF he hn2, ← mul_assoc]
    have hsq : ((quadraticChar F (-1) : ℂ)) * (quadraticChar F (-1) : ℂ) = 1 := by
      have hz : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
      rw [← sq]; exact_mod_cast hz
    rw [hsq, one_mul]
  · rw [quadGaussSum_pow_of_mod_four_eq_zero hF he hn0,
      quadraticChar_neg_one_of_mod_four_eq_one hq1]; simp

end WithDecidableEq

/-- When `n ≡ 2 (mod 4)` and `|F| ≡ 3 (mod 4)`, `quadGaussSum e 1 ^ n = -(|F| ^ (n / 2))`. -/
theorem quadGaussSum_pow_of_two_three {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ}
    (he : e.IsPrimitive) {n : ℕ} (hn : n % 4 = 2) (hq : Fintype.card F % 4 = 3) :
    quadGaussSum e 1 ^ n = -((Fintype.card F : ℂ) ^ (n / 2)) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  rw [quadGaussSum_pow_of_mod_four_eq_two hF he hn, quadraticChar_neg_one_of_mod_four_eq_three hq]
  simp

/-- When `n ≡ 0 (mod 4)`, or `n ≡ 2 (mod 4)` and `|F| ≡ 1 (mod 4)`,
`quadGaussSum e 1 ^ n = |F| ^ (n / 2)`. -/
theorem quadGaussSum_pow_of_zero_or_one {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {n : ℕ}
    (hcase : n % 4 = 0 ∨ (n % 4 = 2 ∧ Fintype.card F % 4 = 1)) :
    quadGaussSum e 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2) := by
  classical
  rcases hcase with hn0 | ⟨hn2, hq1⟩
  · exact quadGaussSum_pow_of_mod_four_eq_zero hF he hn0
  · rw [quadGaussSum_pow_of_mod_four_eq_two hF he hn2,
      quadraticChar_neg_one_of_mod_four_eq_one hq1]; simp

/-- All four power evaluations for `quadGaussSum e 1 ^ n` and
`quadraticChar F (-1) * quadGaussSum e 1 ^ n` over a finite field of odd characteristic. -/
theorem quadGaussSum_one_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) (n : ℕ) :
    (n % 4 = 0 → Fintype.card F % 4 = 3 →
      (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ n = -((Fintype.card F : ℂ) ^ (n / 2))) ∧
    ((n % 4 = 2 ∨ (n % 4 = 0 ∧ Fintype.card F % 4 = 1)) →
      (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2)) ∧
    (n % 4 = 2 → Fintype.card F % 4 = 3 →
      quadGaussSum e 1 ^ n = -((Fintype.card F : ℂ) ^ (n / 2))) ∧
    ((n % 4 = 0 ∨ (n % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      quadGaussSum e 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2)) :=
  ⟨fun hn hq ↦ quadraticChar_neg_one_mul_quadGaussSum_pow_of_zero_three he hn hq,
   fun hc ↦ quadraticChar_neg_one_mul_quadGaussSum_pow_of_two_or_one hF he hc,
   fun hn hq ↦ quadGaussSum_pow_of_two_three he hn hq,
   fun hc ↦ quadGaussSum_pow_of_zero_or_one hF he hc⟩

/-- All four power evaluations specialized to `quadGaussSum (FiniteField.traceAddChar p F) 1 ^ n`.
-/
theorem quadGaussSum_traceAddChar_one_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (n : ℕ) :
    (n % 4 = 0 → Fintype.card F % 4 = 3 →
      (quadraticChar F (-1) : ℂ) * quadGaussSum (FiniteField.traceAddChar p F) 1 ^ n =
        -((Fintype.card F : ℂ) ^ (n / 2))) ∧
    ((n % 4 = 2 ∨ (n % 4 = 0 ∧ Fintype.card F % 4 = 1)) →
      (quadraticChar F (-1) : ℂ) * quadGaussSum (FiniteField.traceAddChar p F) 1 ^ n =
        (Fintype.card F : ℂ) ^ (n / 2)) ∧
    (n % 4 = 2 → Fintype.card F % 4 = 3 →
      quadGaussSum (FiniteField.traceAddChar p F) 1 ^ n = -((Fintype.card F : ℂ) ^ (n / 2))) ∧
    ((n % 4 = 0 ∨ (n % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      quadGaussSum (FiniteField.traceAddChar p F) 1 ^ n = (Fintype.card F : ℂ) ^ (n / 2)) :=
  quadGaussSum_one_pow (by rwa [ringChar.eq F p]) (FiniteField.isPrimitive_traceAddChar p F) n

end CompleteSquareAndPowers

/-! ### 4. Normalized Discrete Fourier Transform, Plancherel, Inversion, and Variety Pairs -/

section SetIndicator

/-- Complex-valued indicator function $1_S : \alpha \to \mathbb{C}$ of a finite subset $S$. -/
def setIndicator {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℂ :=
  if x ∈ S then 1 else 0

/-- Definitional expansion of `FiniteFieldDistance.setIndicator`. -/
theorem setIndicator_def {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    setIndicator S x = if x ∈ S then 1 else 0 := rfl

/-- Pointwise evaluation of `FiniteFieldDistance.setIndicator`. -/
@[simp, grind =] theorem setIndicator_apply {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    setIndicator S x = if x ∈ S then 1 else 0 := rfl

/-- Value of `setIndicator S` at a member of `S`. -/
theorem setIndicator_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α} (hx : x ∈ S) :
    setIndicator S x = 1 := by simp [hx]

/-- Value of `setIndicator S` outside `S`. -/
theorem setIndicator_of_notMem {α : Type*} [DecidableEq α] {S : Finset α} {x : α} (hx : x ∉ S) :
    setIndicator S x = 0 := by simp [hx]

/-- Sum of `setIndicator S` over a finite ambient type equals `S.card`. -/
theorem sum_setIndicator {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ x : α, setIndicator S x = (S.card : ℂ) := by simp [setIndicator_apply]

theorem norm_setIndicator_sq {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    ‖setIndicator S x‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 := by by_cases hx : x ∈ S <;> simp [hx]

/-- Sum of squared norms of `setIndicator S` over a finite ambient type equals `S.card`. -/
theorem sum_norm_setIndicator_sq {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ x : α, ‖setIndicator S x‖ ^ 2 = (S.card : ℝ) := by simp_rw [norm_setIndicator_sq]; simp

end SetIndicator

section NormFourier

variable {F : Type*} [CommRing F] [Fintype F] {n : ℕ}

/-- Normalized discrete Fourier transform on $F^n$:
$\widehat{f}(m) = |F|^{-n} \sum_{x \in F^n} e(-m \cdot x)\,f(x)$. -/
noncomputable def normFourier (e : AddChar F ℂ) (f : (Fin n → F) → ℂ) (m : Fin n → F) : ℂ :=
  (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ x : Fin n → F, e (-(dotProd m x)) * f x

/-- Definitional expansion of `FiniteFieldDistance.normFourier`. -/
theorem normFourier_def (e : AddChar F ℂ) (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    normFourier e f m =
      (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ x : Fin n → F, e (-(dotProd m x)) * f x := rfl

@[simp] theorem normFourier_zero (e : AddChar F ℂ) (m : Fin n → F) :
    normFourier e (0 : (Fin n → F) → ℂ) m = 0 := by simp [normFourier_def]
@[simp] theorem normFourier_add (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    normFourier e (f + g) m = normFourier e f m + normFourier e g m := by
  simp only [normFourier_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp] theorem normFourier_sub (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    normFourier e (f - g) m = normFourier e f m - normFourier e g m := by
  simp only [normFourier_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem normFourier_neg (e : AddChar F ℂ) (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    normFourier e (-f) m = -normFourier e f m := by
  simp only [normFourier_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_neg]
@[simp] theorem normFourier_smul (e : AddChar F ℂ) (c : ℂ) (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    normFourier e (c • f) m = c * normFourier e f m := by
  simp only [normFourier_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Zero-frequency evaluation $\widehat{f}(0) = |F|^{-n} \sum_{x \in F^n} f(x)$. -/
@[simp, grind =] theorem normFourier_at_zero (e : AddChar F ℂ) (f : (Fin n → F) → ℂ) :
    normFourier e f 0 = (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ x : Fin n → F, f x := by
  simp [normFourier_def]

/-- Zero-frequency evaluation $\widehat{1_S}(0) = |F|^{-n} |S|$. -/
theorem normFourier_setIndicator_at_zero [DecidableEq F] (e : AddChar F ℂ)
    (S : Finset (Fin n → F)) :
    normFourier e (setIndicator S) 0 = (Fintype.card F : ℂ) ^ (-(n : ℤ)) * (S.card : ℂ) := by
  rw [normFourier_at_zero, sum_setIndicator]

/-- Fourier inversion formula for `normFourier` with a primitive additive character:
$\sum_{m \in F^n} e(m \cdot x)\,\widehat{f}(m) = f(x)$. -/
theorem normFourier_inversion {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin n → F) → ℂ) (x : Fin n → F) :
    ∑ m : Fin n → F, e (dotProd m x) * normFourier e f m = f x := by
  classical
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ m : Fin n → F,
      e (dotProd m x) * normFourier e f m =
        (Fintype.card F : ℂ) ^ (-(n : ℤ)) *
          ∑ y : Fin n → F, f y * e (dotProd m (x - y)) := fun m ↦ by
    rw [normFourier_def, mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [FiniteFieldRestriction.dotProd_sub_right, sub_eq_add_neg, e.map_add_eq_mul]; ring
  simp_rw [hexp, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → F,
      ∑ m : Fin n → F, f y * e (dotProd m (x - y)) =
        if y = x then (Fintype.card F : ℂ) ^ n * f y else 0 := fun y ↦ by
    rw [← Finset.mul_sum, FiniteFieldRestriction.sum_addChar_dotProd_eq_ite he (x - y)]
    by_cases hyx : y = x
    · simp [hyx, mul_comm]
    · simp [hyx, sub_ne_zero.mpr (Ne.symm hyx)]
  simp_rw [hinner]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hcard), one_mul]

private lemma normFourier_mul_star_expand (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ)
    (m : Fin n → F) :
    normFourier e f m * star (normFourier e g m) =
      ((Fintype.card F : ℂ) ^ (-(n : ℤ)) * (Fintype.card F : ℂ) ^ (-(n : ℤ))) *
        ∑ x : Fin n → F, ∑ y : Fin n → F, f x * star (g y) * e (dotProd m (y - x)) := by
  let qinv : ℂ := (Fintype.card F : ℂ) ^ (-(n : ℤ))
  have hstar : star qinv = qinv := by
    dsimp only [qinv]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, Complex.star_def, Complex.conj_ofReal]
  rw [normFourier_def, normFourier_def, star_mul', hstar, star_sum]
  rw [show (qinv * ∑ x, e (-(dotProd m x)) * f x) *
      (qinv * ∑ y, star (e (-(dotProd m y)) * g y)) =
      qinv * qinv * ((∑ x, e (-(dotProd m x)) * f x) *
        (∑ y, star (e (-(dotProd m y)) * g y))) by ring]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [star_mul', FiniteFieldRestriction.star_addChar_eq_neg, neg_neg,
    FiniteFieldRestriction.dotProd_sub_right, sub_eq_add_neg, add_comm, e.map_add_eq_mul]; ring

/-- Discrete Plancherel inner-product identity for `normFourier`:
$\sum_{m \in F^n} \widehat{f}(m)\,\overline{\widehat{g}(m)} = |F|^{-n} \sum_{x \in F^n}
f(x)\,\overline{g(x)}$. -/
theorem sum_normFourier_mul_star {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f g : (Fin n → F) → ℂ) :
    ∑ m : Fin n → F, normFourier e f m * star (normFourier e g m) =
      (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ x : Fin n → F, f x * star (g x) := by
  classical
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [normFourier_mul_star_expand e f g, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap : ∀ x : Fin n → F,
      ∑ m : Fin n → F, ∑ y : Fin n → F, f x * star (g y) * e (dotProd m (y - x)) =
        (Fintype.card F : ℂ) ^ n * (f x * star (g x)) := fun x ↦ by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → F,
        ∑ m : Fin n → F, f x * star (g y) * e (dotProd m (y - x)) =
          if y = x then (Fintype.card F : ℂ) ^ n * (f x * star (g y)) else 0 := fun y ↦ by
      rw [← Finset.mul_sum, FiniteFieldRestriction.sum_addChar_dotProd_eq_ite he (y - x)]
      by_cases hyx : y = x
      · simp [hyx, mul_comm]
      · simp [hyx, sub_ne_zero.mpr hyx]
    simp_rw [hinner]; simp
  simp_rw [hswap, ← Finset.mul_sum]; rw [← mul_assoc]
  congr 1; rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero n hcard]

/-- Discrete Plancherel identity for `normFourier`:
$\sum_{m \in F^n} |\widehat{f}(m)|^2 = |F|^{-n} \sum_{x \in F^n} |f(x)|^2$. -/
theorem plancherel_normFourier {e : AddChar F ℂ} (he : e.IsPrimitive) (f : (Fin n → F) → ℂ) :
    ∑ m : Fin n → F, ‖normFourier e f m‖ ^ 2 =
      (Fintype.card F : ℝ) ^ (-(n : ℝ)) * ∑ x : Fin n → F, ‖f x‖ ^ 2 := by
  have hC := sum_normFourier_mul_star he f f
  have hterm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hscale :
      (Fintype.card F : ℂ) ^ (-(n : ℤ)) = (((Fintype.card F : ℝ) ^ (-(n : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast,
      Complex.ofReal_zpow, Complex.ofReal_natCast]
  simp_rw [hterm] at hC; rw [hscale] at hC; exact_mod_cast hC

/-- Discrete Plancherel identity for the indicator function of a subset $E \subseteq F^n$:
$\sum_{m \in F^n} |\widehat{1_E}(m)|^2 = |F|^{-n} |E|$. -/
theorem plancherel_normFourier_setIndicator [DecidableEq F] {e : AddChar F ℂ}
    (he : e.IsPrimitive) (E : Finset (Fin n → F)) :
    ∑ m : Fin n → F, ‖normFourier e (setIndicator E) m‖ ^ 2 =
      (Fintype.card F : ℝ) ^ (-(n : ℝ)) * (E.card : ℝ) := by
  rw [plancherel_normFourier he (setIndicator E), sum_norm_setIndicator_sq]

end NormFourier

section VarietyZeroSet

/-- Algebraic zero locus $V_P = \{x \in F^n : P(x) = 0\}$ of a multivariate polynomial
`P : MvPolynomial (Fin n) F`. -/
def varietyZeroSet {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) : Finset (Fin n → F) :=
  Finset.univ.filter fun x ↦ MvPolynomial.eval x P = 0

/-- Definitional expansion of `FiniteFieldDistance.varietyZeroSet`. -/
theorem varietyZeroSet_def {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) :
    varietyZeroSet P = Finset.univ.filter fun x ↦ MvPolynomial.eval x P = 0 := rfl

/-- Membership characterization for `FiniteFieldDistance.varietyZeroSet`. -/
@[simp, grind =] theorem mem_varietyZeroSet_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {n : ℕ} {P : MvPolynomial (Fin n) F} {x : Fin n → F} :
    x ∈ varietyZeroSet P ↔ MvPolynomial.eval x P = 0 := by simp [varietyZeroSet_def]

private lemma normFourier_setIndicator_mul_star {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} (e : AddChar F ℂ) (E : Finset (Fin n → F)) (m : Fin n → F) :
    ((‖normFourier e (setIndicator E) m‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card F : ℂ) ^ (-(n : ℤ)) * (Fintype.card F : ℂ) ^ (-(n : ℤ))) *
        ∑ x ∈ E, ∑ y ∈ E, e (dotProd m (x - y)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
    normFourier_mul_star_expand e (setIndicator E) (setIndicator E) m]
  congr 1; rw [Finset.sum_comm]
  have hrow : ∀ y : Fin n → F,
      (∑ x : Fin n → F, setIndicator E x * star (setIndicator E y) * e (dotProd m (y - x))) =
        if y ∈ E then ∑ x ∈ E, e (dotProd m (y - x)) else 0 := fun y ↦ by
    by_cases hy : y ∈ E
    · simp [hy, setIndicator_apply, Finset.sum_ite_mem]
    · simp [hy, setIndicator_apply]
  simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter]

/-- Fourier count of difference pairs $(x, y) \in E \times E$ with $x - y \in S$:
$|\{(x, y) \in E \times E : x - y \in S\}| = |F|^{2n} \sum_{m \in F^n} \widehat{1_S}(m)\,
|\widehat{1_E}(m)|^2$. -/
theorem pair_sub_mem_count_eq_fourier {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (S E : Finset (Fin n → F)) :
    (((E ×ˢ E).filter fun p ↦ p.1 - p.2 ∈ S).card : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * n) *
        ∑ m : Fin n → F,
          normFourier e (setIndicator S) m *
            ((‖normFourier e (setIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let qinv : ℂ := (Fintype.card F : ℂ) ^ (-(n : ℤ))
  have hscale : (Fintype.card F : ℂ) ^ (2 * n) * (qinv * qinv) = 1 := by
    simp only [qinv, show 2 * n = n + n by ring, pow_add, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n hcard]
  have hrhs :
      (Fintype.card F : ℂ) ^ (2 * n) *
          ∑ m : Fin n → F, normFourier e (setIndicator S) m *
            ((‖normFourier e (setIndicator E) m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : Fin n → F, ∑ x ∈ E, ∑ y ∈ E,
          e (dotProd m (x - y)) * normFourier e (setIndicator S) m := by
    simp_rw [normFourier_setIndicator_mul_star e E]
    rw [show (Fintype.card F : ℂ) ^ (2 * n) *
          ∑ m : Fin n → F, normFourier e (setIndicator S) m *
            (qinv * qinv * ∑ x ∈ E, ∑ y ∈ E, e (dotProd m (x - y))) =
        ((Fintype.card F : ℂ) ^ (2 * n) * (qinv * qinv)) *
          ∑ m : Fin n → F, normFourier e (setIndicator S) m *
            ∑ x ∈ E, ∑ y ∈ E, e (dotProd m (x - y)) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
    rw [hscale, one_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrhs, Finset.sum_comm]
  have hinner : ∀ x ∈ E,
      ∑ m : Fin n → F, ∑ y ∈ E, e (dotProd m (x - y)) * normFourier e (setIndicator S) m =
        ∑ y ∈ E, setIndicator S (x - y) := fun x _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ normFourier_inversion he _ _
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 - p.2 ∈ S <;> simp [hp]

/-- Fourier count of pairs $(x, y) \in E \times E$ satisfying $P(x - y) = 0$:
$|\{(x, y) \in E \times E : P(x - y) = 0\}| = |F|^{2n} \sum_{m \in F^n} \widehat{V_P}(m)\,
|\widehat{1_E}(m)|^2$. -/
theorem pair_mvPolynomial_sub_zero_count_eq_fourier {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (P : MvPolynomial (Fin n) F) (E : Finset (Fin n → F)) :
    (((E ×ˢ E).filter fun p ↦ MvPolynomial.eval (p.1 - p.2) P = 0).card : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * n) *
        ∑ m : Fin n → F,
          normFourier e (setIndicator (varietyZeroSet P)) m *
            ((‖normFourier e (setIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
  have hfilt : ((E ×ˢ E).filter fun p ↦ MvPolynomial.eval (p.1 - p.2) P = 0) =
      ((E ×ˢ E).filter fun p ↦ p.1 - p.2 ∈ varietyZeroSet P) := by
    ext p; simp [mem_varietyZeroSet_iff]
  rw [hfilt]; exact pair_sub_mem_count_eq_fourier he (varietyZeroSet P) E

end VarietyZeroSet

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Primality fact for `3` used in concrete finite-field witnesses. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Primality fact for `5` used in concrete finite-field witnesses. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Canonical `Fintype` instance on `GaloisField 3 2` used in concrete witnesses. -/
noncomputable local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- Active witness for `IsSquareDistSet` and
`sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet` in `Fin 2 → ZMod 5`: the isotropic line
`{(0, 0), (1, 2)}` is a square distance set with `sqDistCount = 0` and `zeroDistCount = 4`. -/
theorem isSquareDistSet_witness_zmod5 :
    let A : Finset (Fin 2 → ZMod 5) := {![(0 : ZMod 5), 0], ![(1 : ZMod 5), 2]}
    IsSquareDistSet A ∧ sqDistCount A = 0 ∧ zeroDistCount A = 4 := by
  intro A
  have hiso : sqDist ![(0 : ZMod 5), 0] ![(1 : ZMod 5), 2] = 0 := by
    rw [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_two]; decide
  have hsq : IsSquareDistSet A := by
    intro x hx y hy; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (sqDist_self _)
    · exact Or.inl hiso
    · exact Or.inl (by rw [sqDist_comm]; exact hiso)
    · exact Or.inl (sqDist_self _)
  have hsum := sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet hsq
  have hcard : A.card = 2 := Finset.card_pair fun h ↦ by simpa using congrFun h 0
  have hsq0 : sqDistCount A = 0 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, A, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl <;>
      simp [sqDist_self, sqDist_comm, hiso]
  rw [hcard, hsq0, zero_add] at hsum; exact ⟨hsq, hsq0, hsum⟩

/-- Active witness for `quadGaussSum_traceAddChar_one` over `ZMod 3` (`p = 3 ≡ 3 (mod 4)`, `ℓ = 1`):
`quadGaussSum (FiniteField.traceAddChar 3 (ZMod 3)) 1 = Complex.I * Real.sqrt 3`. -/
theorem quadGaussSum_traceAddChar_one_zmod3 :
    quadGaussSum (FiniteField.traceAddChar 3 (ZMod 3)) 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
  simpa [ZMod.card] using
    quadGaussSum_traceAddChar_one (F := ZMod 3) 3 (ℓ := 1) (by decide) (by simp [ZMod.card])

/-- Active witness for `quadGaussSum_traceAddChar_one` over `ZMod 5` (`p = 5 ≡ 1 (mod 4)`, `ℓ = 1`):
`quadGaussSum (FiniteField.traceAddChar 5 (ZMod 5)) 1 = Real.sqrt 5`. -/
theorem quadGaussSum_traceAddChar_one_zmod5 :
    quadGaussSum (FiniteField.traceAddChar 5 (ZMod 5)) 1 = (Real.sqrt 5 : ℂ) := by
  simpa [ZMod.card] using
    quadGaussSum_traceAddChar_one (F := ZMod 5) 5 (ℓ := 1) (by decide) (by simp [ZMod.card])

/-- Active extension-field witness for `quadGaussSum_traceAddChar_one` over `GaloisField 3 2`
(`p = 3`, `ℓ = 2`): `quadGaussSum (FiniteField.traceAddChar 3 (GaloisField 3 2)) 1 = 3`. -/
theorem quadGaussSum_traceAddChar_one_galoisField_three_two :
    quadGaussSum (FiniteField.traceAddChar 3 (GaloisField 3 2)) 1 = (3 : ℂ) := by
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 2 (by decide)
  have h := quadGaussSum_traceAddChar_one (F := GaloisField 3 2) 3 (by decide) hcard
  have hsqrt : (Real.sqrt ((9 : ℕ) : ℝ) : ℂ) = 3 := by
    rw [Nat.cast_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num
  rw [hcard, show (3 ^ 2 : ℕ) = 9 by norm_num, ite_eq_right_iff.mpr (by decide)] at h
  rw [h, hsqrt, Complex.I_sq]; ring

/-- Active witness for `pair_mvPolynomial_sub_zero_count_eq_fourier` on `Fin 2 → ZMod 3` with
the unit circle `X 0 ^ 2 + X 1 ^ 2 - 1 = 0` and `E = {(0, 0), (1, 0), (2, 0)}`. -/
theorem pair_mvPolynomial_sub_zero_count_witness_zmod3 :
    let P : MvPolynomial (Fin 2) (ZMod 3) :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C 1
    let E : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    ((3 : ℂ) ^ (2 * 2) *
      ∑ m : Fin 2 → ZMod 3,
        normFourier (ZMod.stdAddChar (N := 3)) (setIndicator (varietyZeroSet P)) m *
          ((‖normFourier (ZMod.stdAddChar (N := 3)) (setIndicator E) m‖ ^ 2 : ℝ) : ℂ)) =
      (6 : ℂ) := by
  intro P E
  have hF := pair_mvPolynomial_sub_zero_count_eq_fourier (n := 2)
    (ZMod.isPrimitive_stdAddChar 3) P E
  have hcount : ((E ×ˢ E).filter fun p ↦ MvPolynomial.eval (p.1 - p.2) P = 0).card = 6 := by
    rw [show ((E ×ˢ E).filter fun p ↦ MvPolynomial.eval (p.1 - p.2) P = 0) =
        ((E ×ˢ E).filter fun p ↦
          ((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 - 1 : ZMod 3) = 0) by
      ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      rw [show p.1 - p.2 = ![p.1 0 - p.2 0, p.1 1 - p.2 1] by ext i; fin_cases i <;> rfl]; simp [P]]
    decide
  rw [ZMod.card, Nat.cast_ofNat] at hF; rw [← hF, hcount]; norm_num

end Witnesses

end Papers.arxiv_2111_14076.FiniteFieldDistance
