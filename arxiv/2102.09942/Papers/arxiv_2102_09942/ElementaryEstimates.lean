module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

import PaperLib.NumberTheory.NumberField.IndexForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis

/-!
# Resultant Reduction and Elementary Estimates for Inhomogeneous Relative Thue Inequalities

This module formalizes Sections 1, 2.2, 3.1, and 3.2 of István Gaál,
*Calculating "small" solutions of inhomogeneous relative Thue inequalities* (`arXiv:2102.09942v1`),
under standard Lean axioms, together with counterexamples documenting the exponent and constant
adjustments needed in Lemmas 1 and 2.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_09942`:

- `homogenizeEval`, `norm_adjoinRoot_sub_mul_root_eq_homogenizeEval`, `IsNonDominatingShift`:
  homogeneous norm-form identity and Sprindžuk's non-dominating shift condition.
- `resultant_prod_linear_prod_linear`, `resultant_prod_linear_left`, `norm_aeval_eq_resultant`,
  `norm_quadratic_resultant_le_iff`: relative resultant product formulas and equivalence with
  inhomogeneous relative Thue norm inequalities.
- `coordElem`, `vecInfNorm`, `coordBound`, `houseMax`, `embedMax`: integral-basis coordinates,
  $\ell^\infty$ coordinate size $A$, house size $Z$, and complex-embedding modulus size.
- `linearFactor`, `constC1`–`constC5`, `norm_linearFactor_ge_sub`,
  `half_constC1_mul_le_norm_linearFactor`, `norm_linearFactor_le_constC5_mul_rpow`,
  `norm_linearFactor_le_of_houseMax_ge`: constants $c_{1ij}, \dots, c_{5i}$ and Lemma 1.
- `rowSumNorm`, `basisConjMatrix`, `constC6`, `constC7`, `constC8Corr`, `constC8Paper`,
  `constC9Corr`, `constC9Paper`, `houseMax_le_constC6_mul_coordBound`,
  `coordBound_le_constC7_mul_houseMax`, `coordBound_le_of_houseMax_le`,
  `coordBound_lt_of_houseMax_lt`, `norm_linearFactor_le_constC9Corr`: conjugate basis matrix $S$,
  invertibility via field discriminants, row-sum norms $c_6, c_7$, and Lemma 2.
- `counterexample_lemma1_exponent`, `counterexample_lemma1_single_embedding_house`,
  `counterexample_lemma2_constC8`: counterexamples on $\mathbb{Q}$, $\mathbb{Q}(\sqrt{2})$, and
  $\mathbb{Q}(i)$.

## Source correspondence

- Section 1 (``, ``, ``, ``): `homogenizeEval`,
  `norm_adjoinRoot_sub_mul_root_eq_homogenizeEval`, `IsNonDominatingShift`.
- Section 2.2 (``, ``): `resultant_prod_linear_prod_linear`,
  `resultant_prod_linear_left`, `norm_aeval_eq_resultant`, `resultant_quadratic_eq_norm`,
  `norm_quadratic_resultant_le_iff`.
- Section 3 (``, ``, ``): `coordElem`, `vecInfNorm`, `coordBound`,
  `houseMax`, `embedMax`, `embedMax_le_houseMax`, `exists_embedding_embedMax_eq_houseMax`.
- Section 3.1 (``, ``, ``, ``, ``,
  ``): `linearFactor`, `constC1`–`constC5`, `norm_linearFactor_ge_sub`,
  `half_constC1_mul_le_norm_linearFactor`, `norm_linearFactor_le_constC5_mul_rpow`,
  `norm_linearFactor_le_of_houseMax_ge`.
- Section 3.2 (``, ``, ``, ``, ``,
  ``): `rowSumNorm`, `basisConjMatrix`, `det_basisConjMatrix_ne_zero`,
  `isUnit_basisConjMatrix`, `constC6`, `constC7`, `constC8Corr`, `constC9Corr`,
  `houseMax_le_constC6_mul_coordBound`, `coordBound_le_constC7_mul_houseMax`,
  `coordBound_le_of_houseMax_le`, `coordBound_lt_of_houseMax_lt`,
  `norm_linearFactor_le_constC9Corr`.

## Formalization Notes

1. **Exponent in Lemma 1 (``, eq. `\ref{betaismall}`) and Lemma 2 (``,
   eq. `\ref{bA}`)**: dividing $c_0 Z^k$ by $(n - 1)$ lower-bounded factors of order $Z$ yields
   $Z^{k - n + 1}$ rather than $Z^{k - n - 1}$ (and $A^{k - n + 1}$ with
   $c_{9i} = c_{5i} c_7^{n - 1 - k}$ for $k \le n - 1$); see `counterexample_lemma1_exponent`.
2. **Embedding-specific modulus vs. house size $Z$ in Lemma 1 (``)**: when
   $[M : \mathbb{Q}] \ge 2$ has multiple archimedean places, a single embedding inequality controls
   $|\beta_i|$ in terms of $Z_c = \max(|X^{(r)}|, |Y^{(r)}|)$, which equals $Z$ at a
   house-realizing embedding $\sigma$; see `counterexample_lemma1_single_embedding_house`.
3. **Threshold $c_{8i}$ in Section 3.2 (``, Lemma 2 ``)**: deducing
   $Z \ge c_{4i}$ from $A \le c_7 Z$ and $A \ge c_{8i}$ requires $c_{8i} = c_7 c_{4i}$ rather than
   $c_{4i} / c_7$; see `counterexample_lemma2_constC8`.
-/

public section

open Matrix Module NumberField
open scoped NumberField

namespace Papers.arxiv_2102_09942

/-! ### 1. Norm Forms, Non-Dominating Shifts, and Relative Resultants -/

section ResultantAndNorm
open Polynomial

/-- Homogeneous bivariate evaluation $\sum_{i=0}^{\deg f} f_i x^i y^{\deg f - i}$. -/
def homogenizeEval {R : Type*} [CommRing R] (f : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i * y ^ (f.natDegree - i)

/-- Definitional unfolding of `homogenizeEval`. -/
theorem homogenizeEval_def {R : Type*} [CommRing R] (f : R[X]) (x y : R) :
    homogenizeEval f x y =
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i * y ^ (f.natDegree - i) := by rfl

/-- Evaluating `homogenizeEval f x 1` recovers `f.eval x`. -/
@[simp, grind =]
theorem homogenizeEval_one_right {R : Type*} [CommRing R] (f : R[X]) (x : R) :
    homogenizeEval f x 1 = f.eval x := by
  rw [homogenizeEval_def, Polynomial.eval_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Over any commutative ring `R`, `f.resultant (C x - C y * X) f.natDegree 1` equals
`homogenizeEval f x y`. -/
theorem resultant_C_sub_C_mul_X_eq_homogenizeEval {R : Type*} [CommRing R] (f : R[X]) (x y : R) :
    f.resultant (C x - C y * X) f.natDegree 1 = homogenizeEval f x y := by
  revert x y
  induction f using Polynomial.induction_of_Splits_of_injective_of_surjective with
  | Splits K f hf =>
    intro x y
    by_cases hf0 : f = 0
    · subst hf0; simp [homogenizeEval_def]
    have hdeg : (C x - C y * X : K[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le y X).trans natDegree_X_le))
    rw [Polynomial.resultant_eq_prod_eval f (C x - C y * X) 1 hdeg hf, pow_one]
    have hcard : f.roots.card = f.natDegree := hf.natDegree_eq_card_roots.symm
    by_cases hy : y = 0
    · subst hy
      have hc : f.roots.map (eval · (C x - C (0 : K) * X)) =
          Multiset.replicate f.roots.card x := by
        rw [← Multiset.map_const]; exact Multiset.map_congr rfl fun r _ ↦ by simp
      rw [hc, Multiset.prod_replicate, hcard, homogenizeEval_def, Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range f.natDegree,
          f.coeff i * x ^ i * (0 : K) ^ (f.natDegree - i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [zero_pow (by have := Finset.mem_range.mp hi; omega), mul_zero]
      rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one, coeff_natDegree]
    · have hprod : f.leadingCoeff * (f.roots.map (eval · (C x - C y * X))).prod =
          y ^ f.natDegree * f.eval (x / y) := by
        have hfac : f.roots.map (eval · (C x - C y * X)) =
            f.roots.map (fun r ↦ y * (x / y - r)) :=
          Multiset.map_congr rfl fun r _ ↦ by simp; field_simp
        rw [hfac, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
        have heval := congrArg (Polynomial.eval (x / y)) hf.eq_prod_roots
        simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
          eval_sub, eval_X] at heval
        rw [heval]; ring
      rw [hprod, Polynomial.eval_eq_sum_range, Finset.mul_sum, homogenizeEval_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hy_split : y ^ f.natDegree = y ^ i * y ^ (f.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hyi : y ^ i ≠ 0 := pow_ne_zero i hy
      rw [div_pow, hy_split]; field_simp
  | injective R S φ hφ f IH =>
    intro x y; apply hφ
    have h := IH (φ x) (φ y)
    have hmap : (C x - C y * X).map φ = C (φ x) - C (φ y) * X := by simp
    rw [← hmap, natDegree_map_eq_of_injective hφ f, Polynomial.resultant_map_map] at h
    rw [h, homogenizeEval_def, homogenizeEval_def, natDegree_map_eq_of_injective hφ f, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  | surjective R S φ hφ f IH =>
    intro x y
    obtain ⟨x₀, rfl⟩ := hφ x
    obtain ⟨y₀, rfl⟩ := hφ y
    obtain ⟨f₀, hf₀, hdeg₀⟩ := exists_degree_eq_of_mem_lifts (Polynomial.map_surjective φ hφ f)
    have hndeg : f₀.natDegree = f.natDegree := natDegree_eq_natDegree hdeg₀
    have h := congrArg φ (IH f₀ x₀ y₀)
    have hmap : (C x₀ - C y₀ * X).map φ = C (φ x₀) - C (φ y₀) * X := by simp
    rw [← Polynomial.resultant_map_map, hf₀, hmap, hndeg] at h
    rw [h, homogenizeEval_def, homogenizeEval_def, ← hndeg, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf₀, coeff_map]; simp

/-- For monic $f \in R[X]$, $\mathrm{N}(x - y\theta) = \mathrm{homogenizeEval}\;f\;x\;y$. -/
theorem norm_adjoinRoot_sub_mul_root_eq_homogenizeEval {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (x y : R) :
    Algebra.norm R (AdjoinRoot.of f x - AdjoinRoot.of f y * AdjoinRoot.root f) =
      homogenizeEval f x y := by
  have hmk : AdjoinRoot.mk f (C x - C y * X) =
      AdjoinRoot.of f x - AdjoinRoot.of f y * AdjoinRoot.root f := by
    rw [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hdeg : (C x - C y * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le y X).trans natDegree_X_le))
  rw [← hmk, AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hf hdeg,
    resultant_C_sub_C_mul_X_eq_homogenizeEval]

/-- Sprindžuk's shift condition $\overline{|\lambda|} \le (\max(|x|, |y|))^{1-\zeta}$. -/
def IsNonDominatingShift {K : Type*} [Field K] [NumberField K] (ζ : ℝ) (x y : ℤ) (lam : 𝓞 K) :
    Prop := NumberField.house (lam : K) ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ (1 - ζ)

/-- Definitional unfolding of `IsNonDominatingShift`. -/
theorem isNonDominatingShift_def {K : Type*} [Field K] [NumberField K] (ζ : ℝ) (x y : ℤ)
    (lam : 𝓞 K) : IsNonDominatingShift ζ x y lam =
      (NumberField.house (lam : K) ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ (1 - ζ)) := by rfl

/-- Equivalence characterization of `IsNonDominatingShift`. -/
@[simp, grind =]
theorem isNonDominatingShift_iff {K : Type*} [Field K] [NumberField K] {ζ : ℝ} {x y : ℤ}
    {lam : 𝓞 K} : IsNonDominatingShift ζ x y lam ↔
      NumberField.house (lam : K) ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ (1 - ζ) := by rfl

/-- The zero shift $\lambda = 0$ is non-dominating for all $\zeta, x, y$. -/
theorem isNonDominatingShift_zero {K : Type*} [Field K] [NumberField K] (ζ : ℝ) (x y : ℤ) :
    IsNonDominatingShift ζ x y (0 : 𝓞 K) := by
  rw [isNonDominatingShift_iff]
  have h0 : NumberField.house ((0 : 𝓞 K) : K) = 0 := by
    simp [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.house]
  rw [h0]; exact Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _

/-- The unit shift $\lambda = 1$ is non-dominating when $\zeta \le 1$ and $(x, y) \ne (0, 0)$. -/
theorem isNonDominatingShift_one {K : Type*} [Field K] [NumberField K] {ζ : ℝ} (hζ : ζ ≤ 1)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : IsNonDominatingShift ζ x y (1 : 𝓞 K) := by
  rw [isNonDominatingShift_iff]
  have hc : ((1 : 𝓞 K) : K) = ((1 : ℤ) : K) := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, Int.cast_one]
  have hmax : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rcases hxy with hx | hy
    · exact le_trans (by exact_mod_cast Int.one_le_abs hx) (le_max_left _ _)
    · exact le_trans (by exact_mod_cast Int.one_le_abs hy) (le_max_right _ _)
  rw [hc, NumberField.house_intCast]; norm_num; exact Real.one_le_rpow hmax (by linarith)

/-- Sharpness of `IsNonDominatingShift`: for $K = \mathbb{Q}$, $\zeta = 1 / 2$, $x = 1$, $y = 0$,
the shift $\lambda = 2$ violates `IsNonDominatingShift`. -/
theorem not_isNonDominatingShift_two : ¬ IsNonDominatingShift (1 / 2) 1 0 (2 : 𝓞 ℚ) := by
  rw [isNonDominatingShift_iff]
  have hc : ((2 : 𝓞 ℚ) : ℚ) = ((2 : ℤ) : ℚ) := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]
  rw [hc, NumberField.house_intCast]; norm_num

/-- When $f = \prod_{i=1}^n (X - \alpha_i)$, $\mathrm{Res}(f, g) = \prod_{i=1}^n g(\alpha_i)$. -/
theorem resultant_prod_linear_left {R : Type*} [CommRing R] {n : ℕ} {f : R[X]} {α : Fin n → R}
    (hf : f = ∏ i : Fin n, (X - C (α i))) (g : R[X]) :
    f.resultant g = ∏ i : Fin n, g.eval (α i) := by
  nontriviality R; subst hf
  rw [Polynomial.resultant_prod_left Finset.univ (fun i : Fin n ↦ X - C (α i)) g g.natDegree
    (by simp) le_rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl]

/-- When $f = \prod_i (X - \alpha_i)$ and $g = \prod_j (X - \beta_j)$,
$\mathrm{Res}(f, g) = \prod_i \prod_j (\alpha_i - \beta_j)$. -/
theorem resultant_prod_linear_prod_linear {R : Type*} [CommRing R] {n m : ℕ} {f g : R[X]}
    {α : Fin n → R} {β : Fin m → R} (hf : f = ∏ i : Fin n, (X - C (α i)))
    (hg : g = ∏ j : Fin m, (X - C (β j))) :
    f.resultant g = ∏ i : Fin n, ∏ j : Fin m, (α i - β j) := by
  rw [resultant_prod_linear_left hf g, hg]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Polynomial.eval_prod]

/-- For $K = M(\alpha)$ generated by a root $\alpha$ of monic irreducible $f \in M[X]$,
$\mathrm{N}_{K/M}(g(\alpha)) = \mathrm{Res}(f, g)$. -/
theorem norm_aeval_eq_resultant {M K : Type*} [Field M] [Field K] [Algebra M K] {f : M[X]}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) {α : K} (hα : Polynomial.aeval α f = 0)
    (hadj : IntermediateField.adjoin M {α} = ⊤) (g : M[X]) :
    Algebra.norm M (Polynomial.aeval α g) = f.resultant g := by
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let φ : AdjoinRoot f →ₐ[M] K := AdjoinRoot.liftAlgHom f (Algebra.ofId M K) α hα
  have hbij : Function.Bijective φ := by
    refine ⟨φ.toRingHom.injective, fun x ↦ ?_⟩
    have hx : x ∈ IntermediateField.adjoin M {α} := by rw [hadj]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin M {α} ≤ φ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root f (Algebra.ofId M K) α hα⟩
    exact hle hx
  let e : AdjoinRoot f ≃ₐ[M] K := AlgEquiv.ofBijective φ hbij
  have he : e (AdjoinRoot.mk f g) = Polynomial.aeval α g :=
    AdjoinRoot.liftAlgHom_mk f (Algebra.ofId M K) α hα g
  rw [← he, Algebra.norm_eq_of_algEquiv e (AdjoinRoot.mk f g),
    AdjoinRoot.norm_mk_eq_resultant hf_monic g]

/-- Relative resultant identity for a monic quadratic $g(X) = X^2 - Y_0 X + X_0 \in M[X]$. -/
theorem resultant_quadratic_eq_norm_field {M K : Type*} [Field M] [Field K] [Algebra M K]
    {f : M[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f) {α : K}
    (hα : Polynomial.aeval α f = 0) (hadj : IntermediateField.adjoin M {α} = ⊤) (X₀ Y₀ : M) :
    f.resultant (X ^ 2 - C Y₀ * X + C X₀) =
      Algebra.norm M (algebraMap M K X₀ - α * algebraMap M K Y₀ + α ^ 2) := by
  rw [← norm_aeval_eq_resultant hf_monic hf_irr hα hadj (X ^ 2 - C Y₀ * X + C X₀)]
  congr 1; simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]; ring

/-- Relative resultant identity over $\mathcal{O}_M$ for $g(X) = X^2 - Y_0 X + X_0$. -/
theorem resultant_quadratic_eq_norm {M K : Type*} [Field M] [Field K]
    [Algebra M K] [Algebra (𝓞 M) K] [IsScalarTower (𝓞 M) M K] {f : (𝓞 M)[X]}
    (hf_monic : f.Monic) (hf_irr : Irreducible (f.map (algebraMap (𝓞 M) M))) {α : K}
    (hα : Polynomial.aeval α (f.map (algebraMap (𝓞 M) M)) = 0)
    (hadj : IntermediateField.adjoin M {α} = ⊤) (X₀ Y₀ : 𝓞 M) :
    algebraMap (𝓞 M) M (f.resultant (X ^ 2 - C Y₀ * X + C X₀)) =
      Algebra.norm M (algebraMap (𝓞 M) K X₀ - α * algebraMap (𝓞 M) K Y₀ + α ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 M) M) := NumberField.RingOfIntegers.coe_injective
  set g : (𝓞 M)[X] := X ^ 2 - C Y₀ * X + C X₀
  have hres := Polynomial.resultant_map_of_natDegree_eq (algebraMap (𝓞 M) M)
    (natDegree_map_eq_of_injective hinj f) (natDegree_map_eq_of_injective hinj g)
  have hg_map : g.map (algebraMap (𝓞 M) M) =
      X ^ 2 - C (algebraMap (𝓞 M) M Y₀) * X + C (algebraMap (𝓞 M) M X₀) := by simp [g]
  rw [← hres, hg_map,
    resultant_quadratic_eq_norm_field (hf_monic.map (algebraMap (𝓞 M) M)) hf_irr hα hadj,
    ← IsScalarTower.algebraMap_apply (𝓞 M) M K, ← IsScalarTower.algebraMap_apply (𝓞 M) M K]

/-- Equivalence between $|\sigma(\mathrm{Res}(f, X^2 - Y_0 X + X_0))| \le c$ and
$|\sigma(\mathrm{N}_{K/M}(X_0 - \alpha Y_0 + \alpha^2))| \le c$. -/
theorem norm_quadratic_resultant_le_iff {M K : Type*} [Field M] [Field K]
    [Algebra M K] [Algebra (𝓞 M) K] [IsScalarTower (𝓞 M) M K] {f : (𝓞 M)[X]}
    (hf_monic : f.Monic) (hf_irr : Irreducible (f.map (algebraMap (𝓞 M) M))) {α : K}
    (hα : Polynomial.aeval α (f.map (algebraMap (𝓞 M) M)) = 0)
    (hadj : IntermediateField.adjoin M {α} = ⊤) (σ : M →+* ℂ) (X₀ Y₀ : 𝓞 M) (c : ℝ) :
    ‖σ (algebraMap (𝓞 M) M (f.resultant (X ^ 2 - C Y₀ * X + C X₀)))‖ ≤ c ↔
      ‖σ (Algebra.norm M (algebraMap (𝓞 M) K X₀ - α * algebraMap (𝓞 M) K Y₀ + α ^ 2))‖ ≤ c := by
  rw [resultant_quadratic_eq_norm hf_monic hf_irr hα hadj X₀ Y₀]

end ResultantAndNorm

/-! ### 2. Coordinates, $\ell^\infty$ Size $A$, House Size $Z$, and Complex-Modulus Size -/

section CoordinatesAndHouse
variable {m : ℕ} {O : Type*} [CommRing O]

/-- Element $\sum_{j=0}^{m-1} x_j \omega_j \in O$ represented by integer coordinates. -/
noncomputable def coordElem (ω : Module.Basis (Fin m) ℤ O) (x : Fin m → ℤ) : O :=
  ∑ j : Fin m, x j • ω j

/-- Definitional unfolding of `coordElem`. -/
theorem coordElem_def (ω : Module.Basis (Fin m) ℤ O) (x : Fin m → ℤ) :
    coordElem ω x = ∑ j : Fin m, x j • ω j := by rfl

/-- `coordElem` maps `0` to `0`. -/
@[simp, grind =]
theorem coordElem_zero (ω : Module.Basis (Fin m) ℤ O) : coordElem ω 0 = 0 := by simp [coordElem_def]

/-- `coordElem` is additive. -/
@[simp, grind =]
theorem coordElem_add (ω : Module.Basis (Fin m) ℤ O) (x y : Fin m → ℤ) :
    coordElem ω (x + y) = coordElem ω x + coordElem ω y := by
  simp [coordElem_def, add_smul, Finset.sum_add_distrib]

/-- `coordElem` commutes with negation. -/
@[simp, grind =]
theorem coordElem_neg (ω : Module.Basis (Fin m) ℤ O) (x : Fin m → ℤ) :
    coordElem ω (-x) = -coordElem ω x := by simp [coordElem_def, Finset.sum_neg_distrib]

/-- Reconstructing an element from its `ω.repr` coordinates via `coordElem` yields the element. -/
@[simp, grind =]
theorem coordElem_repr (ω : Module.Basis (Fin m) ℤ O) (z : O) :
    coordElem ω (fun j ↦ ω.repr z j) = z := by simpa [coordElem_def] using ω.sum_repr z

/-- Taking `ω.repr` of `coordElem ω x` recovers each coordinate `x j`. -/
@[simp, grind =]
theorem repr_coordElem (ω : Module.Basis (Fin m) ℤ O) (x : Fin m → ℤ) (j : Fin m) :
    ω.repr (coordElem ω x) j = x j := by
  rw [coordElem_def, map_sum, Finset.sum_apply']
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Finite $\ell^\infty$ norm $\max_j |x_j|$ of an integer vector (`0` when $m = 0$). -/
noncomputable def vecInfNorm (x : Fin m → ℤ) : ℝ :=
  ((Finset.univ.sup (fun j : Fin m ↦ |(x j : ℝ)|.toNNReal) : NNReal) : ℝ)

/-- Definitional unfolding of `vecInfNorm`. -/
theorem vecInfNorm_def (x : Fin m → ℤ) :
    vecInfNorm x = ((Finset.univ.sup (fun j : Fin m ↦ |(x j : ℝ)|.toNNReal) : NNReal) : ℝ) := by
  rfl

/-- `vecInfNorm 0 = 0`. -/
@[simp, grind =]
theorem vecInfNorm_zero : vecInfNorm (0 : Fin m → ℤ) = 0 := by simp [vecInfNorm_def]

/-- `vecInfNorm x` is nonnegative. -/
theorem vecInfNorm_nonneg (x : Fin m → ℤ) : 0 ≤ vecInfNorm x := by
  rw [vecInfNorm_def]; exact NNReal.coe_nonneg _

/-- Every coordinate $|x_j|$ is bounded above by `vecInfNorm x`. -/
theorem abs_le_vecInfNorm (x : Fin m → ℤ) (j : Fin m) : |(x j : ℝ)| ≤ vecInfNorm x := by
  rw [vecInfNorm_def]
  have hcoe := NNReal.coe_mono
    (Finset.le_sup (f := fun k : Fin m ↦ |(x k : ℝ)|.toNNReal) (Finset.mem_univ j))
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Characterization of upper bounds on `vecInfNorm x`. -/
@[simp, grind =]
theorem vecInfNorm_le_iff {x : Fin m → ℤ} {B : ℝ} :
    vecInfNorm x ≤ B ↔ 0 ≤ B ∧ ∀ j : Fin m, |(x j : ℝ)| ≤ B := by
  refine ⟨fun h ↦ ⟨(vecInfNorm_nonneg x).trans h, fun j ↦ (abs_le_vecInfNorm x j).trans h⟩, ?_⟩
  rintro ⟨hB, hj⟩; rw [vecInfNorm_def, ← Real.coe_toNNReal B hB]
  exact NNReal.coe_mono (Finset.sup_le fun j _ ↦ Real.toNNReal_le_toNNReal (hj j))

/-- Combined coordinate bound $A = \max(\max_j |x_j|, \max_j |y_j|)$. -/
noncomputable def coordBound (x y : Fin m → ℤ) : ℝ := max (vecInfNorm x) (vecInfNorm y)

/-- Definitional unfolding of `coordBound`. -/
theorem coordBound_def (x y : Fin m → ℤ) : coordBound x y = max (vecInfNorm x) (vecInfNorm y) := by
  rfl

/-- `coordBound 0 0 = 0`. -/
@[simp, grind =]
theorem coordBound_zero : coordBound (0 : Fin m → ℤ) 0 = 0 := by simp [coordBound_def]

/-- `coordBound x y` is nonnegative. -/
theorem coordBound_nonneg (x y : Fin m → ℤ) : 0 ≤ coordBound x y :=
  le_max_of_le_left (vecInfNorm_nonneg x)

/-- Every coordinate $|x_j|$ is bounded above by `coordBound x y`. -/
theorem abs_left_le_coordBound (x y : Fin m → ℤ) (j : Fin m) : |(x j : ℝ)| ≤ coordBound x y :=
  (abs_le_vecInfNorm x j).trans (le_max_left _ _)

/-- Every coordinate $|y_j|$ is bounded above by `coordBound x y`. -/
theorem abs_right_le_coordBound (x y : Fin m → ℤ) (j : Fin m) : |(y j : ℝ)| ≤ coordBound x y :=
  (abs_le_vecInfNorm y j).trans (le_max_right _ _)

/-- Characterization of upper bounds on `coordBound x y`. -/
@[simp, grind =]
theorem coordBound_le_iff {x y : Fin m → ℤ} {B : ℝ} :
    coordBound x y ≤ B ↔
      0 ≤ B ∧ (∀ j : Fin m, |(x j : ℝ)| ≤ B) ∧ (∀ j : Fin m, |(y j : ℝ)| ≤ B) := by
  rw [coordBound_def, max_le_iff, vecInfNorm_le_iff, vecInfNorm_le_iff]; tauto

/-- Any nonzero pair of integer coordinate vectors satisfies $1 \le A$. -/
theorem one_le_coordBound_of_ne_zero {x y : Fin m → ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    1 ≤ coordBound x y := by
  rcases h with hx | hy
  · obtain ⟨j, hj⟩ : ∃ j : Fin m, x j ≠ 0 := by by_contra! hall; exact hx (funext hall)
    exact (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ _).trans (abs_left_le_coordBound x y j)
  · obtain ⟨j, hj⟩ : ∃ j : Fin m, y j ≠ 0 := by by_contra! hall; exact hy (funext hall)
    exact (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ _).trans (abs_right_le_coordBound x y j)

variable {M : Type*} [Field M]

/-- House size $Z = \max(\overline{|X|}, \overline{|Y|})$ of two elements in a number field $M$. -/
noncomputable def houseMax [NumberField M] (X Y : M) : ℝ :=
  max (NumberField.house X) (NumberField.house Y)

/-- Definitional unfolding of `houseMax`. -/
theorem houseMax_def [NumberField M] (X Y : M) :
    houseMax X Y = max (NumberField.house X) (NumberField.house Y) := by rfl

/-- `houseMax` is nonnegative. -/
theorem houseMax_nonneg [NumberField M] (X Y : M) : 0 ≤ houseMax X Y :=
  le_max_of_le_left (NumberField.house_nonneg X)

/-- `house X ≤ houseMax X Y`. -/
theorem house_left_le_houseMax [NumberField M] (X Y : M) : NumberField.house X ≤ houseMax X Y :=
  le_max_left _ _

/-- `house Y ≤ houseMax X Y`. -/
theorem house_right_le_houseMax [NumberField M] (X Y : M) : NumberField.house Y ≤ houseMax X Y :=
  le_max_right _ _

/-- Embedding-specific modulus size $\max(|\sigma(X)|, |\sigma(Y)|)$ at $\sigma$. -/
noncomputable def embedMax (σ : M →+* ℂ) (X Y : M) : ℝ := max ‖σ X‖ ‖σ Y‖

/-- Definitional unfolding of `embedMax`. -/
theorem embedMax_def (σ : M →+* ℂ) (X Y : M) : embedMax σ X Y = max ‖σ X‖ ‖σ Y‖ := by rfl

/-- `embedMax σ X Y` is nonnegative. -/
theorem embedMax_nonneg (σ : M →+* ℂ) (X Y : M) : 0 ≤ embedMax σ X Y :=
  le_max_of_le_left (norm_nonneg _)

/-- At every complex embedding $\sigma : M \to+* \mathbb{C}$, `embedMax σ X Y ≤ houseMax X Y`. -/
theorem embedMax_le_houseMax [NumberField M] (σ : M →+* ℂ) (X Y : M) :
    embedMax σ X Y ≤ houseMax X Y :=
  max_le_max (NumberField.norm_embedding_le_house X σ) (NumberField.norm_embedding_le_house Y σ)

/-- Every pair $X, Y \in M$ admits an embedding $\sigma$ with `embedMax σ X Y = houseMax X Y`. -/
theorem exists_embedding_embedMax_eq_houseMax [NumberField M] (X Y : M) :
    ∃ σ : M →+* ℂ, embedMax σ X Y = houseMax X Y := by
  obtain ⟨σ₁, -, hσ₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : M →+* ℂ ↦ ‖φ X‖₊)
  obtain ⟨σ₂, -, hσ₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : M →+* ℂ ↦ ‖φ Y‖₊)
  have hX : NumberField.house X = ‖σ₁ X‖ := by rw [NumberField.house_eq_sup', hσ₁, coe_nnNorm]
  have hY : NumberField.house Y = ‖σ₂ Y‖ := by rw [NumberField.house_eq_sup', hσ₂, coe_nnNorm]
  rcases le_total (NumberField.house Y) (NumberField.house X) with hYX | hXY
  · refine ⟨σ₁, le_antisymm (embedMax_le_houseMax σ₁ X Y) ?_⟩
    rw [houseMax_def, max_eq_left hYX, hX, embedMax_def]; exact le_max_left _ _
  · refine ⟨σ₂, le_antisymm (embedMax_le_houseMax σ₂ X Y) ?_⟩
    rw [houseMax_def, max_eq_right hXY, hY, embedMax_def]; exact le_max_right _ _

/-- When $|\sigma(z)| = \overline{|z|}$ for all $z \in M$, `embedMax σ X Y = houseMax X Y`. -/
theorem embedMax_eq_houseMax_of_forall_norm_eq [NumberField M] (σ : M →+* ℂ)
    (hσ : ∀ z : M, ‖σ z‖ = NumberField.house z) (X Y : M) :
    embedMax σ X Y = houseMax X Y := by rw [embedMax_def, houseMax_def, hσ X, hσ Y]

end CoordinatesAndHouse

/-! ### 3. Constants $c_{1ij}, \dots, c_{5i}$ and Elementary Estimates -/

section ElementaryEstimates

private lemma norm_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, norm_mul, ih]

variable {n : ℕ}

/-- Inhomogeneous linear factor $\beta_j = X - \alpha_j Y + \lambda_j \in \mathbb{C}$. -/
def linearFactor (α lam : Fin n → ℂ) (X Y : ℂ) (j : Fin n) : ℂ := X - α j * Y + lam j

/-- Definitional unfolding of `linearFactor`. -/
@[simp, grind =]
theorem linearFactor_apply (α lam : Fin n → ℂ) (X Y : ℂ) (j : Fin n) :
    linearFactor α lam X Y j = X - α j * Y + lam j := by rfl

/-- Constant $c_{1ij} = |\alpha_j - \alpha_i| \min(1, 1 / |\alpha_i|)$. -/
noncomputable def constC1 (α : Fin n → ℂ) (i j : Fin n) : ℝ := ‖α j - α i‖ * min 1 (1 / ‖α i‖)

/-- Definitional unfolding of `constC1`. -/
theorem constC1_def (α : Fin n → ℂ) (i j : Fin n) :
    constC1 α i j = ‖α j - α i‖ * min 1 (1 / ‖α i‖) := by rfl

/-- Constant $c_{2ij} = c_0^{1/n} \max(1, |\alpha_j| / |\alpha_i|)$. -/
noncomputable def constC2 (α : Fin n → ℂ) (c0 : ℝ) (i j : Fin n) : ℝ :=
  c0 ^ (1 / (n : ℝ)) * max 1 (‖α j‖ / ‖α i‖)

/-- Definitional unfolding of `constC2`. -/
theorem constC2_def (α : Fin n → ℂ) (c0 : ℝ) (i j : Fin n) :
    constC2 α c0 i j = c0 ^ (1 / (n : ℝ)) * max 1 (‖α j‖ / ‖α i‖) := by rfl

/-- Constant $c_{3ij} = \max(|\lambda_j - \lambda_i|,
|\alpha_i\lambda_j - \alpha_j\lambda_i| / |\alpha_i|)$. -/
noncomputable def constC3 (α lam : Fin n → ℂ) (i j : Fin n) : ℝ :=
  max ‖lam j - lam i‖ (‖α i * lam j - α j * lam i‖ / ‖α i‖)

/-- Definitional unfolding of `constC3`. -/
theorem constC3_def (α lam : Fin n → ℂ) (i j : Fin n) :
    constC3 α lam i j = max ‖lam j - lam i‖ (‖α i * lam j - α j * lam i‖ / ‖α i‖) := by rfl

/-- Threshold constant $c_{4i}$ taking the maximum over $j \ne i$ of both branch ratios. -/
noncomputable def constC4 (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) : ℝ :=
  (((Finset.univ.erase i).sup (fun j ↦
    (max ((2 * constC2 α c0 i j / (eps_i * constC1 α i j)) ^ ((n : ℝ) / ((n : ℝ) - k)))
      (2 * constC3 α lam i j / ((1 - eps_i) * constC1 α i j))).toNNReal) : NNReal) : ℝ)

/-- Definitional unfolding of `constC4`. -/
theorem constC4_def (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) :
    constC4 α lam c0 k eps_i i =
      (((Finset.univ.erase i).sup (fun j ↦
        (max ((2 * constC2 α c0 i j / (eps_i * constC1 α i j)) ^ ((n : ℝ) / ((n : ℝ) - k)))
          (2 * constC3 α lam i j / ((1 - eps_i) * constC1 α i j))).toNNReal) : NNReal) : ℝ) := by
  rfl

/-- Leading constant $c_{5i} = 2^{n-1} c_0 / \prod_{j \ne i} c_{1ij}$. -/
noncomputable def constC5 (α : Fin n → ℂ) (c0 : ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ) ^ (n - 1) * c0 / ∏ j ∈ Finset.univ.erase i, constC1 α i j

/-- Definitional unfolding of `constC5`. -/
theorem constC5_def (α : Fin n → ℂ) (c0 : ℝ) (i : Fin n) :
    constC5 α c0 i = (2 : ℝ) ^ (n - 1) * c0 / ∏ j ∈ Finset.univ.erase i, constC1 α i j := by rfl

/-- `constC1 α i j` is nonnegative. -/
theorem constC1_nonneg (α : Fin n → ℂ) (i j : Fin n) : 0 ≤ constC1 α i j := by
  rw [constC1_def]; positivity

/-- When $\alpha$ is injective with nonzero entries and $i \ne j$, $0 < c_{1ij}$. -/
theorem constC1_pos {α : Fin n → ℂ} (hα_inj : Function.Injective α) (hα_ne : ∀ l, α l ≠ 0)
    {i j : Fin n} (hij : i ≠ j) : 0 < constC1 α i j := by
  rw [constC1_def]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (hα_inj h).symm))
    (lt_min one_pos (div_pos one_pos (norm_pos_iff.mpr (hα_ne i))))

/-- When $c_0 > 0$, $0 < c_{2ij}$. -/
theorem constC2_pos (α : Fin n → ℂ) {c0 : ℝ} (hc0 : 0 < c0) (i j : Fin n) : 0 < constC2 α c0 i j :=
  mul_pos (Real.rpow_pos_of_pos hc0 _) (lt_of_lt_of_le one_pos (le_max_left _ _))

/-- `constC3 α lam i j` is nonnegative. -/
theorem constC3_nonneg (α lam : Fin n → ℂ) (i j : Fin n) : 0 ≤ constC3 α lam i j :=
  le_max_of_le_left (norm_nonneg _)

private lemma le_constC4_max (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) {i j : Fin n} (hj : j ≠ i) :
    max ((2 * constC2 α c0 i j / (eps_i * constC1 α i j)) ^ ((n : ℝ) / ((n : ℝ) - k)))
      (2 * constC3 α lam i j / ((1 - eps_i) * constC1 α i j)) ≤ constC4 α lam c0 k eps_i i := by
  rw [constC4_def]
  let f : Fin n → ℝ := fun l ↦
    max ((2 * constC2 α c0 i l / (eps_i * constC1 α i l)) ^ ((n : ℝ) / ((n : ℝ) - k)))
      (2 * constC3 α lam i l / ((1 - eps_i) * constC1 α i l))
  have hm := Finset.le_sup (f := fun l ↦ (f l).toNNReal)
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  exact (le_max_left (f j) 0).trans ((Real.coe_toNNReal' (f j)).symm.le.trans (NNReal.coe_mono hm))

/-- Left branch lower bound on `constC4` for any $j \ne i$. -/
theorem le_constC4_left (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) {i j : Fin n} (hj : j ≠ i) :
    (2 * constC2 α c0 i j / (eps_i * constC1 α i j)) ^ ((n : ℝ) / ((n : ℝ) - k)) ≤
      constC4 α lam c0 k eps_i i := (le_max_left _ _).trans (le_constC4_max α lam c0 k eps_i hj)

/-- Right branch lower bound on `constC4` for any $j \ne i$. -/
theorem le_constC4_right (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) {i j : Fin n} (hj : j ≠ i) :
    2 * constC3 α lam i j / ((1 - eps_i) * constC1 α i j) ≤ constC4 α lam c0 k eps_i i :=
  (le_max_right _ _).trans (le_constC4_max α lam c0 k eps_i hj)

/-- When $n \ge 2$, $\alpha$ is injective with nonzero entries, $c_0 > 0$, and $\varepsilon_i > 0$,
we have $0 < c_{4i}$. -/
theorem constC4_pos (hn : 2 ≤ n) {α : Fin n → ℂ} (lam : Fin n → ℂ)
    (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0) {c0 : ℝ} (hc0 : 0 < c0) (k : ℝ)
    {eps_i : ℝ} (heps0 : 0 < eps_i) (i : Fin n) : 0 < constC4 α lam c0 k eps_i i := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi (by simpa [Fin.ext_iff] using h.symm)⟩
  have hc1 := constC1_pos hα_inj hα_ne hj.symm; have hc2 := constC2_pos α hc0 i j
  exact (Real.rpow_pos_of_pos (by positivity) _).trans_le (le_constC4_left α lam c0 k eps_i hj)

/-- When $\alpha$ is injective with nonzero entries and $c_0 > 0$, $0 < c_{5i}$. -/
theorem constC5_pos {α : Fin n → ℂ} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    {c0 : ℝ} (hc0 : 0 < c0) (i : Fin n) : 0 < constC5 α c0 i :=
  div_pos (by positivity)
    (Finset.prod_pos fun j hj ↦ constC1_pos hα_inj hα_ne (Finset.ne_of_mem_erase hj).symm)

/-- For $n > 0$, there exists an index $i$ minimizing $|\beta_j| = |X - \alpha_j Y + \lambda_j|$. -/
theorem exists_min_linearFactor (hn : 0 < n) (α lam : Fin n → ℂ) (X Y : ℂ) :
    ∃ i : Fin n, ∀ j : Fin n, ‖linearFactor α lam X Y i‖ ≤ ‖linearFactor α lam X Y j‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n ↦ ‖linearFactor α lam X Y j‖) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Upper bound $|\beta_i| \le c_0^{1/n} Z^{k/n}$ on the minimum linear factor. -/
theorem norm_min_linearFactor_le {α lam : Fin n → ℂ} {X Y : ℂ} {c0 Z k : ℝ} (hc0 : 0 < c0)
    (hZ : 0 ≤ Z) {i : Fin n} (hprod : ‖∏ l : Fin n, linearFactor α lam X Y l‖ ≤ c0 * Z ^ k)
    (hmin : ∀ l : Fin n, ‖linearFactor α lam X Y i‖ ≤ ‖linearFactor α lam X Y l‖) :
    ‖linearFactor α lam X Y i‖ ≤ c0 ^ (1 / (n : ℝ)) * Z ^ (k / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hpow : ‖linearFactor α lam X Y i‖ ^ n ≤ c0 * Z ^ k := by
    calc ‖linearFactor α lam X Y i‖ ^ n = ∏ _l : Fin n, ‖linearFactor α lam X Y i‖ := by simp
      _ ≤ ∏ l : Fin n, ‖linearFactor α lam X Y l‖ := by gcongr with l; exact hmin l
      _ = ‖∏ l : Fin n, linearFactor α lam X Y l‖ := (norm_prod_complex _ _).symm
      _ ≤ c0 * Z ^ k := hprod
  have hpow_rpow : ‖linearFactor α lam X Y i‖ ^ (n : ℝ) ≤ c0 * Z ^ k := by rwa [Real.rpow_natCast]
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_rpow
    (div_nonneg zero_le_one hn_pos.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hn_pos.ne', Real.rpow_one,
    Real.mul_rpow hc0.le (Real.rpow_nonneg hZ k), ← Real.rpow_mul hZ, mul_one_div] at h1

/-- Lower bound $|\beta_j| \ge c_{1ij} \max(|X|, |Y|) - c_{2ij} Z^{k/n} - c_{3ij}$ on any linear
factor when $i$ minimizes $|\beta_l|$ and $|\prod_l \beta_l| \le c_0 Z^k$. -/
theorem norm_linearFactor_ge_sub {α lam : Fin n → ℂ} (hα_ne : ∀ l, α l ≠ 0) {X Y : ℂ}
    {c0 Z k : ℝ} (hc0 : 0 < c0) (hZ : 0 ≤ Z) {i j : Fin n}
    (hprod : ‖∏ l : Fin n, linearFactor α lam X Y l‖ ≤ c0 * Z ^ k)
    (hmin : ∀ l : Fin n, ‖linearFactor α lam X Y i‖ ≤ ‖linearFactor α lam X Y l‖) :
    constC1 α i j * max ‖X‖ ‖Y‖ - constC2 α c0 i j * Z ^ (k / (n : ℝ)) - constC3 α lam i j ≤
      ‖linearFactor α lam X Y j‖ := by
  set β : Fin n → ℂ := linearFactor α lam X Y
  have hβi := norm_min_linearFactor_le hc0 hZ hprod hmin
  have hZkn : 0 ≤ c0 ^ (1 / (n : ℝ)) * Z ^ (k / (n : ℝ)) := (norm_nonneg _).trans hβi
  have hαi_pos : 0 < ‖α i‖ := norm_pos_iff.mpr (hα_ne i)
  rcases max_choice ‖X‖ ‖Y‖ with hXY | hXY <;> rw [hXY]
  · have hid : (α i - α j) * X = α i * β j - α j * β i - (α i * lam j - α j * lam i) := by
      simp only [β, linearFactor_apply]; ring
    have htri : ‖α j - α i‖ * ‖X‖ ≤
        ‖α i‖ * ‖β j‖ + ‖α j‖ * ‖β i‖ + ‖α i * lam j - α j * lam i‖ := by
      rw [← norm_sub_rev, ← norm_mul, hid]
      exact (norm_sub_le _ _).trans (by
        gcongr; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul]))
    have hdiv : ‖α j - α i‖ / ‖α i‖ * ‖X‖ -
        ‖α j‖ / ‖α i‖ * ‖β i‖ - ‖α i * lam j - α j * lam i‖ / ‖α i‖ ≤ ‖β j‖ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_div, div_le_iff₀ hαi_pos]
      linarith
    have hc1 : constC1 α i j * ‖X‖ ≤ ‖α j - α i‖ / ‖α i‖ * ‖X‖ := by
      rw [constC1_def, div_mul_eq_mul_div]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    have hc2 : ‖α j‖ / ‖α i‖ * ‖β i‖ ≤ constC2 α c0 i j * Z ^ (k / (n : ℝ)) := by
      rw [constC2_def, mul_assoc, mul_comm (max 1 _), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hβi (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hZkn).trans_eq (by ring))
    linarith [le_max_right ‖lam j - lam i‖ (‖α i * lam j - α j * lam i‖ / ‖α i‖),
      constC3_def α lam i j]
  · have hid : (α i - α j) * Y = β j - β i - (lam j - lam i) := by
      simp only [β, linearFactor_apply]; ring
    have htri : ‖α j - α i‖ * ‖Y‖ ≤ ‖β j‖ + ‖β i‖ + ‖lam j - lam i‖ := by
      rw [← norm_sub_rev, ← norm_mul, hid]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have hc1 : constC1 α i j * ‖Y‖ ≤ ‖α j - α i‖ * ‖Y‖ := by
      rw [constC1_def]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    have hc2 : ‖β i‖ ≤ constC2 α c0 i j * Z ^ (k / (n : ℝ)) := by
      rw [constC2_def]
      exact hβi.trans ((by simpa [mul_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right (le_max_left 1 (‖α j‖ / ‖α i‖)) hZkn))
    linarith [le_max_left ‖lam j - lam i‖ (‖α i * lam j - α j * lam i‖ / ‖α i‖),
      constC3_def α lam i j]

/-- Half-constant lower bound $|\beta_j| \ge (c_{1ij} / 2) Z_c$ for $j \ne i$ when
$Z_c = \max(|X|, |Y|) \ge c_{4i}$. -/
theorem half_constC1_mul_le_norm_linearFactor (hn : 2 ≤ n) {α lam : Fin n → ℂ}
    (hα_inj : Function.Injective α) (hα_ne : ∀ l, α l ≠ 0) {X Y : ℂ} {c0 k eps_i : ℝ}
    (hk : k < (n : ℝ)) (hc0 : 0 < c0) (heps0 : 0 < eps_i) (heps1 : eps_i < 1) {i j : Fin n}
    (hj : j ≠ i) (hprod : ‖∏ l : Fin n, linearFactor α lam X Y l‖ ≤ c0 * (max ‖X‖ ‖Y‖) ^ k)
    (hmin : ∀ l : Fin n, ‖linearFactor α lam X Y i‖ ≤ ‖linearFactor α lam X Y l‖)
    (hZc : constC4 α lam c0 k eps_i i ≤ max ‖X‖ ‖Y‖) :
    constC1 α i j / 2 * max ‖X‖ ‖Y‖ ≤ ‖linearFactor α lam X Y j‖ := by
  set Zc := max ‖X‖ ‖Y‖
  have hZc_pos : 0 < Zc := (constC4_pos hn lam hα_inj hα_ne hc0 k heps0 i).trans_le hZc
  have hc1_pos : 0 < constC1 α i j := constC1_pos hα_inj hα_ne hj.symm
  have hc2_pos : 0 < constC2 α c0 i j := constC2_pos α hc0 i j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnk_pos : 0 < (n : ℝ) - k := sub_pos.mpr hk
  have hleft := (le_constC4_left α lam c0 k eps_i hj).trans hZc
  set Q := 2 * constC2 α c0 i j / (eps_i * constC1 α i j)
  have hQ_pos : 0 < Q := by positivity
  have hQ_le : Q ≤ Zc ^ (((n : ℝ) - k) / (n : ℝ)) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hleft
      (div_nonneg hnk_pos.le hn_pos.le)
    rwa [← Real.rpow_mul hQ_pos.le, div_mul_div_cancel₀ hnk_pos.ne', div_self hn_pos.ne',
      Real.rpow_one] at hr
  have hQ_mul : Q * Zc ^ (k / (n : ℝ)) ≤ Zc := by
    refine (mul_le_mul_of_nonneg_right hQ_le (Real.rpow_nonneg hZc_pos.le _)).trans_eq ?_
    rw [← Real.rpow_add hZc_pos, ← add_div, sub_add_cancel, div_self hn_pos.ne', Real.rpow_one]
  have hterm1 : constC2 α c0 i j * Zc ^ (k / (n : ℝ)) ≤ eps_i * (constC1 α i j / 2) * Zc := by
    have hmul := mul_le_mul_of_nonneg_left hQ_mul (by positivity : 0 ≤ eps_i * constC1 α i j / 2)
    have hsimp : eps_i * constC1 α i j / 2 * (Q * Zc ^ (k / (n : ℝ))) =
        constC2 α c0 i j * Zc ^ (k / (n : ℝ)) := by
      simp only [Q]; have : eps_i * constC1 α i j ≠ 0 := (mul_pos heps0 hc1_pos).ne'; field_simp
    linarith
  have hright := (le_constC4_right α lam c0 k eps_i hj).trans hZc
  rw [div_le_iff₀ (mul_pos (sub_pos.mpr heps1) hc1_pos)] at hright
  linarith [norm_linearFactor_ge_sub hα_ne hc0 hZc_pos.le (j := j) hprod hmin]

/-- **Sharp elementary estimate for the minimum linear factor.** If $n \ge 2$, $k < n$, $\alpha$
has distinct nonzero entries, $c_0 > 0$, $0 < \varepsilon_i < 1$, $|\prod_j \beta_j| \le c_0 Z_c^k$
with $Z_c = \max(|X|, |Y|) \ge c_{4i}$, and $i$ minimizes $|\beta_j|$, then
$|\beta_i| \le c_{5i} Z_c^{k - n + 1}$. -/
theorem norm_linearFactor_le_constC5_mul_rpow (hn : 2 ≤ n) {α lam : Fin n → ℂ}
    (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0) {X Y : ℂ} {c0 k eps_i : ℝ}
    (hk : k < (n : ℝ)) (hc0 : 0 < c0) (heps0 : 0 < eps_i) (heps1 : eps_i < 1) {i : Fin n}
    (hprod : ‖∏ j : Fin n, linearFactor α lam X Y j‖ ≤ c0 * (max ‖X‖ ‖Y‖) ^ k)
    (hmin : ∀ j : Fin n, ‖linearFactor α lam X Y i‖ ≤ ‖linearFactor α lam X Y j‖)
    (hZc : constC4 α lam c0 k eps_i i ≤ max ‖X‖ ‖Y‖) :
    ‖linearFactor α lam X Y i‖ ≤ constC5 α c0 i * (max ‖X‖ ‖Y‖) ^ (k - (n : ℝ) + 1) := by
  set Zc := max ‖X‖ ‖Y‖
  have hZc_pos : 0 < Zc := (constC4_pos hn lam hα_inj hα_ne hc0 k heps0 i).trans_le hZc
  set P := ∏ j ∈ Finset.univ.erase i, constC1 α i j
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦
    constC1_pos hα_inj hα_ne (Finset.ne_of_mem_erase hj).symm
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have herase : P / (2 : ℝ) ^ (n - 1) * Zc ^ (n - 1) ≤
      ∏ j ∈ Finset.univ.erase i, ‖linearFactor α lam X Y j‖ := by
    have hprod_le : ∏ j ∈ Finset.univ.erase i, (constC1 α i j / 2 * Zc) ≤
        ∏ j ∈ Finset.univ.erase i, ‖linearFactor α lam X Y j‖ := by
      gcongr with j hj
      · intro k _; exact mul_nonneg (div_nonneg (constC1_nonneg α i k) zero_le_two) hZc_pos.le
      · exact half_constC1_mul_le_norm_linearFactor hn hα_inj hα_ne hk hc0 heps0 heps1
          (Finset.ne_of_mem_erase hj) hprod hmin hZc
    rwa [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
      hcard] at hprod_le
  have hmul : ‖linearFactor α lam X Y i‖ * (P / (2 : ℝ) ^ (n - 1) * Zc ^ (n - 1)) ≤
      c0 * Zc ^ k := by
    calc ‖linearFactor α lam X Y i‖ * (P / (2 : ℝ) ^ (n - 1) * Zc ^ (n - 1))
        ≤ ‖linearFactor α lam X Y i‖ * ∏ j ∈ Finset.univ.erase i, ‖linearFactor α lam X Y j‖ :=
          mul_le_mul_of_nonneg_left herase (norm_nonneg _)
      _ = ∏ j : Fin n, ‖linearFactor α lam X Y j‖ :=
          Finset.mul_prod_erase Finset.univ (fun j ↦ ‖linearFactor α lam X Y j‖)
            (Finset.mem_univ i)
      _ = ‖∏ j : Fin n, linearFactor α lam X Y j‖ := (norm_prod_complex _ _).symm
      _ ≤ c0 * Zc ^ k := hprod
  have hZc_pow : Zc ^ (n - 1) = Zc ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hZc_pow] at hmul
  have hden_pos : 0 < P / (2 : ℝ) ^ (n - 1) * Zc ^ ((n : ℝ) - 1) := by
    have := Real.rpow_pos_of_pos hZc_pos ((n : ℝ) - 1); positivity
  rw [← le_div_iff₀ hden_pos] at hmul
  refine hmul.trans_eq ?_
  rw [constC5_def]
  have hsub_rpow : Zc ^ k / Zc ^ ((n : ℝ) - 1) = Zc ^ (k - (n : ℝ) + 1) := by
    rw [← Real.rpow_sub hZc_pos]; congr 1; ring
  have hZc_ne : Zc ^ ((n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hZc_pos _).ne'
  calc c0 * Zc ^ k / (P / (2 : ℝ) ^ (n - 1) * Zc ^ ((n : ℝ) - 1))
      = ((2 : ℝ) ^ (n - 1) * c0 / P) * (Zc ^ k / Zc ^ ((n : ℝ) - 1)) := by field_simp [hP_pos.ne']
    _ = ((2 : ℝ) ^ (n - 1) * c0 / P) * Zc ^ (k - (n : ℝ) + 1) := by rw [hsub_rpow]

/-- Number-field specialization of the sharp linear-factor bound for $X, Y \in \mathcal{O}_M$ at any
house-realizing complex embedding $\sigma : M \to+* \mathbb{C}$. -/
theorem norm_linearFactor_le_of_houseMax_ge {M : Type*} [Field M] [NumberField M] (hn : 2 ≤ n)
    {α lam : Fin n → ℂ} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0) (X Y : 𝓞 M)
    (σ : M →+* ℂ) (hσ : embedMax σ (X : M) (Y : M) = houseMax (X : M) (Y : M))
    {c0 k eps_i : ℝ} (hk : k < (n : ℝ)) (hc0 : 0 < c0) (heps0 : 0 < eps_i) (heps1 : eps_i < 1)
    {i : Fin n} (hprod : ‖∏ j : Fin n, linearFactor α lam (σ (X : M)) (σ (Y : M)) j‖ ≤
      c0 * (houseMax (X : M) (Y : M)) ^ k)
    (hmin : ∀ j : Fin n, ‖linearFactor α lam (σ (X : M)) (σ (Y : M)) i‖ ≤
      ‖linearFactor α lam (σ (X : M)) (σ (Y : M)) j‖)
    (hZ : constC4 α lam c0 k eps_i i ≤ houseMax (X : M) (Y : M)) :
    ‖linearFactor α lam (σ (X : M)) (σ (Y : M)) i‖ ≤
      constC5 α c0 i * (houseMax (X : M) (Y : M)) ^ (k - (n : ℝ) + 1) := by
  have hmax : max ‖σ (X : M)‖ ‖σ (Y : M)‖ = houseMax (X : M) (Y : M) := by rwa [← embedMax_def]
  rw [← hmax] at hprod hZ ⊢
  exact norm_linearFactor_le_constC5_mul_rpow hn hα_inj hα_ne hk hc0 heps0 heps1 hprod hmin hZ

end ElementaryEstimates

/-! ### 4. Conjugate Basis Matrix $S$, Row-Sum Norms $c_6, c_7$, and Coordinate Comparison -/

section BasisMatrixAndCoordinates

/-- Maximum absolute row-sum norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$ of a complex matrix. -/
noncomputable def rowSumNorm {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) : ℝ :=
  ((Finset.univ.sup (fun i : r ↦ ∑ j : c, ‖A i j‖₊) : NNReal) : ℝ)

/-- Definitional unfolding of `rowSumNorm`. -/
theorem rowSumNorm_def {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) :
    rowSumNorm A = ((Finset.univ.sup (fun i : r ↦ ∑ j : c, ‖A i j‖₊) : NNReal) : ℝ) := by rfl

/-- `rowSumNorm A` is nonnegative. -/
theorem rowSumNorm_nonneg {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) :
    0 ≤ rowSumNorm A := by rw [rowSumNorm_def]; exact NNReal.coe_nonneg _

/-- Every row absolute-value sum $\sum_j |A_{ij}|$ is at most `rowSumNorm A`. -/
theorem sum_norm_le_rowSumNorm {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) (i : r) :
    ∑ j : c, ‖A i j‖ ≤ rowSumNorm A := by
  rw [rowSumNorm_def]
  simpa using NNReal.coe_mono
    (Finset.le_sup (f := fun i' : r ↦ ∑ j : c, ‖A i' j‖₊) (Finset.mem_univ i))

/-- Submultiplicativity of `rowSumNorm` with respect to $\ell^\infty$ vector bounds. -/
theorem norm_mulVec_le_rowSumNorm {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ)
    (v : c → ℂ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ j : c, ‖v j‖ ≤ B) (i : r) :
    ‖(A *ᵥ v) i‖ ≤ rowSumNorm A * B := by
  calc ‖(A *ᵥ v) i‖ = ‖∑ j : c, A i j * v j‖ := rfl
    _ ≤ ∑ j : c, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : c, ‖A i j‖ * ‖v j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ j : c, ‖A i j‖ * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ = (∑ j : c, ‖A i j‖) * B := (Finset.sum_mul _ _ B).symm
    _ ≤ rowSumNorm A * B := mul_le_mul_of_nonneg_right (sum_norm_le_rowSumNorm A i) hB

private lemma rowSumNorm_pos_of_det_ne_zero {m : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin m) ℂ}
    (hdet : A.det ≠ 0) : 0 < rowSumNorm A := by
  refine lt_of_le_of_ne (rowSumNorm_nonneg A) (fun h0 ↦ hdet ?_)
  let i₀ : Fin m := ⟨0, hm⟩
  have hrow : ∑ j : Fin m, ‖A i₀ j‖ ≤ 0 := by linarith [sum_norm_le_rowSumNorm A i₀]
  exact Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ norm_eq_zero.mp <| le_antisymm
    ((Finset.single_le_sum (fun k _ ↦ norm_nonneg (A i₀ k)) (Finset.mem_univ j)).trans hrow)
    (norm_nonneg _)

variable {m n : ℕ} {M : Type*} [Field M]

/-- Whenever $e : \mathrm{Fin}\; m \simeq (M \to+* \mathbb{C})$, the degree $m$ is positive. -/
theorem pos_of_equiv_embeddings [NumberField M] (e : Fin m ≃ (M →+* ℂ)) : 0 < m := by
  have hcard : Fintype.card (Fin m) = Fintype.card (M →+* ℂ) := Fintype.card_congr e
  rw [Fintype.card_fin, NumberField.Embeddings.card M ℂ] at hcard
  exact hcard ▸ Module.finrank_pos

variable (ω : Module.Basis (Fin m) ℤ (𝓞 M)) (e : Fin m ≃ (M →+* ℂ))

/-- Conjugate basis matrix $S = (\omega_k^{(j)})_{j, k}$ of $\omega$ and $e$. -/
noncomputable def basisConjMatrix : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j k ↦ e j (ω k : M)

/-- Definitional unfolding of `basisConjMatrix`. -/
theorem basisConjMatrix_def : basisConjMatrix ω e = Matrix.of (fun j k ↦ e j (ω k : M)) := by rfl

/-- Entrywise evaluation of `basisConjMatrix`. -/
@[simp, grind =]
theorem basisConjMatrix_apply (j k : Fin m) : basisConjMatrix ω e j k = e j (ω k : M) := by rfl

/-- Matrix-vector relation $S x = (e_j(\sum_k x_k \omega_k))_j$. -/
theorem basisConjMatrix_mulVec (x : Fin m → ℤ) :
    basisConjMatrix ω e *ᵥ (fun k ↦ (x k : ℂ)) = fun j ↦ e j ((coordElem ω x : 𝓞 M) : M) := by
  ext j; simp only [Matrix.mulVec, dotProduct, basisConjMatrix_apply, coordElem_def,
    NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast, mul_comm]

/-- Row-sum norm $c_6 = \|S\|_\infty$ of the conjugate basis matrix $S$. -/
noncomputable def constC6 : ℝ := rowSumNorm (basisConjMatrix ω e)

/-- Definitional unfolding of `constC6`. -/
theorem constC6_def : constC6 ω e = rowSumNorm (basisConjMatrix ω e) := by rfl

/-- Row-sum norm $c_7 = \|S^{-1}\|_\infty$ of $S^{-1}$. -/
noncomputable def constC7 : ℝ := rowSumNorm (basisConjMatrix ω e)⁻¹

/-- Definitional unfolding of `constC7`. -/
theorem constC7_def : constC7 ω e = rowSumNorm (basisConjMatrix ω e)⁻¹ := by rfl

/-- Sharp coordinate threshold $c_{8i}^{\mathrm{corr}} = c_7 c_{4i}$. -/
noncomputable def constC8Corr (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) : ℝ :=
  constC7 ω e * constC4 α lam c0 k eps_i i

/-- Definitional unfolding of `constC8Corr`. -/
theorem constC8Corr_def (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) :
    constC8Corr ω e α lam c0 k eps_i i = constC7 ω e * constC4 α lam c0 k eps_i i := by rfl

/-- Printed threshold $c_{8i}^{\mathrm{paper}} = c_{4i} / c_7$. -/
noncomputable def constC8Paper (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) : ℝ :=
  constC4 α lam c0 k eps_i i / constC7 ω e

/-- Definitional unfolding of `constC8Paper`. -/
theorem constC8Paper_def (α lam : Fin n → ℂ) (c0 k eps_i : ℝ) (i : Fin n) :
    constC8Paper ω e α lam c0 k eps_i i = constC4 α lam c0 k eps_i i / constC7 ω e := by rfl

/-- Sharp leading constant $c_{9i}^{\mathrm{corr}} = c_{5i} c_7^{n - 1 - k}$. -/
noncomputable def constC9Corr (α : Fin n → ℂ) (c0 k : ℝ) (i : Fin n) : ℝ :=
  constC5 α c0 i * (constC7 ω e) ^ ((n : ℝ) - 1 - k)

/-- Definitional unfolding of `constC9Corr`. -/
theorem constC9Corr_def (α : Fin n → ℂ) (c0 k : ℝ) (i : Fin n) :
    constC9Corr ω e α c0 k i = constC5 α c0 i * (constC7 ω e) ^ ((n : ℝ) - 1 - k) := by rfl

/-- Printed constant $c_{9i}^{\mathrm{paper}} = c_{5i} c_7^{n + 1 - k}$. -/
noncomputable def constC9Paper (α : Fin n → ℂ) (c0 k : ℝ) (i : Fin n) : ℝ :=
  constC5 α c0 i * (constC7 ω e) ^ ((n : ℝ) + 1 - k)

/-- Definitional unfolding of `constC9Paper`. -/
theorem constC9Paper_def (α : Fin n → ℂ) (c0 k : ℝ) (i : Fin n) :
    constC9Paper ω e α c0 k i = constC5 α c0 i * (constC7 ω e) ^ ((n : ℝ) + 1 - k) := by rfl

variable [NumberField M]

/-- The conjugate basis matrix $S$ has nonzero determinant since $(\det S)^2 = d_M \ne 0$. -/
theorem det_basisConjMatrix_ne_zero : (basisConjMatrix ω e).det ≠ 0 := by
  have hdiscr := PaperLib.NumberField.discr_eq_det_embeddingsMatrix_sq (fun k ↦ (ω k : M)) e
  have htr : (Matrix.of fun k j : Fin m ↦ e j (ω k : M)) = (basisConjMatrix ω e)ᵀ := by
    ext k j; simp [basisConjMatrix_def]
  rw [htr, Matrix.det_transpose] at hdiscr
  have hint := NumberField.discr_eq_of_integralBasis ω
  have hcoe : (fun k : Fin m ↦ algebraMap (𝓞 M) M (ω k)) = (fun k : Fin m ↦ (ω k : M)) := rfl
  rw [hcoe] at hint
  have hne : (Algebra.discr ℚ (fun k : Fin m ↦ (ω k : M)) : ℂ) ≠ 0 := by
    rw [hint]; exact_mod_cast NumberField.discr_ne_zero M
  intro hz; apply hne; rw [hdiscr, hz, zero_pow two_ne_zero]

/-- The conjugate basis matrix $S$ is invertible in $M_m(\mathbb{C})$. -/
theorem isUnit_basisConjMatrix : IsUnit (basisConjMatrix ω e) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_basisConjMatrix_ne_zero ω e))

/-- Inverse matrix-vector relation $S^{-1} (e_j(\sum_k x_k \omega_k))_j = x$. -/
theorem basisConjMatrix_inv_mulVec (x : Fin m → ℤ) :
    (basisConjMatrix ω e)⁻¹ *ᵥ (fun j ↦ e j ((coordElem ω x : 𝓞 M) : M)) = fun k ↦ (x k : ℂ) := by
  have hdet := isUnit_iff_ne_zero.mpr (det_basisConjMatrix_ne_zero ω e)
  rw [← basisConjMatrix_mulVec ω e x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- $c_6 > 0$. -/
theorem constC6_pos : 0 < constC6 ω e :=
  rowSumNorm_pos_of_det_ne_zero (pos_of_equiv_embeddings e) (det_basisConjMatrix_ne_zero ω e)

/-- $c_7 > 0$. -/
theorem constC7_pos : 0 < constC7 ω e := by
  refine rowSumNorm_pos_of_det_ne_zero (pos_of_equiv_embeddings e) ?_
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (det_basisConjMatrix_ne_zero ω e)

/-- Positivity of `constC8Corr`. -/
theorem constC8Corr_pos (hn : 2 ≤ n) {α : Fin n → ℂ} (lam : Fin n → ℂ)
    (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0) {c0 : ℝ} (hc0 : 0 < c0) (k : ℝ)
    {eps_i : ℝ} (heps0 : 0 < eps_i) (i : Fin n) : 0 < constC8Corr ω e α lam c0 k eps_i i :=
  mul_pos (constC7_pos ω e) (constC4_pos hn lam hα_inj hα_ne hc0 k heps0 i)

/-- Positivity of `constC9Corr`. -/
theorem constC9Corr_pos {α : Fin n → ℂ} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    {c0 : ℝ} (hc0 : 0 < c0) (k : ℝ) (i : Fin n) : 0 < constC9Corr ω e α c0 k i :=
  mul_pos (constC5_pos hα_inj hα_ne hc0 i) (Real.rpow_pos_of_pos (constC7_pos ω e) _)

/-- Single-element house bound $\overline{|\sum_j x_j \omega_j|} \le c_6 \max_j |x_j|$. -/
theorem house_coordElem_le_constC6_mul_vecInfNorm (x : Fin m → ℤ) :
    NumberField.house ((coordElem ω x : 𝓞 M) : M) ≤ constC6 ω e * vecInfNorm x := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : M →+* ℂ ↦ ‖φ ((coordElem ω x : 𝓞 M) : M)‖₊)
  rw [NumberField.house_eq_sup', hσ, coe_nnNorm, ← e.apply_symm_apply σ,
    ← congrFun (basisConjMatrix_mulVec ω e x) (e.symm σ), constC6_def]
  refine norm_mulVec_le_rowSumNorm (basisConjMatrix ω e) (fun k ↦ (x k : ℂ)) (vecInfNorm_nonneg x)
    (fun k ↦ ?_) (e.symm σ)
  simpa [Complex.norm_intCast, Int.cast_abs] using abs_le_vecInfNorm x k

/-- Upper bound $Z \le c_6 A$ comparing the house size $Z$ against the coordinate size $A$. -/
theorem houseMax_le_constC6_mul_coordBound (x y : Fin m → ℤ) :
    houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) ≤
      constC6 ω e * coordBound x y := by
  rw [houseMax_def, coordBound_def, mul_max_of_nonneg _ _ (constC6_pos ω e).le]
  exact max_le_max (house_coordElem_le_constC6_mul_vecInfNorm ω e x)
    (house_coordElem_le_constC6_mul_vecInfNorm ω e y)

/-- Single-element coordinate bound $\max_j |x_j| \le c_7 \overline{|\sum_j x_j \omega_j|}$. -/
theorem vecInfNorm_le_constC7_mul_house (x : Fin m → ℤ) :
    vecInfNorm x ≤ constC7 ω e * NumberField.house ((coordElem ω x : 𝓞 M) : M) := by
  rw [vecInfNorm_le_iff]
  refine ⟨mul_nonneg (constC7_pos ω e).le (NumberField.house_nonneg _), fun k ↦ ?_⟩
  rw [show |(x k : ℝ)| = ‖(x k : ℂ)‖ by simp [Complex.norm_intCast],
    ← congrFun (basisConjMatrix_inv_mulVec ω e x) k, constC7_def]
  exact norm_mulVec_le_rowSumNorm (basisConjMatrix ω e)⁻¹
    (fun j ↦ e j ((coordElem ω x : 𝓞 M) : M)) (NumberField.house_nonneg _)
    (fun j ↦ NumberField.norm_embedding_le_house _ (e j)) k

/-- Coordinate bound $A \le c_7 Z$ in terms of the house size $Z$. -/
theorem coordBound_le_constC7_mul_houseMax (x y : Fin m → ℤ) :
    coordBound x y ≤
      constC7 ω e * houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) := by
  rw [coordBound_def, houseMax_def, mul_max_of_nonneg _ _ (constC7_pos ω e).le]
  exact max_le_max (vecInfNorm_le_constC7_mul_house ω e x)
    (vecInfNorm_le_constC7_mul_house ω e y)

/-- Initial coordinate bound $A \le c_7 Z_0$ whenever $Z \le Z_0$. -/
theorem coordBound_le_of_houseMax_le (x y : Fin m → ℤ) {Z0 : ℝ}
    (hZ0 : houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) ≤ Z0) :
    coordBound x y ≤ constC7 ω e * Z0 :=
  (coordBound_le_constC7_mul_houseMax ω e x y).trans
    (mul_le_mul_of_nonneg_left hZ0 (constC7_pos ω e).le)

/-- Strict initial coordinate bound $A < c_7 Z_0$ whenever $Z < Z_0$. -/
theorem coordBound_lt_of_houseMax_lt (x y : Fin m → ℤ) {Z0 : ℝ}
    (hZ0 : houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) < Z0) :
    coordBound x y < constC7 ω e * Z0 :=
  (coordBound_le_constC7_mul_houseMax ω e x y).trans_lt
    (mul_lt_mul_of_pos_left hZ0 (constC7_pos ω e))

/-- **Sharp coordinate linear-factor bound.** For $X = \sum_j x_j \omega_j$ and
$Y = \sum_j y_j \omega_j$ in $\mathcal{O}_M$, if $n \ge 2$, $k \le n - 1$, $\alpha$ has distinct
nonzero entries, $c_0 > 0$, $0 < \varepsilon_i < 1$, $\sigma : M \to+* \mathbb{C}$ realizes
`houseMax X Y`, $|\prod_j \beta_j| \le c_0 Z^k$, $i$ minimizes $|\beta_j|$, and
$A \ge c_{8i}^{\mathrm{corr}} = c_7 c_{4i}$, then
$|\beta_i| \le c_{9i}^{\mathrm{corr}} A^{k - n + 1}$. -/
theorem norm_linearFactor_le_constC9Corr (hn : 2 ≤ n) {α lam : Fin n → ℂ}
    (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0) (x y : Fin m → ℤ) (σ : M →+* ℂ)
    (hσ : embedMax σ ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) =
      houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M))
    {c0 k eps_i : ℝ} (hk : k ≤ (n : ℝ) - 1) (hc0 : 0 < c0) (heps0 : 0 < eps_i)
    (heps1 : eps_i < 1) {i : Fin n}
    (hprod : ‖∏ j : Fin n,
        linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) j‖ ≤
      c0 * (houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M)) ^ k)
    (hmin : ∀ j : Fin n,
      ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) i‖ ≤
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) j‖)
    (hA : constC8Corr ω e α lam c0 k eps_i i ≤ coordBound x y) :
    ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) i‖ ≤
      constC9Corr ω e α c0 k i * (coordBound x y) ^ (k - (n : ℝ) + 1) := by
  set X₀ : 𝓞 M := coordElem ω x
  set Y₀ : 𝓞 M := coordElem ω y
  set Z : ℝ := houseMax (X₀ : M) (Y₀ : M)
  set A : ℝ := coordBound x y
  have hc7_pos : 0 < constC7 ω e := constC7_pos ω e
  have hAZ : A ≤ constC7 ω e * Z := coordBound_le_constC7_mul_houseMax ω e x y
  have hZ_ge : constC4 α lam c0 k eps_i i ≤ Z := by
    refine le_of_mul_le_mul_left ?_ hc7_pos
    calc constC7 ω e * constC4 α lam c0 k eps_i i
        = constC8Corr ω e α lam c0 k eps_i i := (constC8Corr_def ω e α lam c0 k eps_i i).symm
      _ ≤ A := hA
      _ ≤ constC7 ω e * Z := hAZ
  have hA_pos : 0 < A := (constC8Corr_pos ω e hn lam hα_inj hα_ne hc0 k heps0 i).trans_le hA
  have hlem1 := norm_linearFactor_le_of_houseMax_ge hn hα_inj hα_ne X₀ Y₀ σ hσ (by linarith) hc0
    heps0 heps1 hprod hmin hZ_ge
  have hdiv_le : A / constC7 ω e ≤ Z := (div_le_iff₀ hc7_pos).mpr (by linarith)
  have hrpow : Z ^ (k - (n : ℝ) + 1) ≤ (A / constC7 ω e) ^ (k - (n : ℝ) + 1) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hA_pos hc7_pos) hdiv_le (by linarith)
  calc ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) i‖
      ≤ constC5 α c0 i * Z ^ (k - (n : ℝ) + 1) := hlem1
    _ ≤ constC5 α c0 i * (A / constC7 ω e) ^ (k - (n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hrpow (constC5_pos hα_inj hα_ne hc0 i).le
    _ = constC5 α c0 i * (A ^ (k - (n : ℝ) + 1) / (constC7 ω e) ^ (k - (n : ℝ) + 1)) := by
        rw [Real.div_rpow hA_pos.le hc7_pos.le]
    _ = constC5 α c0 i * ((constC7 ω e) ^ (-(k - (n : ℝ) + 1)) * A ^ (k - (n : ℝ) + 1)) := by
        rw [div_eq_inv_mul, ← Real.rpow_neg hc7_pos.le]
    _ = constC9Corr ω e α c0 k i * A ^ (k - (n : ℝ) + 1) := by
        rw [constC9Corr_def, show -(k - (n : ℝ) + 1) = (n : ℝ) - 1 - k by ring]; ring

end BasisMatrixAndCoordinates

/-! ### 5. Counterexamples on $\mathbb{Q}$, $\mathbb{Q}(\sqrt{2})$, and $\mathbb{Q}(i)$ -/

section Counterexamples

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j; exacts [h0, h1, h2]⟩

private lemma constC4_fin3_zero_le (α lam : Fin 3 → ℂ) (c0 B : ℝ) (hB : 0 ≤ B)
    (h1 : max (2 * constC2 α c0 0 1 / ((1 / 2) * constC1 α 0 1))
      (2 * constC3 α lam 0 1 / ((1 - 1 / 2) * constC1 α 0 1)) ≤ B)
    (h2 : max (2 * constC2 α c0 0 2 / ((1 / 2) * constC1 α 0 2))
      (2 * constC3 α lam 0 2 / ((1 - 1 / 2) * constC1 α 0 2)) ≤ B) :
    constC4 α lam c0 0 (1 / 2) 0 ≤ B := by
  rw [constC4_def, ← Real.coe_toNNReal B hB]
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hexp : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 0) = 1 := by norm_num
  rw [herase, Finset.sup_insert, Finset.sup_singleton]
  refine NNReal.coe_mono (sup_le (Real.toNNReal_le_toNNReal ?_) (Real.toNNReal_le_toNNReal ?_))
  · rwa [hexp, Real.rpow_one]
  · rwa [hexp, Real.rpow_one]

private lemma alpha112_injective : Function.Injective (![(1 : ℂ), -1, 2]) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

private lemma alpha112_ne_zero : ∀ j : Fin 3, (![(1 : ℂ), -1, 2]) j ≠ 0 := by
  rw [forall_fin_three]; norm_num

private lemma alpha112_constC1_1 : constC1 (![(1 : ℂ), -1, 2]) 0 1 = 2 := by
  rw [constC1_def]; change ‖(-1 : ℂ) - 1‖ * min 1 (1 / ‖(1 : ℂ)‖) = 2; norm_num

private lemma alpha112_constC1_2 : constC1 (![(1 : ℂ), -1, 2]) 0 2 = 1 := by
  rw [constC1_def]; change ‖(2 : ℂ) - 1‖ * min 1 (1 / ‖(1 : ℂ)‖) = 1; norm_num

private lemma alpha112_constC5 (c0 : ℝ) : constC5 (![(1 : ℂ), -1, 2]) c0 0 = 2 * c0 := by
  rw [constC5_def, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    Finset.prod_pair (by decide), alpha112_constC1_1, alpha112_constC1_2]; ring

/-- **Counterexample to the printed exponent $k - n - 1$ over $M = \mathbb{Q}$.**
For $n = 3$, $k = 0$, $\alpha = (1, -1, 2)$, $\lambda = (10^{-6}, 0, 0)$, $c_0 = 2$,
$\varepsilon_0 = 1 / 2$, and $X_0 = Y_0 = 1000 \in \mathcal{O}_{\mathbb{Q}}$, every hypothesis
holds (including $Z \ge c_{4,0}$ and `embedMax σ X₀ Y₀ = houseMax X₀ Y₀`), yet
$|\beta_0| = 10^{-6} > 4 \cdot 10^{-12} = c_{5,0} Z^{0 - 3 - 1}$. -/
theorem counterexample_lemma1_exponent :
    let α : Fin 3 → ℂ := ![1, -1, 2]
    let lam : Fin 3 → ℂ := ![(10 : ℂ)⁻¹ ^ 6, 0, 0]
    let X₀ : 𝓞 ℚ := 1000; let Y₀ : 𝓞 ℚ := 1000; let σ : ℚ →+* ℂ := Rat.castHom ℂ
    Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      embedMax σ (X₀ : ℚ) (Y₀ : ℚ) = houseMax (X₀ : ℚ) (Y₀ : ℚ) ∧
      ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : ℚ)) (σ (Y₀ : ℚ)) j‖ ≤
        2 * (houseMax (X₀ : ℚ) (Y₀ : ℚ)) ^ (0 : ℝ) ∧
      (∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (Y₀ : ℚ)) 0‖ ≤
        ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (Y₀ : ℚ)) j‖) ∧
      constC4 α lam 2 0 (1 / 2) 0 ≤ houseMax (X₀ : ℚ) (Y₀ : ℚ) ∧
      constC5 α 2 0 * (houseMax (X₀ : ℚ) (Y₀ : ℚ)) ^ ((0 : ℝ) - 3 - 1) <
        ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (Y₀ : ℚ)) 0‖ := by
  dsimp only
  let α : Fin 3 → ℂ := ![1, -1, 2]; let lam : Fin 3 → ℂ := ![(10 : ℂ)⁻¹ ^ 6, 0, 0]
  let X₀ : 𝓞 ℚ := 1000; let σ : ℚ →+* ℂ := Rat.castHom ℂ
  have hX_coe : (X₀ : ℚ) = ((1000 : ℤ) : ℚ) := by
    change algebraMap (𝓞 ℚ) ℚ 1000 = ((1000 : ℤ) : ℚ); rw [map_ofNat]; norm_num
  have hσX : σ (X₀ : ℚ) = 1000 := by rw [hX_coe]; simp [σ]
  have hZ : houseMax (X₀ : ℚ) (X₀ : ℚ) = 1000 := by
    rw [houseMax_def, hX_coe, NumberField.house_intCast]; norm_num
  have hembed : embedMax σ (X₀ : ℚ) (X₀ : ℚ) = houseMax (X₀ : ℚ) (X₀ : ℚ) := by
    rw [embedMax_def, hσX, hZ]; norm_num
  have hβ0 : ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) 0‖ = (10 : ℝ)⁻¹ ^ 6 := by
    rw [hσX]; change ‖(1000 : ℂ) - 1 * 1000 + (10 : ℂ)⁻¹ ^ 6‖ = _
    rw [show (1000 : ℂ) - 1 * 1000 + (10 : ℂ)⁻¹ ^ 6 = (10 : ℂ)⁻¹ ^ 6 by ring, norm_pow, norm_inv]
    norm_num
  have hβ1 : ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) 1‖ = 2000 := by
    rw [hσX]; change ‖(1000 : ℂ) - (-1) * 1000 + 0‖ = 2000
    rw [show (1000 : ℂ) - (-1) * 1000 + 0 = 2000 by ring]; norm_num
  have hβ2 : ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) 2‖ = 1000 := by
    rw [hσX]; change ‖(1000 : ℂ) - 2 * 1000 + 0‖ = 1000
    rw [show (1000 : ℂ) - 2 * 1000 + 0 = -1000 by ring]; norm_num
  have hprod : ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) j‖ ≤
      2 * (houseMax (X₀ : ℚ) (X₀ : ℚ)) ^ (0 : ℝ) := by
    rw [Fin.prod_univ_three, norm_mul, norm_mul, hβ0, hβ1, hβ2, hZ]; norm_num
  have hmin : ∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) 0‖ ≤
      ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) j‖ := by
    rw [forall_fin_three, hβ0, hβ1, hβ2]; exact ⟨le_rfl, by norm_num, by norm_num⟩
  have hcbrt : (2 : ℝ) ^ (1 / (3 : ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have hc2_1 : constC2 α 2 0 1 = (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [constC2_def]; change (2 : ℝ) ^ (1 / (3 : ℝ)) * max 1 (‖(-1 : ℂ)‖ / ‖(1 : ℂ)‖) = _; norm_num
  have hc2_2 : constC2 α 2 0 2 = (2 : ℝ) ^ (1 / (3 : ℝ)) * 2 := by
    rw [constC2_def]; change (2 : ℝ) ^ (1 / (3 : ℝ)) * max 1 (‖(2 : ℂ)‖ / ‖(1 : ℂ)‖) = _; norm_num
  have hc3_1 : constC3 α lam 0 1 = (10 : ℝ)⁻¹ ^ 6 := by
    rw [constC3_def]; change max ‖(0 : ℂ) - (10 : ℂ)⁻¹ ^ 6‖
      (‖(1 : ℂ) * 0 - (-1) * (10 : ℂ)⁻¹ ^ 6‖ / ‖(1 : ℂ)‖) = _
    rw [show (1 : ℂ) * 0 - (-1) * (10 : ℂ)⁻¹ ^ 6 = (10 : ℂ)⁻¹ ^ 6 by ring, zero_sub, norm_neg,
      norm_pow, norm_inv]; norm_num
  have hc3_2 : constC3 α lam 0 2 = 2 * (10 : ℝ)⁻¹ ^ 6 := by
    rw [constC3_def]; change max ‖(0 : ℂ) - (10 : ℂ)⁻¹ ^ 6‖
      (‖(1 : ℂ) * 0 - 2 * (10 : ℂ)⁻¹ ^ 6‖ / ‖(1 : ℂ)‖) = _
    rw [show (1 : ℂ) * 0 - 2 * (10 : ℂ)⁻¹ ^ 6 = -2 * (10 : ℂ)⁻¹ ^ 6 by ring, zero_sub, norm_neg,
      norm_mul, norm_neg, norm_pow, norm_inv]; norm_num
  have hc4 : constC4 α lam 2 0 (1 / 2) 0 ≤ houseMax (X₀ : ℚ) (X₀ : ℚ) := by
    rw [hZ]; refine constC4_fin3_zero_le α lam 2 1000 (by norm_num) ?_ ?_
    · rw [alpha112_constC1_1, hc2_1, hc3_1]; exact max_le (by norm_num; linarith) (by norm_num)
    · rw [alpha112_constC1_2, hc2_2, hc3_2]; exact max_le (by norm_num; linarith) (by norm_num)
  have hviol : constC5 α 2 0 * (houseMax (X₀ : ℚ) (X₀ : ℚ)) ^ ((0 : ℝ) - 3 - 1) <
      ‖linearFactor α lam (σ (X₀ : ℚ)) (σ (X₀ : ℚ)) 0‖ := by
    rw [alpha112_constC5, hZ, hβ0, show (0 : ℝ) - 3 - 1 = -(4 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  exact ⟨alpha112_injective, alpha112_ne_zero, hembed, hprod, hmin, hc4, hviol⟩

/-- Non-squareness of `2 : ℤ` for $\mathbb{Q}(\sqrt{2})$. -/
scoped instance instFactNotIsSquareTwoInt_ee : Fact (¬ IsSquare (2 : ℤ)) := ⟨by
  rintro ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
  have : -2 ≤ k := by nlinarith
  interval_cases k <;> omega⟩

/-- Non-squareness of `2 : ℚ` for $\mathbb{Q}(\sqrt{2})$. -/
scoped instance instFactNotIsSquareTwoRat_ee : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by simpa using (Rat.instFactNotIsSquareIntCast 2).out⟩

local instance instFactNotIsSquareNegOneInt_ee : Fact (¬ IsSquare (-1 : ℤ)) := ⟨by simp⟩

local instance instFactNotIsSquareNegOneRat_ee : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by simp⟩

/-- **Counterexample to replacing `embedMax σ` by `houseMax` at an arbitrary single embedding.**
Over $M = \mathbb{Q}(\sqrt{2})$ at $\sigma_+ : \sqrt{2} \mapsto \sqrt{2}$, the unit
$X_0 = 99 - 70\sqrt{2} \in \mathcal{O}_M$ and $Y_0 = 0$ satisfy $|\prod_j \beta_j| < 1 = c_0 Z^0$,
minimality of $i = 0$, and $Z = 99 + 70\sqrt{2} > 8 = c_{4,0}$, yet
$|\beta_0| = Z^{-1} > 2 Z^{-2} = c_{5,0} Z^{0 - 3 + 1}$ (and $> c_{5,0} Z^{0 - 3 - 1}$). -/
theorem counterexample_lemma1_single_embedding_house :
    let M := QuadraticAlgebra ℚ 2 0; let α : Fin 3 → ℂ := ![1, -1, 2]; let lam : Fin 3 → ℂ := 0
    let σ : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
    ∃ X₀ : 𝓞 M, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) j‖ ≤
        1 * (houseMax (X₀ : M) (0 : M)) ^ (0 : ℝ) ∧
      (∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ ≤
        ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) j‖) ∧
      constC4 α lam 1 0 (1 / 2) 0 ≤ houseMax (X₀ : M) (0 : M) ∧
      constC5 α 1 0 * (houseMax (X₀ : M) (0 : M)) ^ ((0 : ℝ) - 3 + 1) <
        ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ ∧
      constC5 α 1 0 * (houseMax (X₀ : M) (0 : M)) ^ ((0 : ℝ) - 3 - 1) <
        ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ := by
  dsimp only
  let M := QuadraticAlgebra ℚ 2 0; let α : Fin 3 → ℂ := ![1, -1, 2]; let lam : Fin 3 → ℂ := 0
  let σ : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
  have hsf2 : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have hd4_2 : (2 : ℤ) % 4 ≠ 1 := by decide
  let X₀ : 𝓞 M := (QuadraticAlgebra.ringOfIntegersEquiv (d := 2) hsf2 hd4_2).symm ⟨99, -70⟩
  refine ⟨X₀, alpha112_injective, alpha112_ne_zero, ?_⟩
  let xval : M := ⟨99, -70⟩
  have hX_coe : (X₀ : M) = xval := by
    simpa [X₀, xval] using
      QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe (d := 2) hsf2 hd4_2 ⟨99, -70⟩
  have hsqrt_lt : (98 : ℝ) < 70 * Real.sqrt 2 := by
    have : (98 : ℝ) ^ 2 < (70 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_gt : 70 * Real.sqrt 2 < 99 := by
    have : (70 * Real.sqrt 2) ^ 2 < (99 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hprod_unit : (99 - 70 * Real.sqrt 2) * (99 + 70 * Real.sqrt 2) = 1 := by
    calc (99 - 70 * Real.sqrt 2) * (99 + 70 * Real.sqrt 2)
        = 99 ^ 2 - 70 ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrad2 : QuadraticAlgebra.sqrtRadicand (2 : ℚ) = (Real.sqrt 2 : ℂ) := by
    rw [QuadraticAlgebra.sqrtRadicand_of_nonneg (by norm_num)]; norm_num
  have hσ_pos : ‖QuadraticAlgebra.sqrtEmbedding 2 xval‖ = 99 - 70 * Real.sqrt 2 := by
    rw [QuadraticAlgebra.sqrtEmbedding_apply, hrad2]
    have hv : (xval.re : ℂ) + (xval.im : ℂ) * (Real.sqrt 2 : ℂ) =
        ((99 - 70 * Real.sqrt 2 : ℝ) : ℂ) := by simp [xval]; ring
    rw [hv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hσ_neg : ‖QuadraticAlgebra.negSqrtEmbedding 2 xval‖ = 99 + 70 * Real.sqrt 2 := by
    rw [QuadraticAlgebra.negSqrtEmbedding_apply, hrad2]
    have hv : (xval.re : ℂ) - (xval.im : ℂ) * (Real.sqrt 2 : ℂ) =
        ((99 + 70 * Real.sqrt 2 : ℝ) : ℂ) := by simp [xval]
    rw [hv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hhouse : NumberField.house xval = 99 + 70 * Real.sqrt 2 := by
    refine le_antisymm ?_ (by simpa [hσ_neg] using
      NumberField.norm_embedding_le_house xval (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom)
    obtain ⟨φ, -, hφ⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ψ : M →+* ℂ ↦ ‖ψ xval‖₊)
    rw [NumberField.house_eq_sup', hφ, coe_nnNorm]
    rcases QuadraticAlgebra.algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding φ.toRatAlgHom with h | h
    · rw [show φ xval = QuadraticAlgebra.sqrtEmbedding 2 xval from AlgHom.congr_fun h xval, hσ_pos]
      linarith
    · rw [show φ xval = QuadraticAlgebra.negSqrtEmbedding 2 xval from AlgHom.congr_fun h xval,
        hσ_neg]
  have hZ : houseMax (X₀ : M) (0 : M) = 99 + 70 * Real.sqrt 2 := by
    rw [houseMax_def, hX_coe, hhouse, NumberField.house, map_zero, norm_zero,
      max_eq_left (by linarith)]
  have hβ : ∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) j‖ =
      99 - 70 * Real.sqrt 2 := fun j ↦ by
    rw [linearFactor_apply, map_zero, mul_zero, sub_zero, show lam j = 0 from rfl, add_zero, hX_coe]
    exact hσ_pos
  have hprod : ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) j‖ ≤
      1 * (houseMax (X₀ : M) (0 : M)) ^ (0 : ℝ) := by
    rw [Fin.prod_univ_three, norm_mul, norm_mul, hβ 0, hβ 1, hβ 2, Real.rpow_zero, mul_one]
    nlinarith
  have hmin : ∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ ≤
      ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) j‖ := fun j ↦ by rw [hβ 0, hβ j]
  have hc2_1 : constC2 α 1 0 1 = 1 := by
    rw [constC2_def, Real.one_rpow]; change 1 * max 1 (‖(-1 : ℂ)‖ / ‖(1 : ℂ)‖) = 1; norm_num
  have hc2_2 : constC2 α 1 0 2 = 2 := by
    rw [constC2_def, Real.one_rpow]; change 1 * max 1 (‖(2 : ℂ)‖ / ‖(1 : ℂ)‖) = 2; norm_num
  have hc3_0 : ∀ j : Fin 3, constC3 α lam 0 j = 0 := fun j ↦ by simp [constC3_def, lam]
  have hc4 : constC4 α lam 1 0 (1 / 2) 0 ≤ houseMax (X₀ : M) (0 : M) := by
    refine (constC4_fin3_zero_le α lam 1 8 (by norm_num) ?_ ?_).trans (by linarith)
    · rw [alpha112_constC1_1, hc2_1, hc3_0 1]; norm_num
    · rw [alpha112_constC1_2, hc2_2, hc3_0 2]; norm_num
  set Z := 99 + 70 * Real.sqrt 2
  have hviol_corr : constC5 α 1 0 * (houseMax (X₀ : M) (0 : M)) ^ ((0 : ℝ) - 3 + 1) <
      ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ := by
    rw [alpha112_constC5, mul_one, hZ, hβ 0, show (0 : ℝ) - 3 + 1 = -(2 : ℕ) by norm_num,
      Real.rpow_neg (by linarith), Real.rpow_natCast, show 2 * (Z ^ 2)⁻¹ = 2 / Z ^ 2 by ring,
      div_lt_iff₀ (by positivity : 0 < Z ^ 2)]
    have hcalc : (99 - 70 * Real.sqrt 2) * Z ^ 2 = Z := by
      calc (99 - 70 * Real.sqrt 2) * Z ^ 2 = ((99 - 70 * Real.sqrt 2) * Z) * Z := by ring
        _ = Z := by rw [hprod_unit, one_mul]
    linarith
  have hviol_paper : constC5 α 1 0 * (houseMax (X₀ : M) (0 : M)) ^ ((0 : ℝ) - 3 - 1) <
      ‖linearFactor α lam (σ (X₀ : M)) (σ (0 : M)) 0‖ := by
    refine lt_trans ?_ hviol_corr; rw [alpha112_constC5, mul_one, hZ]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)) two_pos
  exact ⟨hprod, hmin, hc4, hviol_corr, hviol_paper⟩

/-- **Counterexample to the divided coordinate threshold $c_{8i} = c_{4i} / c_7$.**
Over $M = \mathbb{Q}(i)$ with basis $\omega_0 = 1, \omega_1 = 10 + i$ ($c_7 = \sqrt{101}$),
$n = 3, k = 0, c_0 = 1, \varepsilon_0 = 1/2$, $\alpha = (1, 10, 20)$, $\lambda = (-4i, -4i, -4i)$,
and $x = (-50, 5), y = (0, 0)$ ($X_0 = 5i, Y_0 = 0, Z = 5, A = 50$), `embedMax σ = houseMax`, the
product bound, minimality at $0$, and $A \ge c_{8,0}^{\mathrm{paper}}$ hold, yet $|\beta_0| = 1$
exceeds both $c_{9,0}^{\mathrm{paper}} A^{-4}$ and $c_{9,0}^{\mathrm{corr}} A^{-2}$. -/
theorem counterexample_lemma2_constC8 :
    let M := QuadraticAlgebra ℚ (-1) 0; let α : Fin 3 → ℂ := ![1, 10, 20]
    let lam : Fin 3 → ℂ := ![-4 * Complex.I, -4 * Complex.I, -4 * Complex.I]
    let x : Fin 2 → ℤ := ![-50, 5]; let y : Fin 2 → ℤ := ![0, 0]
    let σ : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding (-1)).toRingHom
    ∃ (ω : Module.Basis (Fin 2) ℤ (𝓞 M)) (e : Fin 2 ≃ (M →+* ℂ)),
      let X₀ : 𝓞 M := coordElem ω x; let Y₀ : 𝓞 M := coordElem ω y
      ω 0 = 1 ∧ Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      embedMax σ (X₀ : M) (Y₀ : M) = houseMax (X₀ : M) (Y₀ : M) ∧
      ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) j‖ ≤
        1 * (houseMax (X₀ : M) (Y₀ : M)) ^ (0 : ℝ) ∧
      (∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ ≤
        ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) j‖) ∧
      constC8Paper ω e α lam 1 0 (1 / 2) 0 ≤ coordBound x y ∧
      constC9Paper ω e α 1 0 0 * (coordBound x y) ^ ((0 : ℝ) - 3 - 1) <
        ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ ∧
      constC9Corr ω e α 1 0 0 * (coordBound x y) ^ ((0 : ℝ) - 3 + 1) <
        ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ := by
  dsimp only
  let M := QuadraticAlgebra ℚ (-1) 0; let α : Fin 3 → ℂ := ![1, 10, 20]
  let lam : Fin 3 → ℂ := ![-4 * Complex.I, -4 * Complex.I, -4 * Complex.I]
  let x : Fin 2 → ℤ := ![-50, 5]; let y : Fin 2 → ℤ := ![0, 0]
  let σ : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding (-1)).toRingHom
  have hsf : Squarefree (-1 : ℤ) := IsUnit.squarefree isUnit_one.neg
  have hd4 : (-1 : ℤ) % 4 ≠ 1 := by decide
  let eint : 𝓞 M ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := -1) hsf hd4
  let shear : (Fin 2 → ℤ) ≃ₗ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    { toFun := fun c ↦ ⟨c 0 + 10 * c 1, c 1⟩, invFun := fun z ↦ ![z.re - 10 * z.im, z.im]
      map_add' := fun _ _ ↦ by ext; exacts [by dsimp; ring, rfl]
      map_smul' := fun _ _ ↦ by ext; exacts [by dsimp [zsmul_eq_mul]; ring, rfl]
      left_inv := fun c ↦ by ext i; fin_cases i <;> simp, right_inv := fun z ↦ by ext <;> simp }
  let ω : Module.Basis (Fin 2) ℤ (𝓞 M) :=
    (Pi.basisFun ℤ (Fin 2)).map (shear.trans eint.symm.toLinearEquiv)
  have hω0 : ω 0 = 1 := eint.injective <| by
    rw [show eint (ω 0) = shear (Pi.basisFun ℤ (Fin 2) 0) by simp [ω], map_one]
    ext <;> simp [shear, Pi.basisFun_apply]
  have hω0_coe : (ω 0 : M) = 1 := by rw [hω0]; rfl
  have hω1_coe : (ω 1 : M) = ⟨10, 1⟩ := by
    have h1 : ω 1 = eint.symm ⟨10, 1⟩ := by
      simp only [ω, Module.Basis.map_apply, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
      congr 1; ext <;> simp [shear, Pi.basisFun_apply]
    rw [h1]; exact QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe (d := -1) hsf hd4 ⟨10, 1⟩
  let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding (-1)).toRingHom
  have hσ_ne : σ ≠ σ_neg := fun h ↦
    QuadraticAlgebra.sqrtEmbedding_ne_negSqrtEmbedding (r := (-1 : ℚ)) (by norm_num)
      (AlgHom.ext fun z ↦ RingHom.congr_fun h z)
  have hsurj : Function.Surjective (![σ, σ_neg] : Fin 2 → (M →+* ℂ)) := fun φ ↦ by
    rcases QuadraticAlgebra.algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding φ.toRatAlgHom with h | h
    · exact ⟨0, RingHom.ext fun z ↦ (AlgHom.congr_fun h z).symm⟩
    · exact ⟨1, RingHom.ext fun z ↦ (AlgHom.congr_fun h z).symm⟩
  have hinj_e : Function.Injective (![σ, σ_neg] : Fin 2 → (M →+* ℂ)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [hσ_ne, hσ_ne.symm] at hij ⊢
  let e : Fin 2 ≃ (M →+* ℂ) := Equiv.ofBijective ![σ, σ_neg] ⟨hinj_e, hsurj⟩
  have hα_inj : Function.Injective α := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hα_ne : ∀ j : Fin 3, α j ≠ 0 := by rw [forall_fin_three]; norm_num [α]
  refine ⟨ω, e, hω0, hα_inj, hα_ne, ?_⟩
  set X₀ : 𝓞 M := coordElem ω x; set Y₀ : 𝓞 M := coordElem ω y
  have hrad : QuadraticAlgebra.sqrtRadicand (-1 : ℚ) = Complex.I := by
    rw [QuadraticAlgebra.sqrtRadicand_of_nonpos (by norm_num)]; norm_num
  have hhouse_eq : ∀ z : M, ‖σ z‖ = NumberField.house z := fun z ↦ by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ψ : M →+* ℂ ↦ ‖ψ z‖₊)
    rw [NumberField.house_eq_sup', hφ, coe_nnNorm]
    obtain ⟨k, rfl⟩ := hsurj φ
    fin_cases k <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · rfl
    · symm
      change ‖QuadraticAlgebra.negSqrtEmbedding (-1) z‖ = ‖QuadraticAlgebra.sqrtEmbedding (-1) z‖
      rw [QuadraticAlgebra.negSqrtEmbedding_apply_eq_conj (by norm_num), Complex.norm_conj]
  have hembed := embedMax_eq_houseMax_of_forall_norm_eq σ hhouse_eq (X₀ : M) (Y₀ : M)
  have hX_coe : (X₀ : M) = ⟨0, 5⟩ := by
    simp only [X₀]; rw [coordElem_def, Fin.sum_univ_two,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_zsmul, map_zsmul,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, hω0_coe, hω1_coe]
    change (-50 : ℤ) • ({ re := 1, im := 0 } : M) + (5 : ℤ) • ({ re := 10, im := 1 } : M) = _
    ext; · simp only [Int.reduceNeg, QuadraticAlgebra.mk_zero_eq_C, QuadraticAlgebra.C_one,
             neg_smul, zsmul_eq_mul, Int.cast_ofNat, mul_one, QuadraticAlgebra.smul_mk,
             QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg]
           change (-50 : ℚ) + 5 * 10 = 0; norm_num
    · simp [zsmul_eq_mul]; rfl
  have hY_coe : (Y₀ : M) = 0 := by
    simp only [Y₀]; rw [show y = 0 by ext i; fin_cases i <;> rfl, coordElem_zero]
    simp [NumberField.RingOfIntegers.coe_eq_algebraMap]
  have hσX : σ (X₀ : M) = 5 * Complex.I := by
    rw [hX_coe]; change QuadraticAlgebra.sqrtEmbedding (-1) ⟨0, 5⟩ = _
    rw [QuadraticAlgebra.sqrtEmbedding_apply, hrad]; norm_num
  have hσY : σ (Y₀ : M) = 0 := by rw [hY_coe, map_zero]
  have hA : coordBound x y = 50 := le_antisymm
    (coordBound_le_iff.mpr ⟨by norm_num, by rw [Fin.forall_fin_two]; norm_num [x],
      by rw [Fin.forall_fin_two]; norm_num [y]⟩)
    (by simpa [x] using abs_left_le_coordBound x y 0)
  have hβ_norm : ∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) j‖ = 1 := fun j ↦ by
    rw [linearFactor_apply, hσX, hσY, mul_zero, sub_zero]
    have hj : (5 : ℂ) * Complex.I + lam j = Complex.I := by
      fin_cases j <;> (dsimp [lam]; ring)
    rw [hj, Complex.norm_I]
  have hprod : ‖∏ j : Fin 3, linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) j‖ ≤
      1 * (houseMax (X₀ : M) (Y₀ : M)) ^ (0 : ℝ) := by
    rw [Fin.prod_univ_three, norm_mul, norm_mul, hβ_norm 0, hβ_norm 1, hβ_norm 2]; norm_num
  have hmin : ∀ j : Fin 3, ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ ≤
      ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) j‖ := fun j ↦ by rw [hβ_norm 0, hβ_norm j]
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1 / 2 + 5 * Complex.I, 1 / 2 - 5 * Complex.I], ![-Complex.I / 2, Complex.I / 2]]
  have hTS : T * basisConjMatrix ω e = 1 := by
    have hσ1 : e 0 (ω 1 : M) = 10 + Complex.I := by
      change QuadraticAlgebra.sqrtEmbedding (-1) (ω 1 : M) = _
      rw [hω1_coe, QuadraticAlgebra.sqrtEmbedding_apply, hrad]; norm_num
    have hσn1 : e 1 (ω 1 : M) = 10 - Complex.I := by
      change QuadraticAlgebra.negSqrtEmbedding (-1) (ω 1 : M) = _
      rw [hω1_coe, QuadraticAlgebra.negSqrtEmbedding_apply, hrad]; norm_num
    have hσ0 : e 0 (ω 0 : M) = 1 := by rw [hω0_coe, map_one]
    have hσn0 : e 1 (ω 0 : M) = 1 := by rw [hω0_coe, map_one]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, basisConjMatrix_apply,
      hσ0, hσn0, hσ1, hσn1, T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨⟨by ring, by linear_combination 10 * Complex.I_sq⟩,
      ⟨by ring, by linear_combination -Complex.I_sq⟩⟩
  have hnorm_T00 : ‖(1 / 2 + 5 * Complex.I : ℂ)‖ = Real.sqrt 101 / 2 := by
    have hsq : ‖(1 / 2 + 5 * Complex.I : ℂ)‖ ^ 2 = (Real.sqrt 101 / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, div_pow, Real.sq_sqrt (by norm_num), Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (1 / 2 + 5 * Complex.I : ℂ), Real.sqrt_nonneg 101]
  have h10_sqrt : (10 : ℝ) < Real.sqrt 101 := by
    nlinarith [Real.sqrt_nonneg 101, show (10 : ℝ) ^ 2 < (Real.sqrt 101) ^ 2 by
      rw [Real.sq_sqrt (by norm_num)]; norm_num]
  have hc7 : constC7 ω e = Real.sqrt 101 := by
    rw [constC7_def, Matrix.inv_eq_left_inv hTS]
    have hrow0 : ∑ j : Fin 2, ‖T 0 j‖ = Real.sqrt 101 := by
      rw [Fin.sum_univ_two]
      change ‖(1 / 2 + 5 * Complex.I : ℂ)‖ + ‖(1 / 2 - 5 * Complex.I : ℂ)‖ = Real.sqrt 101
      have hc : starRingEnd ℂ (1 / 2 + 5 * Complex.I) = 1 / 2 - 5 * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [← hc, Complex.norm_conj, hnorm_T00]; ring
    have hrow1 : ∑ j : Fin 2, ‖T 1 j‖ = 1 := by
      rw [Fin.sum_univ_two]; change ‖(-Complex.I / 2 : ℂ)‖ + ‖(Complex.I / 2 : ℂ)‖ = 1
      rw [norm_div, norm_div, norm_neg, Complex.norm_I]; norm_num
    refine le_antisymm ?_ (by have := sum_norm_le_rowSumNorm T 0; rwa [hrow0] at this)
    rw [rowSumNorm_def, ← Real.coe_toNNReal (Real.sqrt 101) (Real.sqrt_nonneg 101)]
    refine NNReal.coe_mono (Finset.sup_le fun i _ ↦ ?_)
    have hi : ((∑ j : Fin 2, ‖T i j‖₊ : NNReal) : ℝ) ≤ Real.sqrt 101 := by
      push_cast; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact hrow0.le
      · rw [Fin.eq_zero j, Fin.succ_zero_eq_one, hrow1]; linarith
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hi
  have hc1_1 : constC1 α 0 1 = 9 := by
    rw [constC1_def]; change ‖(10 : ℂ) - 1‖ * min 1 (1 / ‖(1 : ℂ)‖) = 9; norm_num
  have hc1_2 : constC1 α 0 2 = 19 := by
    rw [constC1_def]; change ‖(20 : ℂ) - 1‖ * min 1 (1 / ‖(1 : ℂ)‖) = 19; norm_num
  have hc2_1 : constC2 α 1 0 1 = 10 := by
    rw [constC2_def, Real.one_rpow]; change 1 * max 1 (‖(10 : ℂ)‖ / ‖(1 : ℂ)‖) = 10; norm_num
  have hc2_2 : constC2 α 1 0 2 = 20 := by
    rw [constC2_def, Real.one_rpow]; change 1 * max 1 (‖(20 : ℂ)‖ / ‖(1 : ℂ)‖) = 20; norm_num
  have hc3_1 : constC3 α lam 0 1 = 36 := by
    rw [constC3_def]; change max ‖(-4 * Complex.I : ℂ) - (-4 * Complex.I)‖
      (‖(1 : ℂ) * (-4 * Complex.I) - 10 * (-4 * Complex.I)‖ / ‖(1 : ℂ)‖) = 36
    rw [sub_self, norm_zero, show (1 : ℂ) * (-4 * Complex.I) - 10 * (-4 * Complex.I) =
      36 * Complex.I by ring, norm_mul, Complex.norm_I]; norm_num
  have hc3_2 : constC3 α lam 0 2 = 76 := by
    rw [constC3_def]; change max ‖(-4 * Complex.I : ℂ) - (-4 * Complex.I)‖
      (‖(1 : ℂ) * (-4 * Complex.I) - 20 * (-4 * Complex.I)‖ / ‖(1 : ℂ)‖) = 76
    rw [sub_self, norm_zero, show (1 : ℂ) * (-4 * Complex.I) - 20 * (-4 * Complex.I) =
      76 * Complex.I by ring, norm_mul, Complex.norm_I]; norm_num
  have hc4 : constC4 α lam 1 0 (1 / 2) 0 ≤ 16 :=
    constC4_fin3_zero_le α lam 1 16 (by norm_num)
      (by rw [hc1_1, hc2_1, hc3_1]; norm_num) (by rw [hc1_2, hc2_2, hc3_2]; norm_num)
  have hc8_paper : constC8Paper ω e α lam 1 0 (1 / 2) 0 ≤ coordBound x y := by
    rw [constC8Paper_def, hc7, hA, div_le_iff₀ (by linarith)]; nlinarith
  have hc5 : constC5 α 1 0 = 4 / 171 := by
    rw [constC5_def]; have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.prod_pair (by decide), hc1_1, hc1_2]; norm_num
  have hviol_paper : constC9Paper ω e α 1 0 0 * (coordBound x y) ^ ((0 : ℝ) - 3 - 1) <
      ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ := by
    rw [constC9Paper_def, hc5, hc7, hA, hβ_norm 0,
      show ((3 : ℕ) : ℝ) + 1 - 0 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num),
      show (0 : ℝ) - 3 - 1 = -(4 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hviol_corr : constC9Corr ω e α 1 0 0 * (coordBound x y) ^ ((0 : ℝ) - 3 + 1) <
      ‖linearFactor α lam (σ (X₀ : M)) (σ (Y₀ : M)) 0‖ := by
    rw [constC9Corr_def, hc5, hc7, hA, hβ_norm 0,
      show ((3 : ℕ) : ℝ) - 1 - 0 = (2 : ℕ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (by norm_num), show (0 : ℝ) - 3 + 1 = -(2 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  exact ⟨hembed, hprod, hmin, hc8_paper, hviol_paper, hviol_corr⟩

end Counterexamples

end Papers.arxiv_2102_09942
