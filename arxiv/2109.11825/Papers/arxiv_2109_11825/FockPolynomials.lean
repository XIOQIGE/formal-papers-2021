module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Analysis.SpecialFunctions.UpperGammaAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Polynomial Subspaces, Reproducing Kernels, and Incomplete Gamma Asymptotics in Fock Space

This module formalizes Sections 2 and 3 of Karlheinz Gröchenig and Joaquim Ortega-Cerdà
(*Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock Space*, `arXiv:2109.11825`) in
`namespace Papers.arxiv_2109_11825`, built directly on the Bargmann–Fock Hilbert space
`Complex.BargmannFockSpace Real.pi` (weight `exp (-π * ‖z‖ ^ 2)`), Mathlib's
`RKHS.instRKHSSubmodule`, and `Real.upperIncompleteGamma` / `Real.regularizedUpperGamma`:

1. **Polynomial subspaces (`fockPolySubspace`)**: the finite-dimensional Hilbert subspaces
   `fockPolySubspace n` of polynomials of degree at most `n` in `BargmannFockSpace Real.pi`,
   with orthonormal monomial basis `fockPolyBasis n`, dimension `n + 1`, canonical embedding
   `polynomialToBargmannFock` from `Polynomial ℂ`, density of `⋃ n, fockPolySubspace n` in
   `BargmannFockSpace Real.pi`, and the non-membership witness
   `fockKernel Real.pi 1 ∉ fockPolySubspace n`.
2. **Polynomial reproducing kernel (`fockPolyKernelVal`)**: explicit evaluation and normalization
   of `RKHS.scalarKer (fockPolySubspace n)` and `RKHS.normKerFun (fockPolySubspace n)`,
   diagonal bounds `1 ≤ ‖k_{n, z}‖ ^ 2 ≤ exp (π * ‖z‖ ^ 2)`, and pairings with
   `fockKernel Real.pi` and `fockNormKernel Real.pi`.
3. **Disk moments, complex incomplete Gamma, kernel identity, and energy concentration**:
   exact disk integrals of `‖z‖ ^ (2 * k)` against `gaussianPlanarMeasure Real.pi`, the entire
   complex upper incomplete Gamma function `complexUpperIncompleteGammaNat n ζ`, the Erlang kernel
   identity `k_n(z, w) = exp (π z conj w) * Γ(n + 1, π z conj w) / n!`, and outer-disk polynomial
   energy concentration.
4. **Incomplete Gamma asymptotics, kernel equivalence, off-diagonal estimate, and errata**:
   Proposition `asympt1` (items (i)–(v), with item (ii) repaired from `erf` to `erfc`), Corollary
   `kernequ` (`k_n(z, z) ≍ exp (π |z|²)` on `π |z|² ≤ n + √n * τ`), the off-diagonal bulk
   estimate Lemma `offd`, and compiling counterexamples to the two source discrepancies in
   Section 3.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `instFactZeroLtPi`, `fockPolySubspace`, `fockPolySubspace_mono`, `fockPolyBasis`,
  `finrank_fockPolySubspace`, `polynomialToBargmannFock`, `mem_fockPolySubspace_iff`,
  `dense_iUnion_fockPolySubspace`, `exists_fockPolySubspace_norm_sub_lt`,
  `fockKernel_one_notMem_fockPolySubspace`
- `fockPolyKernelVal`, `fockPolyKernelVal_conj_symm`, `fockPolyKernelVal_diag`,
  `coe_scalarKer_fockPolySubspace_eq_sum`, `scalarKer_fockPolySubspace_apply`,
  `inner_scalarKer_fockPolySubspace`, `norm_scalarKer_fockPolySubspace_sq`,
  `one_le_norm_scalarKer_fockPolySubspace_sq`, `scalarKer_fockPolySubspace_ne_zero`,
  `norm_scalarKer_fockPolySubspace_sq_le_exp`,
  `inner_fockKernel_coe_scalarKer_fockPolySubspace`,
  `inner_fockNormKernel_coe_normKerFun_fockPolySubspace`,
  `inner_fockNormKernel_coe_normKerFun_fockPolySubspace_self`
- `setIntegral_closedBall_norm_pow_mul_exp`,
  `setIntegral_closedBall_norm_pow_gaussianPlanarMeasure`, `complexUpperIncompleteGammaNat`,
  `complexUpperIncompleteGammaNat_eq_exp_mul_sum`, `complexUpperIncompleteGammaNat_ofReal`,
  `hasDerivAt_complexUpperIncompleteGammaNat`,
  `fockPolyKernelVal_eq_exp_mul_complexUpperIncompleteGammaNat`,
  `norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma`,
  `norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div`,
  `setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma`,
  `setIntegral_compl_closedBall_norm_sq_mul_exp_le`
- `regularizedUpperGamma_nat_succ_eq_div`, `exists_tau_upperIncompleteGamma_div_factorial_lt`,
  `quarter_erfc_le_upperIncompleteGamma_div_factorial`,
  `one_sub_upperIncompleteGamma_div_factorial_le_exp`,
  `tendsto_upperIncompleteGamma_div_factorial_atTop`,
  `tendstoUniformlyOn_upperIncompleteGamma_div_factorial`,
  `one_sub_upperIncompleteGamma_div_factorial_le_exp_of_le`,
  `half_lt_upperIncompleteGamma_self_div_factorial`,
  `not_exists_quarter_erf_le_upperIncompleteGamma_div_factorial`, `eq_w12_counterexample`,
  `quarter_erfc_mul_exp_le_norm_scalarKer_fockPolySubspace_sq`,
  `norm_scalarKer_fockPolySubspace_sq_asymp`,
  `exists_norm_complexUpperIncompleteGammaNat_div_sub_le`

## Source correspondence

From `mz-fock-final.tex` (Sections 2–3), inside
`namespace Papers.arxiv_2109_11825`:

- ``: `fockPolyKernelVal`, `coe_scalarKer_fockPolySubspace_eq_sum`,
  `scalarKer_fockPolySubspace_apply`, `inner_scalarKer_fockPolySubspace`,
  `norm_scalarKer_fockPolySubspace_sq`.
- ``: `setIntegral_closedBall_norm_pow_mul_exp`,
  `setIntegral_closedBall_norm_pow_gaussianPlanarMeasure`.
- ``: `fockPolyKernelVal_eq_exp_mul_complexUpperIncompleteGammaNat`,
  `norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma`,
  `norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div`.
- ``, ``:
  `setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma`,
  `setIntegral_compl_closedBall_norm_sq_mul_exp_le`.
- ``: refuted by `eq_w12_counterexample` (see Source discrepancies).
- ``:
  - item (i): `exists_tau_upperIncompleteGamma_div_factorial_lt`
  - item (ii) (repaired with `erfc`): `quarter_erfc_le_upperIncompleteGamma_div_factorial`;
    original `erf` typo refuted by `not_exists_quarter_erf_le_upperIncompleteGamma_div_factorial`
  - item (iii): `one_sub_upperIncompleteGamma_div_factorial_le_exp`
  - item (iv): `tendsto_upperIncompleteGamma_div_factorial_atTop`,
    `tendstoUniformlyOn_upperIncompleteGamma_div_factorial`,
    `one_sub_upperIncompleteGamma_div_factorial_le_exp_of_le`
  - item (v): `Papers.arxiv_2109_11825.half_lt_upperIncompleteGamma_self_div_factorial`
- ``:
  `Papers.arxiv_2109_11825.quarter_erfc_mul_exp_le_norm_scalarKer_fockPolySubspace_sq`,
  `Papers.arxiv_2109_11825.norm_scalarKer_fockPolySubspace_sq_asymp`.
- ``, ``:
  `Papers.arxiv_2109_11825.exists_norm_complexUpperIncompleteGammaNat_div_sub_le`.

## Formalization Notes

1. In `mz-fock-final.tex` (lines 481–482, `` item (ii)), the displayed constant
   `C(\tau) = \frac{1}{4}\mathrm{erf}(\tau / \sqrt{2})` is a typo for
   `\frac{1}{4}\mathrm{erfc}(\tau / \sqrt{2})` (which the paper's own proof on lines 517–518 uses).
   At `\tau = 6`, for every `n ≥ 36` one has `\Gamma(n + 1, n + 6\sqrt{n}) / n! ≤ e^{-9} < 1/12 <
   (1/4)\mathrm{erf}(6/\sqrt{2})`, formalized in
   `Papers.arxiv_2109_11825.not_exists_quarter_erf_le_upperIncompleteGamma_div_factorial`; the
   repaired bound is
   `Papers.arxiv_2109_11825.quarter_erfc_le_upperIncompleteGamma_div_factorial`.
2. In `mz-fock-final.tex` (lines 459–464, ``), the upper bound
   `\frac{\tau^2 - 1}{3} e^{-\tau^2/2} \frac{1}{\sqrt{2\pi a}}` is strictly negative for every
   `0 < \tau < 1` and `a > 0`, whereas the left-hand side is an absolute value (`≥ 0`). This is
   refuted at `a = 1, \tau = 1/2` by `Papers.arxiv_2109_11825.eq_w12_counterexample`.
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate Polynomial

/-! ### 1. Polynomial Subspaces `fockPolySubspace` and Canonical Bridge to `Polynomial ℂ` -/

/-- Positivity of `Real.pi` registered as a scoped `Fact` for `BargmannFockSpace Real.pi`. -/
scoped instance instFactZeroLtPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- The complex subspace `𝒫_n` of holomorphic polynomials of degree at most `n` inside
`BargmannFockSpace Real.pi`, defined as the linear span of `fockMonomial Real.pi k` for `k ≤ n`. -/
def fockPolySubspace (n : ℕ) : Submodule ℂ (BargmannFockSpace Real.pi) :=
  Submodule.span ℂ (fockMonomial Real.pi '' Set.Iic n)

/-- Definitional equation for `Papers.arxiv_2109_11825.fockPolySubspace`. -/
theorem fockPolySubspace_def (n : ℕ) :
    fockPolySubspace n = Submodule.span ℂ (fockMonomial Real.pi '' Set.Iic n) := by rfl

/-- Every normalized monomial `fockMonomial Real.pi k` with `k ≤ n` lies in
`fockPolySubspace n`. -/
theorem fockMonomial_mem_fockPolySubspace {k n : ℕ} (hkn : k ≤ n) :
    fockMonomial Real.pi k ∈ fockPolySubspace n :=
  Submodule.subset_span ⟨k, hkn, rfl⟩

/-- Nestedness of polynomial subspaces: `m ≤ n` implies
`fockPolySubspace m ≤ fockPolySubspace n`. -/
theorem fockPolySubspace_mono : Monotone fockPolySubspace := fun _ _ hmn ↦
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))

/-- Each polynomial subspace `fockPolySubspace n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalFockPolySubspace (n : ℕ) :
    FiniteDimensional ℂ (fockPolySubspace n) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Iic n).image (fockMonomial Real.pi))

/-- Each polynomial subspace `fockPolySubspace n` is a complete Hilbert subspace. -/
instance instCompleteSpaceFockPolySubspace (n : ℕ) : CompleteSpace (fockPolySubspace n) :=
  FiniteDimensional.completeSpace ℂ (fockPolySubspace n)

private lemma orthonormal_fockPolyVec (n : ℕ) :
    Orthonormal ℂ (fun k : Fin (n + 1) ↦
      (⟨fockMonomial Real.pi k.1, fockMonomial_mem_fockPolySubspace (Nat.le_of_lt_succ k.2)⟩ :
        fockPolySubspace n)) :=
  orthonormal_iff_ite.mpr fun j k ↦ by
    change ⟪fockMonomial Real.pi j.1, fockMonomial Real.pi k.1⟫_ℂ = if j = k then 1 else 0
    rw [orthonormal_iff_ite.mp (orthonormal_fockMonomial (α := Real.pi)) j.1 k.1]
    simp [Fin.ext_iff]

private lemma top_le_span_fockPolyVec (n : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun k : Fin (n + 1) ↦
      (⟨fockMonomial Real.pi k.1, fockMonomial_mem_fockPolySubspace (Nat.le_of_lt_succ k.2)⟩ :
        fockPolySubspace n)) := by
  intro ⟨x, hx⟩ _
  have hmap : Submodule.map (fockPolySubspace n).subtype
      (Submodule.span ℂ (Set.range fun k : Fin (n + 1) ↦
        (⟨fockMonomial Real.pi k.1, fockMonomial_mem_fockPolySubspace (Nat.le_of_lt_succ k.2)⟩ :
          fockPolySubspace n))) = fockPolySubspace n := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span ℂ) (Set.ext fun y ↦ ?_)
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iic, Function.comp_apply,
      Submodule.coe_subtype]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩,
      fun ⟨k, hk, hy⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hy⟩⟩
  rcases (hmap.symm ▸ hx) with ⟨y, hy, hyx⟩
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

/-- Orthonormal monomial basis `(e_0, …, e_n)` of `fockPolySubspace n`. -/
def fockPolyBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℂ (fockPolySubspace n) :=
  OrthonormalBasis.mk (orthonormal_fockPolyVec n) (top_le_span_fockPolyVec n)

/-- Coercion of `fockPolyBasis n k` into `BargmannFockSpace Real.pi` equals
`fockMonomial Real.pi k`. -/
@[simp, grind =] theorem coe_fockPolyBasis_apply (n : ℕ) (k : Fin (n + 1)) :
    ((fockPolyBasis n k : fockPolySubspace n) : BargmannFockSpace Real.pi) =
      fockMonomial Real.pi k :=
  congrArg Subtype.val <| congrFun
    (OrthonormalBasis.coe_mk (orthonormal_fockPolyVec n) (top_le_span_fockPolyVec n)) k

/-- Dimension of `fockPolySubspace n`: `Module.finrank ℂ (fockPolySubspace n) = n + 1`. -/
theorem finrank_fockPolySubspace (n : ℕ) : Module.finrank ℂ (fockPolySubspace n) = n + 1 := by
  simpa using Module.finrank_eq_card_basis (fockPolyBasis n).toBasis

/-- Every polynomial subspace `fockPolySubspace n` is nontrivial (contains `e_0`). -/
instance instNontrivialFockPolySubspace (n : ℕ) : Nontrivial (fockPolySubspace n) :=
  ⟨⟨fockMonomial Real.pi 0, fockMonomial_mem_fockPolySubspace (Nat.zero_le n)⟩, 0, fun h ↦ by
    have h0 : fockMonomial Real.pi 0 0 = 0 := by
      simpa using congrArg (fun p : fockPolySubspace n ↦ (p : BargmannFockSpace Real.pi) 0) h
    simp [fockMonomial_apply] at h0⟩

/-- Canonical embedding of an algebraic complex polynomial `p : Polynomial ℂ` into
`BargmannFockSpace Real.pi`. -/
def polynomialToBargmannFock (p : Polynomial ℂ) : BargmannFockSpace Real.pi :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    (p.coeff k / ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ)) • fockMonomial Real.pi k

/-- Definitional equation for `Papers.arxiv_2109_11825.polynomialToBargmannFock`. -/
theorem polynomialToBargmannFock_def (p : Polynomial ℂ) :
    polynomialToBargmannFock p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (p.coeff k / ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ)) •
          fockMonomial Real.pi k := by rfl

private lemma coe_sum_bargmannFock {ι : Type*} (s : Finset ι)
    (g : ι → BargmannFockSpace Real.pi) (z : ℂ) :
    (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := by
  have h := map_sum (RKHS.eval (BargmannFockSpace Real.pi) z) g s
  simp only [RKHS.eval_apply] at h
  exact h

/-- Pointwise evaluation of `polynomialToBargmannFock p` coincides with `p.eval`. -/
@[simp, grind =] theorem polynomialToBargmannFock_apply (p : Polynomial ℂ) (z : ℂ) :
    polynomialToBargmannFock p z = p.eval z := by
  rw [polynomialToBargmannFock_def, coe_sum_bargmannFock, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt : ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (div_pos (pow_pos Real.pi_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))).ne'
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockMonomial_apply, ← mul_assoc,
    div_mul_cancel₀ _ hsqrt]

/-- `polynomialToBargmannFock` sends `0` to `0`. -/
@[simp] theorem polynomialToBargmannFock_zero : polynomialToBargmannFock 0 = 0 :=
  RKHS.ext fun z ↦ by simp

/-- `polynomialToBargmannFock` preserves addition. -/
@[simp] theorem polynomialToBargmannFock_add (p q : Polynomial ℂ) :
    polynomialToBargmannFock (p + q) = polynomialToBargmannFock p + polynomialToBargmannFock q :=
  RKHS.ext fun z ↦ by simp

/-- `polynomialToBargmannFock` preserves complex scalar multiplication. -/
@[simp] theorem polynomialToBargmannFock_smul (c : ℂ) (p : Polynomial ℂ) :
    polynomialToBargmannFock (c • p) = c • polynomialToBargmannFock p :=
  RKHS.ext fun z ↦ by simp

/-- A polynomial of `natDegree ≤ n` embeds into `fockPolySubspace n`. -/
theorem polynomialToBargmannFock_mem_fockPolySubspace {p : Polynomial ℂ} {n : ℕ}
    (hp : p.natDegree ≤ n) : polynomialToBargmannFock p ∈ fockPolySubspace n := by
  rw [polynomialToBargmannFock_def]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ <|
    fockMonomial_mem_fockPolySubspace ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hp)

/-- Characterization of `fockPolySubspace n`: an element of `BargmannFockSpace Real.pi` lies in
`fockPolySubspace n` iff it agrees pointwise with a complex polynomial of `natDegree ≤ n`. -/
theorem mem_fockPolySubspace_iff (n : ℕ) (f : BargmannFockSpace Real.pi) :
    f ∈ fockPolySubspace n ↔ ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  constructor
  · intro hf
    rw [fockPolySubspace_def] at hf
    refine Submodule.span_induction (p := fun g _ ↦
      ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, g z = p.eval z) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨Polynomial.C ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ) * Polynomial.X ^ k,
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk, fun z ↦ by simp [fockMonomial_apply]⟩
    · exact ⟨0, Nat.zero_le n, fun z ↦ by simp⟩
    · rintro g₁ g₂ _ _ ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
      exact ⟨p₁ + p₂, (Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂),
        fun z ↦ by simp [h₁ z, h₂ z]⟩
    · rintro c g _ ⟨p, hp, h⟩
      exact ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp,
        fun z ↦ by simp [h z]⟩
  · rintro ⟨p, hdeg, heq⟩
    have hfp : f = polynomialToBargmannFock p := RKHS.ext fun z ↦ by simp [heq z]
    exact hfp ▸ polynomialToBargmannFock_mem_fockPolySubspace hdeg

/-- Density of holomorphic polynomials in `BargmannFockSpace Real.pi`. -/
theorem dense_iUnion_fockPolySubspace :
    Dense (⋃ n : ℕ, (fockPolySubspace n : Set (BargmannFockSpace Real.pi))) := by
  have hdense : Dense (Submodule.span ℂ (Set.range (fockMonomial Real.pi)) :
      Set (BargmannFockSpace Real.pi)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact orthogonal_span_fockMonomial_eq_bot (α := Real.pi)
  refine hdense.mono fun x hx ↦ Submodule.span_induction (p := fun y _ ↦
    y ∈ ⋃ n : ℕ, (fockPolySubspace n : Set (BargmannFockSpace Real.pi))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩; exact Set.mem_iUnion.mpr ⟨k, fockMonomial_mem_fockPolySubspace le_rfl⟩
  · exact Set.mem_iUnion.mpr ⟨0, (fockPolySubspace 0).zero_mem⟩
  · intro _ _ _ _ hy₁ hy₂
    rcases Set.mem_iUnion.mp hy₁ with ⟨m₁, hm₁⟩
    rcases Set.mem_iUnion.mp hy₂ with ⟨m₂, hm₂⟩
    exact Set.mem_iUnion.mpr ⟨max m₁ m₂, (fockPolySubspace (max m₁ m₂)).add_mem
      (fockPolySubspace_mono (le_max_left m₁ m₂) hm₁)
      (fockPolySubspace_mono (le_max_right m₁ m₂) hm₂)⟩
  · intro c _ _ hy
    rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
    exact Set.mem_iUnion.mpr ⟨m, (fockPolySubspace m).smul_mem c hm⟩

/-- Norm approximation in `BargmannFockSpace Real.pi` by elements of `fockPolySubspace n`. -/
theorem exists_fockPolySubspace_norm_sub_lt (f : BargmannFockSpace Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ p : fockPolySubspace n, ‖f - (p : BargmannFockSpace Real.pi)‖ < ε := by
  obtain ⟨g, hdist, hg⟩ := Metric.dense_iff.mp dense_iUnion_fockPolySubspace f ε hε
  rcases Set.mem_iUnion.mp hg with ⟨n, hn⟩
  exact ⟨n, ⟨g, hn⟩, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hdist⟩

/-- Non-membership witness: the reproducing kernel `fockKernel Real.pi 1` (representing `e^{π z}`)
does not belong to `fockPolySubspace n` for any `n : ℕ`. -/
theorem fockKernel_one_notMem_fockPolySubspace (n : ℕ) :
    fockKernel Real.pi 1 ∉ fockPolySubspace n := by
  intro hmem
  have horth : ⟪fockMonomial Real.pi (n + 1), fockKernel Real.pi 1⟫_ℂ = 0 := by
    rw [fockPolySubspace_def] at hmem
    refine Submodule.span_induction (p := fun g _ ↦ ⟪fockMonomial Real.pi (n + 1), g⟫_ℂ = 0)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [inner_add_right, h₁, h₂])
      (fun _ _ _ h ↦ by simp [inner_smul_right, h]) hmem
    rintro _ ⟨k, hk, rfl⟩
    exact (orthonormal_fockMonomial (α := Real.pi)).2 (Nat.ne_of_gt (Nat.lt_succ_of_le hk))
  have hzero : ((Real.sqrt (Real.pi ^ (n + 1) / (n + 1).factorial) : ℝ) : ℂ) = 0 := by
    have hval : ⟪fockKernel Real.pi 1, fockMonomial Real.pi (n + 1)⟫_ℂ =
        ((Real.sqrt (Real.pi ^ (n + 1) / (n + 1).factorial) : ℝ) : ℂ) := by
      rw [inner_fockKernel_left, fockMonomial_apply, one_pow, mul_one]
    rw [← hval, ← inner_conj_symm, horth, map_zero]
  exact (Real.sqrt_pos.mpr (div_pos (pow_pos Real.pi_pos _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)))).ne' (Complex.ofReal_eq_zero.mp hzero)

/-! ### 2. Reproducing Kernel `k_n(z, w)` and Normalized Kernel Identities -/

/-- Closed-form polynomial reproducing kernel value
`k_n(z, w) = ∑ k ∈ Finset.range (n + 1), (π * z * conj w) ^ k / k!`. -/
def fockPolyKernelVal (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((Real.pi : ℂ) * z * starRingEnd ℂ w) ^ k / (k.factorial : ℂ)

/-- Definitional equation for `Papers.arxiv_2109_11825.fockPolyKernelVal`. -/
theorem fockPolyKernelVal_def (n : ℕ) (z w : ℂ) :
    fockPolyKernelVal n z w =
      ∑ k ∈ Finset.range (n + 1),
        ((Real.pi : ℂ) * z * starRingEnd ℂ w) ^ k / (k.factorial : ℂ) := by rfl

/-- Hermitian symmetry `conj (fockPolyKernelVal n z w) = fockPolyKernelVal n w z`. -/
theorem fockPolyKernelVal_conj_symm (n : ℕ) (z w : ℂ) :
    starRingEnd ℂ (fockPolyKernelVal n z w) = fockPolyKernelVal n w z := by
  rw [fockPolyKernelVal_def, fockPolyKernelVal_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_div₀, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_natCast,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 2; ring

/-- Diagonal evaluation `fockPolyKernelVal n z z = ∑ k ≤ n, (π * ‖z‖ ^ 2) ^ k / k!`. -/
theorem fockPolyKernelVal_diag (n : ℕ) (z : ℂ) :
    fockPolyKernelVal n z z =
      ((∑ k ∈ Finset.range (n + 1), (Real.pi * ‖z‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [fockPolyKernelVal_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc, mul_comm z, Complex.conj_mul']

/-- Expansion of `RKHS.scalarKer (fockPolySubspace n) w` in the normalized monomial basis. -/
theorem coe_scalarKer_fockPolySubspace_eq_sum (n : ℕ) (w : ℂ) :
    (RKHS.scalarKer (fockPolySubspace n) w : BargmannFockSpace Real.pi) =
      ∑ k ∈ Finset.range (n + 1),
        starRingEnd ℂ (fockMonomial Real.pi k w) • fockMonomial Real.pi k := by
  have hcoe := congrArg (fun p : fockPolySubspace n ↦ (p : BargmannFockSpace Real.pi))
    ((fockPolyBasis n).sum_repr' (RKHS.scalarKer (fockPolySubspace n) w)).symm
  rw [Submodule.coe_sum] at hcoe
  rw [hcoe, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, coe_fockPolyBasis_apply, RKHS.inner_scalarKer_right,
    ← RKHS.coe_coe (fockPolySubspace n) (fockPolyBasis n k), coe_fockPolyBasis_apply]

/-- Pointwise evaluation `RKHS.scalarKer (fockPolySubspace n) w z = fockPolyKernelVal n z w`. -/
theorem scalarKer_fockPolySubspace_apply (n : ℕ) (w z : ℂ) :
    RKHS.scalarKer (fockPolySubspace n) w z = fockPolyKernelVal n z w := by
  rw [← RKHS.coe_coe (fockPolySubspace n), coe_scalarKer_fockPolySubspace_eq_sum,
    coe_sum_bargmannFock, fockPolyKernelVal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockMonomial_apply, fockMonomial_apply,
    map_mul, Complex.conj_ofReal, map_pow]
  have hsq : ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ) *
      ((Real.sqrt (Real.pi ^ k / k.factorial) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ k / (k.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [mul_pow, mul_pow, ← div_mul_eq_mul_div, ← mul_assoc,
    mul_right_comm _ (starRingEnd ℂ w ^ k), hsq]; ring

/-- Inner product between two reproducing kernels of `fockPolySubspace n`. -/
theorem inner_scalarKer_fockPolySubspace (n : ℕ) (z w : ℂ) :
    ⟪RKHS.scalarKer (fockPolySubspace n) z, RKHS.scalarKer (fockPolySubspace n) w⟫_ℂ =
      fockPolyKernelVal n z w := by
  rw [RKHS.inner_scalarKer_left, scalarKer_fockPolySubspace_apply]

/-- Squared norm of the reproducing kernel `RKHS.scalarKer (fockPolySubspace n) z`. -/
theorem norm_scalarKer_fockPolySubspace_sq (n : ℕ) (z : ℂ) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (Real.pi * ‖z‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_scalarKer_fockPolySubspace, fockPolyKernelVal_diag]
  exact Complex.ofReal_re _

/-- Uniform lower bound `1 ≤ ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2`. -/
theorem one_le_norm_scalarKer_fockPolySubspace_sq (n : ℕ) (z : ℂ) :
    1 ≤ ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 := by
  rw [norm_scalarKer_fockPolySubspace_sq,
    show (1 : ℝ) = (Real.pi * ‖z‖ ^ 2) ^ 0 / ((0 : ℕ).factorial : ℝ) by simp]
  exact Finset.single_le_sum (f := fun k : ℕ ↦ (Real.pi * ‖z‖ ^ 2) ^ k / (k.factorial : ℝ))
    (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos n))

/-- Every reproducing kernel vector `RKHS.scalarKer (fockPolySubspace n) z` is nonzero. -/
theorem scalarKer_fockPolySubspace_ne_zero (n : ℕ) (z : ℂ) :
    RKHS.scalarKer (fockPolySubspace n) z ≠ 0 := fun h ↦ by
  have h1 := one_le_norm_scalarKer_fockPolySubspace_sq n z
  rw [h, norm_zero, zero_pow two_ne_zero] at h1; linarith

/-- Universal exponential upper bound `‖k_{n, z}‖ ^ 2 ≤ exp (π * ‖z‖ ^ 2)`. -/
theorem norm_scalarKer_fockPolySubspace_sq_le_exp (n : ℕ) (z : ℂ) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤ Real.exp (Real.pi * ‖z‖ ^ 2) := by
  rw [norm_scalarKer_fockPolySubspace_sq]
  exact Real.sum_le_exp_of_nonneg (by positivity) (n + 1)

/-- Pairing between the full Fock kernel and the polynomial reproducing kernel. -/
theorem inner_fockKernel_coe_scalarKer_fockPolySubspace (n : ℕ) (z w : ℂ) :
    ⟪fockKernel Real.pi z,
        (RKHS.scalarKer (fockPolySubspace n) w : BargmannFockSpace Real.pi)⟫_ℂ =
      fockPolyKernelVal n z w := by
  rw [inner_fockKernel_left, RKHS.coe_coe, scalarKer_fockPolySubspace_apply]

/-- Pairing between the normalized full Fock kernel and the normalized polynomial kernel. -/
theorem inner_fockNormKernel_coe_normKerFun_fockPolySubspace (n : ℕ) (z w : ℂ) :
    ⟪fockNormKernel Real.pi z,
        (RKHS.normKerFun (fockPolySubspace n) w : BargmannFockSpace Real.pi)⟫_ℂ =
      fockPolyKernelVal n z w /
        (Real.exp (Real.pi / 2 * ‖z‖ ^ 2) * ‖RKHS.scalarKer (fockPolySubspace n) w‖) := by
  rw [inner_fockNormKernel_left, RKHS.coe_coe, RKHS.normKerFun_eq_smul, RKHS.coe_smul,
    Pi.smul_apply, smul_eq_mul, scalarKer_fockPolySubspace_apply,
    show -(Real.pi / 2) * ‖z‖ ^ 2 = -(Real.pi / 2 * ‖z‖ ^ 2) by ring, Real.exp_neg,
    Complex.ofReal_inv, RCLike.ofReal_eq_complex_ofReal, div_eq_mul_inv (fockPolyKernelVal n z w),
    mul_inv]
  ring

/-- Diagonal pairing between normalized full and polynomial Fock kernels:
`⟪k̃_z, k̃_{n, z}⟫_ℂ = ‖k_{n, z}‖ / exp (π / 2 * ‖z‖ ^ 2)`. -/
theorem inner_fockNormKernel_coe_normKerFun_fockPolySubspace_self (n : ℕ) (z : ℂ) :
    ⟪fockNormKernel Real.pi z,
        (RKHS.normKerFun (fockPolySubspace n) z : BargmannFockSpace Real.pi)⟫_ℂ =
      ((‖RKHS.scalarKer (fockPolySubspace n) z‖ / Real.exp (Real.pi / 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [inner_fockNormKernel_coe_normKerFun_fockPolySubspace, fockPolyKernelVal_diag,
    ← norm_scalarKer_fockPolySubspace_sq, Complex.ofReal_pow, Complex.ofReal_div]
  have hker : (‖RKHS.scalarKer (fockPolySubspace n) z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (scalarKer_fockPolySubspace_ne_zero n z))
  have hexp : (Real.exp (Real.pi / 2 * ‖z‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp [hker, hexp]

/-! ### 3. Disk Moments, Complex Upper Incomplete Gamma, Lemma `rkf`, and Lemma `energy` -/

private lemma setIntegral_gaussianPlanarMeasure_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℂ} (hs : MeasurableSet s) (f : ℂ → E) :
    (∫ z in s, f z ∂gaussianPlanarMeasure Real.pi) =
      ∫ z in s, Real.exp (-Real.pi * ‖z‖ ^ 2) • f z := by
  rw [gaussianPlanarMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPlanarDensity Real.pi) (ae_of_all _ (gaussianPlanarDensity_lt_top Real.pi))
    f hs]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  rw [toReal_gaussianPlanarDensity Real.pi_pos.le, div_self Real.pi_pos.ne', one_mul]

private lemma closedBall_zero_eq_annulus (ρ : ℝ) :
    Metric.closedBall (0 : ℂ) ρ = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ} :=
  Set.ext fun z ↦ by simp [Metric.mem_closedBall, dist_eq_norm]

/-- Exact monomial disk integral with respect to planar Lebesgue measure:
`∫ z in closedBall 0 ρ, ‖z‖ ^ (2 * k) * exp (-π * ‖z‖ ^ 2) = π⁻¹ ^ k * γ(k + 1, π * ρ ^ 2)`. -/
theorem setIntegral_closedBall_norm_pow_mul_exp (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ z in Metric.closedBall (0 : ℂ) ρ, ‖z‖ ^ (2 * k) * Real.exp (-Real.pi * ‖z‖ ^ 2)) =
      Real.pi⁻¹ ^ k * TauCeti.lowerIncompleteGamma (k + 1 : ℕ) (Real.pi * ρ ^ 2) := by
  rw [closedBall_zero_eq_annulus, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hρ
    (by fun_prop)]
  have hinner : ∀ r : ℝ, r • (∫ θ in -Real.pi..Real.pi,
      ‖circleMap 0 r θ‖ ^ (2 * k) * Real.exp (-Real.pi * ‖circleMap 0 r θ‖ ^ 2)) =
      Real.pi⁻¹ ^ k * (((Real.pi * r ^ 2) ^ k * Real.exp (-(Real.pi * r ^ 2))) *
        (2 * Real.pi * r)) := fun r ↦ by
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ ^ 2 = r ^ 2 := fun θ ↦ by simp [norm_circleMap_zero]
    have hpow : ∀ θ : ℝ, ‖circleMap 0 r θ‖ ^ (2 * k) = r ^ (2 * k) := fun θ ↦ by
      rw [pow_mul, hnorm θ, ← pow_mul]
    simp_rw [hpow, hnorm, intervalIntegral.integral_const, smul_eq_mul]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_pow, ← pow_mul, neg_mul, inv_pow]
    field_simp [Real.pi_pos.ne']
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := fun x : ℝ ↦ Real.pi * x ^ 2) (f' := fun x : ℝ ↦ 2 * Real.pi * x)
    (fun r _ ↦ ((hasDerivAt_pow 2 r).const_mul Real.pi).congr_deriv (by ring)) (by fun_prop)
    (g := fun u : ℝ ↦ u ^ k * Real.exp (-u)) (by fun_prop) (a := (0 : ℝ)) (b := ρ)
  dsimp only [Function.comp_def] at hsub
  rw [show Real.pi * (0 : ℝ) ^ 2 = 0 by ring] at hsub
  rw [hsub, TauCeti.lowerIncompleteGamma_eq_integral (by positivity)]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Exact monomial disk integral against `gaussianPlanarMeasure Real.pi`. -/
theorem setIntegral_closedBall_norm_pow_gaussianPlanarMeasure (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ z in Metric.closedBall (0 : ℂ) ρ, ‖z‖ ^ (2 * k) ∂gaussianPlanarMeasure Real.pi) =
      Real.pi⁻¹ ^ k * TauCeti.lowerIncompleteGamma (k + 1 : ℕ) (Real.pi * ρ ^ 2) := by
  rw [setIntegral_gaussianPlanarMeasure_pi isClosed_closedBall.measurableSet]
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using
    setIntegral_closedBall_norm_pow_mul_exp k hρ

/-- Entire complex upper incomplete Gamma function of integer order `n + 1`, defined via the
horizontal ray integral `Γ(n + 1, ζ) = ∫ t in Set.Ioi 0, (ζ + t) ^ n * exp (-(ζ + t))`. -/
def complexUpperIncompleteGammaNat (n : ℕ) (ζ : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (ζ + (t : ℂ)) ^ n * Complex.exp (-(ζ + (t : ℂ)))

/-- Definitional equation for `Papers.arxiv_2109_11825.complexUpperIncompleteGammaNat`. -/
theorem complexUpperIncompleteGammaNat_def (n : ℕ) (ζ : ℂ) :
    complexUpperIncompleteGammaNat n ζ =
      ∫ t in Set.Ioi (0 : ℝ), (ζ + (t : ℂ)) ^ n * Complex.exp (-(ζ + (t : ℂ))) := by rfl

private lemma integrableOn_ofReal_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-(t : ℂ))) (Set.Ioi 0) := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Set.Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (s := ((k + 1 : ℕ) : ℝ))
      (Nat.cast_pos.mpr (Nat.succ_pos k)) le_rfl).congr_fun
      (fun t _ ↦ by
        dsimp only
        rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, Real.rpow_natCast])
      measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦ Complex.ofRealCLM (t ^ k * Real.exp (-t))) (Set.Ioi 0) :=
    Complex.ofRealCLM.integrable_comp hreal
  exact hcomp.congr_fun (fun t _ ↦ by simp [Complex.ofRealCLM_apply, Complex.ofReal_exp])
    measurableSet_Ioi

private lemma integral_Ioi_ofReal_pow_mul_exp_neg (k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-(t : ℂ))) = (k.factorial : ℂ) := by
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-(t : ℂ))) =
      fun t : ℝ ↦ RCLike.ofReal (t ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-t)) := funext fun t ↦ by
    rw [RCLike.ofReal_eq_complex_ofReal, show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_neg]
  rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
    ← Real.upperIncompleteGamma_eq_integral le_rfl,
    Real.upperIncompleteGamma_zero_right (Nat.cast_pos.mpr (Nat.succ_pos k)),
    Nat.cast_succ, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]

/-- Erlang finite-sum representation of `complexUpperIncompleteGammaNat n ζ`:
`Γ(n + 1, ζ) = n! * exp (-ζ) * ∑ k ∈ Finset.range (n + 1), ζ ^ k / k!`. -/
theorem complexUpperIncompleteGammaNat_eq_exp_mul_sum (n : ℕ) (ζ : ℂ) :
    complexUpperIncompleteGammaNat n ζ =
      (n.factorial : ℂ) * Complex.exp (-ζ) *
        ∑ k ∈ Finset.range (n + 1), ζ ^ k / (k.factorial : ℂ) := by
  rw [complexUpperIncompleteGammaNat_def]
  have hexpand : ∀ t : ℝ, (ζ + (t : ℂ)) ^ n * Complex.exp (-(ζ + (t : ℂ))) =
      ∑ k ∈ Finset.range (n + 1), (Complex.exp (-ζ) * ζ ^ k * (n.choose k : ℂ)) *
        ((t : ℂ) ^ (n - k) * Complex.exp (-(t : ℂ))) := fun t ↦ by
    rw [add_pow, neg_add, Complex.exp_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
    (integrableOn_ofReal_pow_mul_exp_neg (n - k)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, integral_Ioi_ofReal_pow_mul_exp_neg]
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hchoose]; field_simp [hkf]

/-- Agreement of `complexUpperIncompleteGammaNat n` with `Real.upperIncompleteGamma (n + 1)` on
`[0, ∞)`. -/
theorem complexUpperIncompleteGammaNat_ofReal (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    complexUpperIncompleteGammaNat n (x : ℂ) =
      (Real.upperIncompleteGamma (n + 1 : ℕ) x : ℂ) := by
  rw [complexUpperIncompleteGammaNat_eq_exp_mul_sum, Real.upperIncompleteGamma_nat_add_one n hx]
  push_cast; rfl

/-- Complex derivative of `complexUpperIncompleteGammaNat n` everywhere on `ℂ`:
`HasDerivAt (complexUpperIncompleteGammaNat n) (-(ζ ^ n * exp (-ζ))) ζ`. -/
theorem hasDerivAt_complexUpperIncompleteGammaNat (n : ℕ) (ζ : ℂ) :
    HasDerivAt (complexUpperIncompleteGammaNat n) (-(ζ ^ n * Complex.exp (-ζ))) ζ := by
  induction n with
  | zero =>
    have h0 : complexUpperIncompleteGammaNat 0 = fun z : ℂ ↦ Complex.exp (-z) := funext fun z ↦ by
      simp [complexUpperIncompleteGammaNat_eq_exp_mul_sum]
    rw [h0, pow_zero, one_mul]; simpa using (hasDerivAt_neg ζ).cexp
  | succ n ih =>
    have hrec : complexUpperIncompleteGammaNat (n + 1) = fun z : ℂ ↦
        ((n + 1 : ℕ) : ℂ) * complexUpperIncompleteGammaNat n z + z ^ (n + 1) * Complex.exp (-z) :=
      funext fun z ↦ by
        rw [complexUpperIncompleteGammaNat_eq_exp_mul_sum,
          complexUpperIncompleteGammaNat_eq_exp_mul_sum, Finset.sum_range_succ,
          Nat.factorial_succ, Nat.cast_mul, mul_add]
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
    rw [hrec]
    have h2 : HasDerivAt (fun z : ℂ ↦ z ^ (n + 1) * Complex.exp (-z))
        (((n + 1 : ℕ) : ℂ) * ζ ^ n * Complex.exp (-ζ) + ζ ^ (n + 1) * (-Complex.exp (-ζ))) ζ :=
      (hasDerivAt_pow (n + 1) ζ).fun_mul (by simpa using (hasDerivAt_neg ζ).cexp)
    exact ((ih.const_mul ((n + 1 : ℕ) : ℂ)).add h2).congr_deriv (by ring)

/-- Bridge between regularized and unnormalized upper incomplete Gamma at positive integer shape. -/
theorem regularizedUpperGamma_nat_succ_eq_div (n : ℕ) (x : ℝ) :
    Real.regularizedUpperGamma (n + 1 : ℕ) x =
      Real.upperIncompleteGamma (n + 1 : ℕ) x / (n.factorial : ℝ) := by
  rw [Real.regularizedUpperGamma_of_pos_left (Nat.cast_pos.mpr (Nat.succ_pos n)),
    Nat.cast_succ, Real.Gamma_nat_eq_factorial]

/-- Representation of the polynomial reproducing kernel in terms of the complex upper incomplete
Gamma function: `k_n(z, w) = exp (π * z * conj w) * Γ(n + 1, π * z * conj w) / n!`. -/
theorem fockPolyKernelVal_eq_exp_mul_complexUpperIncompleteGammaNat (n : ℕ) (z w : ℂ) :
    fockPolyKernelVal n z w =
      Complex.exp ((Real.pi : ℂ) * z * starRingEnd ℂ w) *
        (complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
          (n.factorial : ℂ)) := by
  rw [complexUpperIncompleteGammaNat_eq_exp_mul_sum, fockPolyKernelVal_def]
  set ζ : ℂ := (Real.pi : ℂ) * z * starRingEnd ℂ w
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_assoc (n.factorial : ℂ), mul_div_cancel_left₀ _ hfac, ← mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul]

/-- Diagonal kernel identity via the regularized upper incomplete Gamma function:
`‖k_{n, z}‖ ^ 2 = exp (π * ‖z‖ ^ 2) * Q(n + 1, π * ‖z‖ ^ 2)`. -/
theorem norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma (n : ℕ) (z : ℂ) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 =
      Real.exp (Real.pi * ‖z‖ ^ 2) *
        Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) := by
  rw [norm_scalarKer_fockPolySubspace_sq,
    Real.regularizedUpperGamma_natCast (Nat.succ_ne_zero n) (by positivity),
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Diagonal kernel identity via the upper incomplete Gamma function:
`‖k_{n, z}‖ ^ 2 = exp (π * ‖z‖ ^ 2) * (Γ(n + 1, π * ‖z‖ ^ 2) / n!)`. -/
theorem norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div (n : ℕ) (z : ℂ) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 =
      Real.exp (Real.pi * ‖z‖ ^ 2) *
        (Real.upperIncompleteGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) / (n.factorial : ℝ)) := by
  rw [← regularizedUpperGamma_nat_succ_eq_div,
    norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma]

private lemma setIntegral_closedBall_conj_fockMonomial_mul (j k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ z in Metric.closedBall (0 : ℂ) ρ,
        starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi k z
          ∂gaussianPlanarMeasure Real.pi) =
      if j = k then (TauCeti.regularizedGamma (j + 1 : ℕ) (Real.pi * ρ ^ 2) : ℂ) else 0 := by
  rw [setIntegral_gaussianPlanarMeasure_pi isClosed_closedBall.measurableSet]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have heq : (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) •
        (starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi j z)) =
        fun z : ℂ ↦ RCLike.ofReal ((Real.pi ^ j / (j.factorial : ℝ)) *
          (‖z‖ ^ (2 * j) * Real.exp (-Real.pi * ‖z‖ ^ 2))) := funext fun z ↦ by
      rw [RCLike.ofReal_eq_complex_ofReal, fockMonomial_apply, map_mul, Complex.conj_ofReal,
        map_pow, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_pow]
      have hsq : ((Real.sqrt (Real.pi ^ j / j.factorial) : ℝ) : ℂ) *
          ((Real.sqrt (Real.pi ^ j / j.factorial) : ℝ) : ℂ) =
          (Real.pi : ℂ) ^ j / (j.factorial : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast]
      have hpow : starRingEnd ℂ z ^ j * z ^ j = (‖z‖ : ℂ) ^ (2 * j) := by
        rw [← mul_pow, Complex.conj_mul', ← pow_mul]
      rw [← hsq, ← hpow]; ring
    rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul,
      setIntegral_closedBall_norm_pow_mul_exp j hρ, TauCeti.regularizedGamma_eq_div,
      Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    congr 1
    rw [← mul_assoc, div_mul_eq_mul_div, ← mul_pow, mul_inv_cancel₀ Real.pi_pos.ne', one_pow,
      one_div, inv_mul_eq_div]
  · simp only [hjk, ↓reduceIte]
    have hcont : Continuous (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) •
        (starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi k z)) := by
      have hj := (fockMonomial Real.pi j).continuous
      have hk := (fockMonomial Real.pi k).continuous
      fun_prop
    rw [closedBall_zero_eq_annulus, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hρ
      hcont.continuousOn]
    have hcircle : ∀ r : ℝ,
        (∫ θ in -Real.pi..Real.pi, Real.exp (-Real.pi * ‖circleMap 0 r θ‖ ^ 2) •
          (starRingEnd ℂ (fockMonomial Real.pi j (circleMap 0 r θ)) *
            fockMonomial Real.pi k (circleMap 0 r θ))) = 0 := fun r ↦ by
      have hterm : ∀ θ : ℝ, Real.exp (-Real.pi * ‖circleMap 0 r θ‖ ^ 2) •
          (starRingEnd ℂ (fockMonomial Real.pi j (circleMap 0 r θ)) *
            fockMonomial Real.pi k (circleMap 0 r θ)) =
          ((Real.exp (-Real.pi * r ^ 2) * Real.sqrt (Real.pi ^ j / j.factorial) *
            Real.sqrt (Real.pi ^ k / k.factorial) * r ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) := fun θ ↦ by
        rw [norm_circleMap_zero, sq_abs]
        simp only [fockMonomial_apply, circleMap, zero_add, map_mul, Complex.conj_ofReal, map_pow,
          ← Complex.exp_conj, Complex.conj_I, mul_neg, Complex.real_smul, Complex.ofReal_mul,
          Complex.ofReal_pow]
        rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, pow_add,
          show Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * ↑θ) =
            Complex.exp (j * -(↑θ * Complex.I)) * Complex.exp (k * (↑θ * Complex.I)) by
              rw [← Complex.exp_add]; congr 1; push_cast; ring]
        ring
      simp_rw [hterm, intervalIntegral.integral_const_mul]
      have hexp : Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (Real.pi : ℂ)) =
          Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨(k : ℤ) - (j : ℤ), by push_cast; ring⟩
      rw [integral_exp_mul_complex
        (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero),
        hexp, sub_self, zero_div, mul_zero]
    simp_rw [hcircle, smul_zero, intervalIntegral.integral_zero]

private lemma setIntegral_closedBall_norm_sq_ge (n : ℕ) (p : fockPolySubspace n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    TauCeti.regularizedGamma (n + 1 : ℕ) (Real.pi * ρ ^ 2) * ‖p‖ ^ 2 ≤
      ∫ z in Metric.closedBall (0 : ℂ) ρ, ‖(p : ℂ → ℂ) z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := by
  let c : Fin (n + 1) → ℂ := fun k ↦ ⟪fockPolyBasis n k, p⟫_ℂ
  have hp_repr : (p : BargmannFockSpace Real.pi) =
      ∑ k : Fin (n + 1), c k • fockMonomial Real.pi k := by
    have h := congrArg (fun q : fockPolySubspace n ↦ (q : BargmannFockSpace Real.pi))
      ((fockPolyBasis n).sum_repr' p).symm
    rw [Submodule.coe_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [Submodule.coe_smul_of_tower, coe_fockPolyBasis_apply])
  have hpoint : ∀ z : ℂ, ((‖(p : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (starRingEnd ℂ (c j) * c k) *
        (starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi k z) := fun z ↦ by
    have hpz : (p : ℂ → ℂ) z = ∑ k : Fin (n + 1), c k * fockMonomial Real.pi k z := by
      rw [← RKHS.coe_coe (fockPolySubspace n), hp_repr, coe_sum_bargmannFock]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_pow, ← Complex.conj_mul', hpz, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
  have hint_jk : ∀ j k : Fin (n + 1),
      IntegrableOn (fun z : ℂ ↦ (starRingEnd ℂ (c j) * c k) *
        (starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi k z))
        (Metric.closedBall (0 : ℂ) ρ) (gaussianPlanarMeasure Real.pi) := fun j k ↦
    (((fockMonomial Real.pi j).integrable_conj_mul
      (fockMonomial Real.pi k)).const_mul _).integrableOn
  have hint_eq : ((∫ z in Metric.closedBall (0 : ℂ) ρ,
        ‖(p : ℂ → ℂ) z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi : ℝ) : ℂ) =
      ((∑ k : Fin (n + 1), ‖c k‖ ^ 2 *
        TauCeti.regularizedGamma (k.1 + 1 : ℕ) (Real.pi * ρ ^ 2) : ℝ) : ℂ) := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    simp_rw [RCLike.ofReal_eq_complex_ofReal, hpoint]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
    have hdiag : ∀ k : Fin (n + 1),
        (∫ z in Metric.closedBall (0 : ℂ) ρ, (starRingEnd ℂ (c j) * c k) *
          (starRingEnd ℂ (fockMonomial Real.pi j z) * fockMonomial Real.pi k z)
          ∂gaussianPlanarMeasure Real.pi) =
        if j = k then
          ((‖c j‖ ^ 2 * TauCeti.regularizedGamma (j.1 + 1 : ℕ) (Real.pi * ρ ^ 2) : ℝ) : ℂ)
        else 0 := fun k ↦ by
      rw [integral_const_mul, setIntegral_closedBall_conj_fockMonomial_mul j.1 k.1 hρ]
      by_cases hjk : j = k
      · subst hjk; simp [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
      · simp [hjk, show j.1 ≠ k.1 from fun h ↦ hjk (Fin.ext h)]
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Complex.ofReal_injective hint_eq, ((fockPolyBasis n).sum_sq_norm_inner_right p).symm,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_comm (‖c k‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hmono := Real.monotone_regularizedUpperGamma_nat_left (by positivity : 0 ≤ Real.pi * ρ ^ 2)
    (Nat.le_of_lt_succ k.2)
  linarith [Real.regularizedGamma_add_regularizedUpperGamma
      (Nat.cast_pos.mpr (Nat.succ_pos k.1)) (Real.pi * ρ ^ 2),
    Real.regularizedGamma_add_regularizedUpperGamma
      (Nat.cast_pos.mpr (Nat.succ_pos n)) (Real.pi * ρ ^ 2)]

/-- Polynomial outer-disk energy bound in Gaussian measure form: for every
`p : fockPolySubspace n` and `ρ ≥ 0`,
`∫ z in (closedBall 0 ρ)ᶜ, ‖p z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi ≤
Q(n + 1, π * ρ ^ 2) * ‖p‖ ^ 2`. -/
theorem setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma (n : ℕ)
    (p : fockPolySubspace n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ z in (Metric.closedBall (0 : ℂ) ρ)ᶜ, ‖(p : ℂ → ℂ) z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi) ≤
      Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * ρ ^ 2) * ‖p‖ ^ 2 := by
  have htot := integral_add_compl (isClosed_closedBall (x := (0 : ℂ)) (ε := ρ)).measurableSet
    (p : BargmannFockSpace Real.pi).integrable_norm_sq
  rw [← BargmannFockSpace.norm_sq_eq_integral, Submodule.norm_coe] at htot
  simp only [RKHS.coe_coe] at htot
  have hdisk := setIntegral_closedBall_norm_sq_ge n p hρ
  have hcomp := Real.regularizedGamma_add_regularizedUpperGamma
    (Nat.cast_pos.mpr (Nat.succ_pos n)) (Real.pi * ρ ^ 2)
  nlinarith

/-- Polynomial outer-disk energy bound in planar Lebesgue measure form: for every
`p : fockPolySubspace n` and `ρ ≥ 0`,
`∫ z in (closedBall 0 ρ)ᶜ, ‖p z‖ ^ 2 * exp (-π * ‖z‖ ^ 2) ≤
(Γ(n + 1, π * ρ ^ 2) / n!) * ‖p‖ ^ 2`. -/
theorem setIntegral_compl_closedBall_norm_sq_mul_exp_le (n : ℕ) (p : fockPolySubspace n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ z in (Metric.closedBall (0 : ℂ) ρ)ᶜ,
        ‖(p : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) ≤
      (Real.upperIncompleteGamma (n + 1 : ℕ) (Real.pi * ρ ^ 2) / (n.factorial : ℝ)) * ‖p‖ ^ 2 := by
  rw [← regularizedUpperGamma_nat_succ_eq_div]
  have h := setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma n p hρ
  rw [setIntegral_gaussianPlanarMeasure_pi isClosed_closedBall.measurableSet.compl] at h
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using h

/-! ### 4. Incomplete Gamma Asymptotics, Errata, Kernel Equivalence, and Off-Diagonal Estimate -/

/-- For every `ε > 0`, there exist `τ > 0` and `n₀ : ℕ` such that
`Γ(n + 1, n + √n * τ) / n! < ε` for all `n ≥ n₀`. -/
theorem exists_tau_upperIncompleteGamma_div_factorial_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Real.upperIncompleteGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) / (n.factorial : ℝ) < ε := by
  simpa only [← regularizedUpperGamma_nat_succ_eq_div] using
    Real.exists_tau_regularizedUpperGamma_lt hε

/-- Uniform complementary-error-function lower bound: for every `n : ℕ` and `τ : ℝ`,
`(1 / 4) * erfc (τ / √2) ≤ Γ(n + 1, n + √n * τ) / n!`. -/
theorem quarter_erfc_le_upperIncompleteGamma_div_factorial (n : ℕ) (τ : ℝ) :
    (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) ≤
      Real.upperIncompleteGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) / (n.factorial : ℝ) := by
  rw [← regularizedUpperGamma_nat_succ_eq_div]
  exact Real.quarter_erfc_le_regularizedUpperGamma n τ

/-- Sub-Gaussian lower-tail upper bound: for every `n : ℕ` and `τ ≥ 0`,
`1 - Γ(n + 1, n - √n * τ) / n! ≤ exp (-τ ^ 2 / 2)`. -/
theorem one_sub_upperIncompleteGamma_div_factorial_le_exp (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - Real.upperIncompleteGamma (n + 1 : ℕ) (n - Real.sqrt n * τ) / (n.factorial : ℝ) ≤
      Real.exp (-τ ^ 2 / 2) := by
  rw [← regularizedUpperGamma_nat_succ_eq_div]
  linarith [Real.one_sub_regularizedUpperGamma_le_exp n hτ, Real.exp_pos (-τ ^ 2 / 2)]

/-- Uniform convergence on compact intervals `[0, R]`: `n ↦ Γ(n + 1, x) / n!` converges uniformly
to `1` on `[0, R]` for every `R : ℝ`. -/
theorem tendstoUniformlyOn_upperIncompleteGamma_div_factorial (R : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun x : ℝ ↦ Real.upperIncompleteGamma (n + 1 : ℕ) x / (n.factorial : ℝ))
      (fun _ ↦ (1 : ℝ)) atTop (Set.Icc 0 R) := by
  simpa only [← regularizedUpperGamma_nat_succ_eq_div] using
    Real.tendstoUniformlyOn_regularizedUpperGamma_nat_left R

/-- Pointwise convergence on `[0, ∞)`: `Γ(n + 1, x) / n! → 1` as `n → ∞` for every `x ≥ 0`. -/
theorem tendsto_upperIncompleteGamma_div_factorial_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ Real.upperIncompleteGamma (n + 1 : ℕ) x / (n.factorial : ℝ))
      atTop (𝓝 1) :=
  (tendstoUniformlyOn_upperIncompleteGamma_div_factorial x).tendsto_at ⟨hx, le_rfl⟩

/-- Exponential convergence rate on `[0, R]`: for `0 ≤ R`, `0 ≤ x ≤ R`, and `2 * R ≤ n`,
`1 - Γ(n + 1, x) / n! ≤ (1 / 2) * exp (-n / 8)`. -/
theorem one_sub_upperIncompleteGamma_div_factorial_le_exp_of_le {n : ℕ} {R x : ℝ}
    (hR : 0 ≤ R) (hx₀ : 0 ≤ x) (hxR : x ≤ R) (hnR : 2 * R ≤ n) :
    1 - Real.upperIncompleteGamma (n + 1 : ℕ) x / (n.factorial : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8)) := by
  rw [← regularizedUpperGamma_nat_succ_eq_div]
  exact Real.one_sub_regularizedUpperGamma_le_exp_of_le hR hx₀ hxR hnR

/-- Strict median inequality: for all `n : ℕ`, `1 / 2 < Γ(n + 1, n) / n!`. -/
theorem half_lt_upperIncompleteGamma_self_div_factorial (n : ℕ) :
    (1 / 2 : ℝ) < Real.upperIncompleteGamma (n + 1 : ℕ) n / (n.factorial : ℝ) := by
  rw [← regularizedUpperGamma_nat_succ_eq_div]
  exact Real.half_lt_regularizedUpperGamma_self n

/-- Counterexample refuting an `erf` lower bound on the transition tail: the constant
`(1 / 4) * erf (τ / √2)` fails to lower-bound `Γ(n + 1, n + √n * τ) / n!` for all sufficiently
large `n` at `τ = 6`. -/
theorem not_exists_quarter_erf_le_upperIncompleteGamma_div_factorial :
    ¬ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (1 / 4 : ℝ) * TauCeti.Real.erf (6 / Real.sqrt 2) ≤
        Real.upperIncompleteGamma (n + 1 : ℕ) (n + Real.sqrt n * 6) / (n.factorial : ℝ) := by
  rintro ⟨n₀, hn₀⟩
  let n : ℕ := max n₀ 36
  have hn36 : 36 ≤ n := le_max_right n₀ 36
  have hle := hn₀ n (le_max_left n₀ 36)
  rw [← regularizedUpperGamma_nat_succ_eq_div] at hle
  have hupper : Real.regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * 6) ≤ Real.exp (-9) := by
    have h := Real.regularizedUpperGamma_add_sqrt_mul_le_exp (by omega : 1 ≤ n)
      (by norm_num : (0 : ℝ) ≤ 6) (Real.le_sqrt_of_sq_le (by exact_mod_cast hn36))
    simpa [show -((6 : ℝ) ^ 2) / 4 = -9 by norm_num] using h
  have hexp9 : Real.exp (-9) < 1 / 512 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hpow : (512 : ℝ) < Real.exp 9 := by
      rw [show Real.exp 9 = Real.exp 1 ^ 9 by simp [← Real.exp_nat_mul]]
      nlinarith [pow_lt_pow_left₀ h2 zero_le_two (by norm_num : 9 ≠ 0)]
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hpow
  have herf1 : (1 / 3 : ℝ) < TauCeti.Real.erf 1 := by
    rw [TauCeti.Real.erf_def]
    have hint : (∫ t in (0 : ℝ)..1, Real.exp (-1)) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
        fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
    have hcoeff : 1 < 2 / Real.sqrt Real.pi := (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr
      ((Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four]))
    have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    nlinarith [Real.exp_pos (-1 : ℝ)]
  have hmono_erf : TauCeti.Real.erf 1 < TauCeti.Real.erf (6 / Real.sqrt 2) :=
    TauCeti.Real.strictMono_erf ((one_lt_div (Real.sqrt_pos.mpr zero_lt_two)).mpr
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
  linarith

/-- Counterexample showing that `((τ ^ 2 - 1) / 3) * exp (-τ ^ 2 / 2) / √(2 * π * a)` is strictly
smaller than `|Γ(a, a + τ * √a) / Γ(a) - (1 / 2) * erfc (τ / √2)|` at `a = 1` and `τ = 1 / 2`,
because the right-hand side candidate is negative. -/
theorem eq_w12_counterexample :
    ((1 / 2 : ℝ) ^ 2 - 1) / 3 * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) *
        (1 / Real.sqrt (2 * Real.pi * 1)) <
      |Real.upperIncompleteGamma (1 : ℝ) (1 + (1 / 2) * Real.sqrt 1) / Real.Gamma 1 -
        (1 / 2) * TauCeti.Real.erfc ((1 / 2) / Real.sqrt 2)| := by
  have h1 : ((1 / 2 : ℝ) ^ 2 - 1) / 3 < 0 := by norm_num
  have h2 : 0 < Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) * (1 / Real.sqrt (2 * Real.pi * 1)) := by
    positivity
  exact (by nlinarith : ((1 / 2 : ℝ) ^ 2 - 1) / 3 * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) *
    (1 / Real.sqrt (2 * Real.pi * 1)) < 0).trans_le (abs_nonneg _)

/-- Explicit kernel lower bound: if `π * ‖z‖ ^ 2 ≤ n + √n * τ`, then
`(1 / 4) * erfc (τ / √2) * exp (π * ‖z‖ ^ 2) ≤ ‖k_{n, z}‖ ^ 2`. -/
theorem quarter_erfc_mul_exp_le_norm_scalarKer_fockPolySubspace_sq (n : ℕ) (z : ℂ) {τ : ℝ}
    (hz : Real.pi * ‖z‖ ^ 2 ≤ n + Real.sqrt n * τ) :
    (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) * Real.exp (Real.pi * ‖z‖ ^ 2) ≤
      ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 := by
  rw [norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((Real.quarter_erfc_le_regularizedUpperGamma n τ).trans
    (Real.antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) hz)) (Real.exp_nonneg _)

/-- Uniform kernel comparability on the bulk disk: for every `τ : ℝ`, there exists `c > 0`
(independent of `n` and `z`) such that
`c * exp (π * ‖z‖ ^ 2) ≤ ‖k_{n, z}‖ ^ 2 ≤ exp (π * ‖z‖ ^ 2)` whenever
`π * ‖z‖ ^ 2 ≤ n + √n * τ`. -/
theorem norm_scalarKer_fockPolySubspace_sq_asymp (τ : ℝ) :
    ∃ c > 0, ∀ (n : ℕ) (z : ℂ), Real.pi * ‖z‖ ^ 2 ≤ n + Real.sqrt n * τ →
      c * Real.exp (Real.pi * ‖z‖ ^ 2) ≤ ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ∧
        ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤ Real.exp (Real.pi * ‖z‖ ^ 2) :=
  ⟨(1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2),
    mul_pos (by norm_num) (TauCeti.Real.erfc_pos _),
    fun n z hz ↦ ⟨quarter_erfc_mul_exp_le_norm_scalarKer_fockPolySubspace_sq n z hz,
      norm_scalarKer_fockPolySubspace_sq_le_exp n z⟩⟩

private lemma log_one_sub_add_le_neg_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) + u ≤ -(u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-1 / (1 - t) + 1 + t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log (by linarith [ht.2] : (1 - t) ≠ 0)
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    exact (h1.add (hasDerivAt_id t)).add h2
  have hanti : AntitoneOn g (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Set.Ioo_subset_Ico_self
        (by rwa [interior_Ico] at ht))).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hderiv t (Set.Ioo_subset_Ico_self ht)).deriv]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    rw [show -1 / (1 - t) + 1 + t = -(t ^ 2 / (1 - t)) by field_simp [h1m.ne']; ring]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg t) h1m.le)
  have hle : g u ≤ g 0 := hanti (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle; dsimp only [g] at hle; linarith

private lemma monotoneOn_pow_mul_exp_neg (n : ℕ) :
    MonotoneOn (fun s : ℝ ↦ s ^ n * Real.exp (-s)) (Set.Icc 0 (n : ℝ)) := by
  cases n with
  | zero =>
    intro x hx y hy _
    rw [le_antisymm (by simpa using hx.2) hx.1, le_antisymm (by simpa using hy.2) hy.1]
  | succ m =>
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-t))
        (s ^ m * ((m + 1 : ℕ) - s) * Real.exp (-s)) s := fun s ↦ by
      have hp := hasDerivAt_pow (m + 1) s
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      exact (hp.mul he).congr_deriv (by simp [pow_succ]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ((m + 1 : ℕ) : ℝ))
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hderiv s).deriv]
    exact mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (sub_nonneg.mpr hs.2.le))
      (Real.exp_nonneg _)

private lemma norm_complexUpperIncompleteGammaNat_sub_le (n : ℕ) (z w : ℂ) {τ : ℝ}
    (hzw : ‖z - w‖ ≤ τ) :
    ‖complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) -
        complexUpperIncompleteGammaNat n ((Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      Real.pi * ‖z‖ * τ * (Real.pi * ‖z‖ ^ 2 + Real.pi * ‖z‖ * τ) ^ n *
        Real.exp (-(Real.pi * ‖z‖ ^ 2) + Real.pi * ‖z‖ * τ) := by
  let ζ₀ : ℂ := ((Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ)
  let ζ₁ : ℂ := (Real.pi : ℂ) * z * starRingEnd ℂ w
  let δ : ℂ := ζ₁ - ζ₀
  let γ : ℝ → ℂ := fun s ↦ ζ₀ + (s : ℂ) * δ
  have hδ_norm : ‖δ‖ ≤ Real.pi * ‖z‖ * τ := by
    have hzz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have hδ_eq : δ = (Real.pi : ℂ) * z * starRingEnd ℂ (w - z) := by
      dsimp only [δ, ζ₁, ζ₀]; rw [map_sub, mul_sub, Complex.ofReal_mul, hzz]; ring
    rw [hδ_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      RCLike.norm_conj, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hzw (by positivity)
  have hcomp_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ complexUpperIncompleteGammaNat n (γ t))
      (δ * -((γ s) ^ n * Complex.exp (-γ s))) s := fun s ↦ by
    have hγ : HasDerivAt γ δ s := by
      simpa [γ, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const δ).const_add ζ₀
    simpa [Function.comp_def, smul_eq_mul] using
      HasDerivAt.scomp s (hasDerivAt_complexUpperIncompleteGammaNat n (γ s)) hγ
  have hftc : (∫ s in (0 : ℝ)..1, δ * -((γ s) ^ n * Complex.exp (-γ s))) =
      complexUpperIncompleteGammaNat n ζ₁ - complexUpperIncompleteGammaNat n ζ₀ := by
    have hcont : Continuous (fun s : ℝ ↦ δ * -((γ s) ^ n * Complex.exp (-γ s))) := by
      have hγc : Continuous γ := by dsimp only [γ]; fun_prop
      fun_prop
    simpa [γ, δ] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hcomp_deriv s) (hcont.intervalIntegrable 0 1)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Real.pi * ‖z‖ * τ * (Real.pi * ‖z‖ ^ 2 + Real.pi * ‖z‖ * τ) ^ n *
      Real.exp (-(Real.pi * ‖z‖ ^ 2) + Real.pi * ‖z‖ * τ)) fun s hs ↦ ?_).trans_eq (by simp)
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hzw
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : s ≤ 1 := hs.2
  have hγ_norm : ‖γ s‖ ≤ Real.pi * ‖z‖ ^ 2 + Real.pi * ‖z‖ * τ :=
    calc ‖γ s‖ ≤ ‖ζ₀‖ + ‖(s : ℂ) * δ‖ := norm_add_le _ _
      _ = Real.pi * ‖z‖ ^ 2 + s * ‖δ‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0]
      _ ≤ Real.pi * ‖z‖ ^ 2 + 1 * (Real.pi * ‖z‖ * τ) := by gcongr
      _ = Real.pi * ‖z‖ ^ 2 + Real.pi * ‖z‖ * τ := by ring
  have hre : (-γ s).re ≤ -(Real.pi * ‖z‖ ^ 2) + Real.pi * ‖z‖ * τ := by
    have hre_eq : (-γ s).re = -(Real.pi * ‖z‖ ^ 2) - s * δ.re := by
      simp [γ, ζ₀, -Complex.ofReal_pow]; ring
    have hre_le : -δ.re ≤ Real.pi * ‖z‖ * τ :=
      (neg_le_abs δ.re).trans ((Complex.abs_re_le_norm δ).trans hδ_norm)
    have hmul : s * (-δ.re) ≤ 1 * (Real.pi * ‖z‖ * τ) := by
      calc s * (-δ.re) ≤ s * (Real.pi * ‖z‖ * τ) := mul_le_mul_of_nonneg_left hre_le hs0
        _ ≤ 1 * (Real.pi * ‖z‖ * τ) := mul_le_mul_of_nonneg_right hs1 (by positivity)
    linarith
  rw [norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_exp, ← mul_assoc]
  exact mul_le_mul (mul_le_mul hδ_norm (pow_le_pow_left₀ (norm_nonneg _) hγ_norm n)
    (pow_nonneg (norm_nonneg _) n) (by positivity))
    (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)

private lemma sqrt_two_pi_mul_pow_mul_exp_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * n) * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) < (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn_pos.ne']
  have hrpow : (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) = Real.sqrt n * (n : ℝ) ^ n := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos,
      show (1 : ℝ) + ((n : ℝ) - 1 / 2) = 1 / 2 + (n : ℝ) by ring, Real.rpow_add hn_pos,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hfac, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (n : ℝ)]
  calc Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ))
      = (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
          Real.exp (-(n : ℝ))) := by rw [mul_assoc (Real.sqrt (2 * Real.pi)), ← hrpow]; ring
    _ < (n : ℝ) * Real.Gamma (n : ℝ) :=
        mul_lt_mul_of_pos_left (Real.sqrt_two_pi_mul_rpow_lt_Gamma hn_pos) hn_pos

/-- Off-diagonal bulk estimate for the normalized complex upper incomplete Gamma function: for
every `ε > 0` and `τ ≥ 0`, there exist `C > 0` and `n₀ : ℕ` such that for all `n ≥ n₀` and
`z, w : ℂ` with `π * ‖z‖ ^ 2 < n * (1 - ε)` and `‖z - w‖ ≤ τ`,
`‖Γ(n + 1, π * z * conj w) / n! - Γ(n + 1, π * ‖z‖ ^ 2) / n!‖ ≤ C * exp (-(ε ^ 2 * n / 4))`. -/
theorem exists_norm_complexUpperIncompleteGammaNat_div_sub_le {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z w : ℂ,
      Real.pi * ‖z‖ ^ 2 < n * (1 - ε) → ‖z - w‖ ≤ τ →
        ‖complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
            (n.factorial : ℂ) -
          complexUpperIncompleteGammaNat n ((Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ) /
            (n.factorial : ℂ)‖ ≤ C * Real.exp (-(ε ^ 2 * (n : ℝ) / 4)) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, one_pos, 0, fun n _ z _ hz _ ↦ ?_⟩
    linarith [show 0 ≤ Real.pi * ‖z‖ ^ 2 by positivity,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith : 1 - ε ≤ 0)]
  push Not at hε1
  let C : ℝ := max 1 (τ / Real.sqrt 2)
  let n₀ : ℕ := max 1 (Nat.ceil ((256 * τ / (17 * ε ^ 2)) ^ 2 * Real.pi))
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), n₀, fun n hn z w hz hzw ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hceil : (256 * τ / (17 * ε ^ 2)) ^ 2 * Real.pi ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  have hsqrt_le : 2 * Real.sqrt (Real.pi * n) * τ ≤ (17 / 128) * ε ^ 2 * n := by
    have hsq : (256 * τ / (17 * ε ^ 2) * Real.sqrt (Real.pi * n)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq (n : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hceil hn_pos.le
      linarith [show (256 * τ / (17 * ε ^ 2)) ^ 2 * Real.pi * (n : ℝ) =
        (256 * τ / (17 * ε ^ 2)) ^ 2 * (Real.pi * (n : ℝ)) by ring]
    have hlin : 256 * τ / (17 * ε ^ 2) * Real.sqrt (Real.pi * n) ≤ (n : ℝ) := by
      nlinarith [show 0 ≤ 256 * τ / (17 * ε ^ 2) * Real.sqrt (Real.pi * n) by positivity]
    have h17 : (0 : ℝ) < 17 * ε ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlin h17.le
    rw [show 17 * ε ^ 2 * (256 * τ / (17 * ε ^ 2) * Real.sqrt (Real.pi * n)) =
      256 * Real.sqrt (Real.pi * n) * τ by field_simp [h17.ne']] at hmul
    linarith
  set a : ℝ := Real.pi * ‖z‖ ^ 2
  set b : ℝ := Real.pi * ‖z‖ * τ
  set t : ℝ := a + b
  have hb_le_sqrt : b ≤ Real.sqrt (Real.pi * n) * τ :=
    mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by
      rw [show (Real.pi * ‖z‖) ^ 2 = Real.pi * a by dsimp only [a]; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith : a ≤ n) Real.pi_pos.le)) hτ
  have hb_le_eps : b ≤ (ε / 8) * n := by nlinarith [show ε ^ 2 ≤ ε by nlinarith]
  let u : ℝ := 7 * ε / 8
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have ht_le : t ≤ (n : ℝ) * (1 - u) := by dsimp only [t, u]; linarith
  have hmono_t : t ^ n * Real.exp (-t) ≤
      ((n : ℝ) * (1 - u)) ^ n * Real.exp (-((n : ℝ) * (1 - u))) :=
    monotoneOn_pow_mul_exp_neg n ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ht_le
  have hstep1 :
      ‖complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
          (n.factorial : ℂ) -
        complexUpperIncompleteGammaNat n ((Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ) /
          (n.factorial : ℂ)‖ ≤
        b * (t ^ n * Real.exp (-t)) * Real.exp (2 * b) / (n.factorial : ℝ) := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hexp_eq : Real.exp (-a + b) = Real.exp (-t) * Real.exp (2 * b) := by
      rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
    exact (norm_complexUpperIncompleteGammaNat_sub_le n z w hzw).trans_eq (by rw [hexp_eq]; ring)
  have hdiv_le : b * (t ^ n * Real.exp (-t)) * Real.exp (2 * b) / (n.factorial : ℝ) ≤
      (Real.sqrt (Real.pi * n) * τ) *
        (((n : ℝ) * (1 - u)) ^ n * Real.exp (-((n : ℝ) * (1 - u)))) *
        Real.exp (2 * Real.sqrt (Real.pi * n) * τ) /
        (Real.sqrt (2 * Real.pi * n) * (n : ℝ) ^ n * Real.exp (-(n : ℝ))) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul hb_le_sqrt hmono_t (by positivity) (by positivity))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity))
      (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (sqrt_two_pi_mul_pow_mul_exp_lt_factorial hn1).le)
  have hcancel :
      (Real.sqrt (Real.pi * n) * τ) *
          (((n : ℝ) * (1 - u)) ^ n * Real.exp (-((n : ℝ) * (1 - u)))) *
          Real.exp (2 * Real.sqrt (Real.pi * n) * τ) /
          (Real.sqrt (2 * Real.pi * n) * (n : ℝ) ^ n * Real.exp (-(n : ℝ))) =
        (τ / Real.sqrt 2) *
          Real.exp ((n : ℝ) * (Real.log (1 - u) + u) + 2 * Real.sqrt (Real.pi * n) * τ) := by
    have hsq2 : Real.sqrt (2 * Real.pi * n) = Real.sqrt 2 * Real.sqrt (Real.pi * n) := by
      rw [show 2 * Real.pi * (n : ℝ) = 2 * (Real.pi * (n : ℝ)) by ring, Real.sqrt_mul zero_le_two]
    have hpow_u : (1 - u) ^ n = Real.exp ((n : ℝ) * Real.log (1 - u)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - u), mul_comm]
    have hexp_u : Real.exp (-((n : ℝ) * (1 - u))) =
        Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq2, mul_pow, hpow_u, hexp_u, Real.exp_add, mul_add, Real.exp_add]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * n)).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne', pow_ne_zero n hn_pos.ne',
      (Real.exp_pos (-(n : ℝ))).ne']
  have hexp_arg : (n : ℝ) * (Real.log (1 - u) + u) + 2 * Real.sqrt (Real.pi * n) * τ ≤
      -(ε ^ 2 * (n : ℝ) / 4) := by
    have h1 := mul_le_mul_of_nonneg_left (log_one_sub_add_le_neg_half_sq hu0 hu1) hn_pos.le
    have h2 : (n : ℝ) * -(u ^ 2 / 2) = -(49 / 128) * ε ^ 2 * (n : ℝ) := by dsimp only [u]; ring
    linarith
  exact (hstep1.trans (hdiv_le.trans_eq hcancel)).trans <|
    mul_le_mul (le_max_right 1 (τ / Real.sqrt 2)) (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_nonneg _) (lt_of_lt_of_le one_pos (le_max_left _ _)).le

end Papers.arxiv_2109_11825
