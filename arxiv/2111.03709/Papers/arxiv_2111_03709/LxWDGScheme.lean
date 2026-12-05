module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.DGOperators
public import Papers.arxiv_2111_03709.RusanovPositivity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Locally-Implicit Lax–Wendroff Discontinuous Galerkin Scheme

Formalizes Section 4 (`numerics.tex`, lines 1–310) of Johnson, Rossmanith, and Vaughan
(`arXiv:2111.03709`):
1. Cauchy–Kovalevskaya second time-derivative identity (`(4.3)`) and linear `M_O = 3` equivalence
   (`linear_taylor2_eq`, `linear_predictor_corrector_eq_taylor2`).
2. Locally-implicit weak prediction step (`(4.11)–(4.19)`), forward/reverse IBP, exact
   Gauss–Legendre boundary quadrature, initial primitive projection, and Picard fixed-point lemmas.
3. Explicit correction step (`(4.20)–(4.24)`), cell-average reduction, global conservation, and
   constant realizable steady-state preservation.

## Source correspondence & errata

`numerics.tex` lines 1–310. Source discrepancies: None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2111_03709

/-! ### Private Helpers -/

private lemma hasDerivAt_fst_pair (x t : ℝ) : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasDerivAt_snd_pair (t x : ℝ) : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma sum_mul_intervalIntegral_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume (-1) 1) :
    (∑ i ∈ s, c i * ∫ x in (-1 : ℝ)..1, g i x) = ∫ x in (-1 : ℝ)..1, ∑ i ∈ s, c i * g i x := by
  simp_rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun i hi ↦ (hg i hi).const_mul (c i)).symm

private lemma sum_mul_stIntegral_sep_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f1 f2 : ι → ℝ → ℝ) (hf1 : ∀ i ∈ s, Continuous (f1 i)) (hf2 : ∀ i ∈ s, Continuous (f2 i)) :
    (∑ i ∈ s, c i * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, f1 i τ * f2 i ξ) =
      ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, ∑ i ∈ s, c i * (f1 i τ * f2 i ξ) := by
  rw [sum_mul_intervalIntegral_eq s c _ fun i hi ↦ by
    simp_rw [intervalIntegral.integral_const_mul]
    exact ((hf1 i hi).mul continuous_const).intervalIntegrable (-1) 1]
  exact intervalIntegral.integral_congr fun τ _ ↦ sum_mul_intervalIntegral_eq s c
    (fun i ξ ↦ f1 i τ * f2 i ξ) fun i hi ↦ (continuous_const.mul (hf2 i hi)).intervalIntegrable _ _

private lemma stIntegral_swap (f : ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) :
    (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, f τ ξ) =
      ∫ ξ in (-1 : ℝ)..1, ∫ τ in (-1 : ℝ)..1, f τ ξ := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_integral_swap ?_; rw [MeasureTheory.Measure.prod_restrict]
  exact ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).integrable

private lemma stGLQuad_exact (M_O : ℕ) {p : MvPolynomial (Fin 2) ℝ}
    (hpτ : p.degreeOf 0 < 2 * M_O) (hpξ : p.degreeOf 1 < 2 * M_O) :
    ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, MvPolynomial.eval ![τ, ξ] p =
      ∑ i : Fin M_O, ∑ j : Fin M_O,
        glWeight M_O i * glWeight M_O j * MvPolynomial.eval ![glNode M_O i, glNode M_O j] p := by
  have hdecomp : p = ∑ d ∈ p.support,
      MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    conv_lhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp_rw [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp_rw [fun τ : ℝ ↦ show ∫ ξ in (-1 : ℝ)..1, ∑ d ∈ p.support,
      p.coeff d * τ ^ d 0 * ξ ^ d 1 = ∑ d ∈ p.support, (p.coeff d * τ ^ d 0) *
      ∫ ξ in (-1 : ℝ)..1, ξ ^ d 1 by
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous fun τ : ℝ ↦ _).intervalIntegrable (-1) 1,
    show (∑ i : Fin M_O, ∑ j : Fin M_O, glWeight M_O i * glWeight M_O j *
        ∑ d ∈ p.support, p.coeff d * glNode M_O i ^ d 0 * glNode M_O j ^ d 1) =
      ∑ d ∈ p.support, ∑ i : Fin M_O, ∑ j : Fin M_O, glWeight M_O i * glWeight M_O j *
        (p.coeff d * glNode M_O i ^ d 0 * glNode M_O j ^ d 1) by
      simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 := (MvPolynomial.degreeOf_eq_sup 0 p ▸ Finset.le_sup hd).trans_lt hpτ
  have hd1 := (MvPolynomial.degreeOf_eq_sup 1 p ▸ Finset.le_sup hd).trans_lt hpξ
  have hpow : ∀ n : ℕ, ∫ t in (-1 : ℝ)..1, t ^ n =
      ∫ t in (-1 : ℝ)..1, ((Polynomial.X : ℝ[X]) ^ n).eval t :=
    fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hpow (d 0),
    hpow (d 1), glQuad_exact M_O ((Polynomial.natDegree_X_pow_le (d 0)).trans_lt hd0),
    glQuad_exact M_O ((Polynomial.natDegree_X_pow_le (d 1)).trans_lt hd1)]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum (s := Finset.univ) (a := p.coeff d), Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stProj_basis_sum (M_O : ℕ) (a : Fin (M_O * (M_O + 1) / 2))
    (y : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        (∑ b, y b * dgSpaceTimeBasisFun M_O b τ ξ) * dgSpaceTimeBasisFun M_O a τ ξ = y a := by
  set ia := (spaceTimeIdxEquiv M_O).symm a
  have hsum := sum_mul_stIntegral_sep_eq Finset.univ y
    (fun b τ ↦ dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ * dgBasisFun ia.1.1 τ)
    (fun b ξ ↦ dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ * dgBasisFun ia.1.2 ξ)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)
  simp_rw [fun b τ ξ ↦ show (dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ *
        dgBasisFun ia.1.1 τ) * (dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ *
        dgBasisFun ia.1.2 ξ) = dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ by
      simp only [dgSpaceTimeBasisFun_def]; ring,
    fun τ ξ ↦ show ∑ b, y b * (dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ) =
      (∑ b, y b * dgSpaceTimeBasisFun M_O b τ ξ) * dgSpaceTimeBasisFun M_O a τ ξ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  rw [← hsum, Finset.mul_sum]
  simp_rw [fun b ↦ show (1 / 4 : ℝ) * (y b * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ) =
      y b * (if a = b then 1 else 0) by rw [mul_left_comm, integral_dgSpaceTimeBasisFun_mul]]
  simp

private lemma eval_aeval_mvPoly (p : ℝ[X]) (j : Fin 2) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (y j) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial _ _ => simp [Polynomial.eval_monomial]

private lemma totalDegree_aeval_X_le (p : ℝ[X]) (j : Fin 2) :
    (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); simpa [MvPolynomial.totalDegree_X])

private lemma stProj_mvPoly_eq {M_O : ℕ} (hM : 0 < M_O) {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ M_O - 1) (τ ξ : ℝ) :
    ∑ b : Fin (M_O * (M_O + 1) / 2), ((1 / 4 : ℝ) * ∫ t in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1,
      MvPolynomial.eval ![t, x] P * dgSpaceTimeBasisFun M_O b t x) *
      dgSpaceTimeBasisFun M_O b τ ξ = MvPolynomial.eval ![τ, ξ] P := by
  classical
  have hmem : P ∈ Submodule.span ℝ (Set.range (dgSpaceTimeBasisMvPoly M_O)) := by
    rw [span_dgSpaceTimeBasisMvPoly_eq hM, MvPolynomial.mem_restrictTotalDegree]; exact hP
  have hw : ∃ w : Fin (M_O * (M_O + 1) / 2) → ℝ, ∀ t x : ℝ,
      MvPolynomial.eval ![t, x] P = ∑ b, w b * dgSpaceTimeBasisFun M_O b t x := by
    clear hP; induction hmem using Submodule.span_induction with
    | mem _ hg => rcases hg with ⟨c, rfl⟩; exact ⟨Pi.single c 1, fun _ _ ↦ by
        rw [Fintype.sum_eq_single c fun d hd ↦ by simp [Pi.single_eq_of_ne hd]]
        simp [eval_dgSpaceTimeBasisMvPoly]⟩
    | zero => exact ⟨0, fun _ _ ↦ by simp⟩
    | add _ _ _ _ ihp ihq =>
        rcases ihp with ⟨wp, hwp⟩; rcases ihq with ⟨wq, hwq⟩
        exact ⟨wp + wq, fun t x ↦ by
          simp [map_add, hwp t x, hwq t x, add_mul, Finset.sum_add_distrib]⟩
    | smul r _ _ ihp => rcases ihp with ⟨wp, hwp⟩; exact ⟨r • wp, fun t x ↦ by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, hwp t x,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring⟩
  obtain ⟨w, hw⟩ := hw
  simp_rw [fun b ↦ show ((1 / 4 : ℝ) * ∫ t in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1,
      MvPolynomial.eval ![t, x] P * dgSpaceTimeBasisFun M_O b t x) = w b by
    simp_rw [hw]; exact stProj_basis_sum M_O b w, hw τ ξ]

private lemma deriv_sum_spaceTimeBasis_xi (M_O : ℕ) {M : ℕ}
    (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ) (τ ξ : ℝ) (m : Fin M) :
    (∑ b, W b m * deriv (fun x ↦ dgSpaceTimeBasisFun M_O b τ x) ξ) =
      deriv (fun x ↦ ∑ b, W b m * dgSpaceTimeBasisFun M_O b τ x) ξ :=
  (HasDerivAt.fun_sum fun b _ ↦ ((hasDerivAt_dgSpaceTimeBasisFun_xi M_O b τ ξ).congr_deriv
    (hasDerivAt_dgSpaceTimeBasisFun_xi M_O b τ ξ).deriv.symm).const_mul (W b m)).deriv.symm

/-! ### 1. Cauchy–Kovalevskaya Time-to-Space Derivatives -/

section CauchyKovalevskaya

/-- Flux Jacobian matrix `f'(q) ∈ ℝ^{M × M}` with `(i, j)`-entry `fderiv ℝ f q (Pi.single j 1) i`.
-/
def fluxJacobian {M : ℕ} (f : (Fin M → ℝ) → (Fin M → ℝ)) (q : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ fderiv ℝ f q (Pi.single j 1) i

theorem fluxJacobian_def {M : ℕ} (f : (Fin M → ℝ) → (Fin M → ℝ)) (q : Fin M → ℝ) :
    fluxJacobian f q = Matrix.of fun i j ↦ fderiv ℝ f q (Pi.single j 1) i := rfl

@[simp, grind =] theorem fluxJacobian_apply {M : ℕ} (f : (Fin M → ℝ) → (Fin M → ℝ))
    (q : Fin M → ℝ) (i j : Fin M) : fluxJacobian f q i j = fderiv ℝ f q (Pi.single j 1) i := rfl

/-- Action of `fluxJacobian f q` by `(*ᵥ)` equals `fderiv ℝ f q`. -/
theorem fluxJacobian_mulVec {M : ℕ} (f : (Fin M → ℝ) → (Fin M → ℝ)) (q v : Fin M → ℝ) :
    fluxJacobian f q *ᵥ v = fderiv ℝ f q v := by
  ext i
  have hv : v = ∑ j : Fin M, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, fluxJacobian_apply, smul_eq_mul, mul_comm]

/-- The flux Jacobian of a linear map `q ↦ A *ᵥ q` is `A`. -/
@[simp] theorem fluxJacobian_linear {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (q : Fin M → ℝ) :
    fluxJacobian (fun w ↦ A *ᵥ w) q = A := by
  let L : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  ext i j; rw [fluxJacobian_apply, show (fun w ↦ A *ᵥ w) = L from rfl, L.hasFDerivAt.fderiv]
  simp [L]

/-- `fluxJacobian hyqmomFlux q` agrees with `hyqmomFluxJac q` when `q 0 ≠ 0` and
`pressureOfCons q ≠ 0`. -/
theorem fluxJacobian_hyqmomFlux {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) (hp : pressureOfCons q ≠ 0) :
    fluxJacobian hyqmomFlux q = hyqmomFluxJac q := by
  ext i j; rw [fluxJacobian_apply, (hasFDerivAt_hyqmomFlux hρ hp).fderiv]
  simp [Matrix.mulVec_single]

/-- **Cauchy–Kovalevskaya second time-derivative identity** (`(4.3)` in `numerics.tex:31-35`):
`∂_t q + ∂_x (f (q t x)) = 0` near `(t, x)` implies
`∂_t (∂_t q) = ∂_x (f'(q) *ᵥ ∂_x (f (q)))` at `(t, x)`. -/
theorem cauchyKovalevskaya_second_deriv {M : ℕ}
    {q : ℝ → ℝ → (Fin M → ℝ)} {f : (Fin M → ℝ) → (Fin M → ℝ)} {t x : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) (hf : ContDiffAt ℝ 2 f (q t x))
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
      deriv (fun s ↦ q s p.2) p.1 + deriv (fun y ↦ f (q p.1 y)) p.2 = 0) :
    deriv (fun s ↦ deriv (fun s' ↦ q s' x) s) t =
      deriv (fun y ↦ fluxJacobian f (q t y) *ᵥ deriv (fun y' ↦ f (q t y')) y) x := by
  let u : ℝ × ℝ → (Fin M → ℝ) := Function.uncurry q
  let G : ℝ × ℝ → (Fin M → ℝ) := f ∘ u
  have hG : ContDiffAt ℝ 2 G (t, x) := hf.comp (t, x) hq
  have hct : ContinuousAt (fun s : ℝ ↦ (s, x)) t := by fun_prop
  have hcx : ContinuousAt (fun y : ℝ ↦ (t, y)) x := by fun_prop
  have hGs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 G (s, x) := hct.tendsto (hG.eventually (by simp))
  have hGy : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (t, y) := hcx.tendsto (hG.eventually (by simp))
  have hqy_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u (t, y) := hcx.tendsto (hq.eventually (by simp))
  have hfy_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (q t y) :=
    hcx.tendsto (hq.continuousAt.tendsto (hf.eventually (by simp)))
  have ht_ev : (fun s ↦ deriv (fun s' ↦ q s' x) s) =ᶠ[𝓝 t]
      -(fun s ↦ deriv (fun y ↦ G (s, y)) x) := by
    filter_upwards [hct.tendsto hpde] with s hs; exact add_eq_zero_iff_eq_neg.mp hs
  have hs_symm : (fun s ↦ deriv (fun y ↦ G (s, y)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ G (s, x) (0, 1) := by
    filter_upwards [hGs] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_snd_pair s x)).deriv
  have hy_symm : (fun y ↦ deriv (fun s ↦ G (s, y)) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ G (t, y) (1, 0) := by
    filter_upwards [hGy] with y hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fst_pair y t)).deriv
  have hclairaut : deriv (fun s ↦ deriv (fun y ↦ G (s, y)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ G (s, y)) t) x := by
    rw [hs_symm.deriv_eq, hy_symm.deriv_eq]
    have h1 := ((hG.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt t
      (hasDerivAt_fst_pair x t)).deriv
    have h2 := ((hG.hasFDerivAt_fderiv_apply le_rfl (1, 0)).comp_hasDerivAt x
      (hasDerivAt_snd_pair t x)).deriv
    simp only [Function.comp_def] at h1 h2; rw [h1, h2]
    exact (hG.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq (1, 0) (0, 1)
  have hy_pde : (fun y ↦ deriv (fun s ↦ G (s, y)) t) =ᶠ[𝓝 x]
      -(fun y ↦ fluxJacobian f (q t y) *ᵥ deriv (fun y' ↦ f (q t y')) y) := by
    filter_upwards [hqy_ev, hfy_ev, hcx.tendsto hpde] with y hqy hfy hpdey
    have hqt : HasDerivAt (fun s ↦ q s y) (deriv (fun s ↦ q s y) t) t := by
      change HasDerivAt (u ∘ fun s ↦ (s, y)) (deriv (u ∘ fun s ↦ (s, y)) t) t
      exact ((hqy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fst_pair y t)).differentiableAt.hasDerivAt
    rw [Pi.neg_apply, show (fun s ↦ G (s, y)) = f ∘ fun s ↦ q s y from rfl,
      ((hfy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hqt).deriv,
      add_eq_zero_iff_eq_neg.mp hpdey, map_neg, fluxJacobian_mulVec]
  rw [ht_ev.deriv_eq, deriv.neg, hclairaut, hy_pde.deriv_eq, deriv.neg, neg_neg]

/-- **Linear Cauchy–Kovalevskaya second time derivative** (`numerics.tex:31-35, 57`):
for `f q = A *ᵥ q`, `∂_t q = -(A *ᵥ ∂_x q)` near `(t, x)` implies
`∂_t (∂_t q) = A *ᵥ (A *ᵥ ∂_x (∂_x q))` at `(t, x)`. -/
theorem linear_cauchyKovalevskaya {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    {q : ℝ → ℝ → (Fin M → ℝ)} {t x : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
      deriv (fun s ↦ q s p.2) p.1 = -(A *ᵥ deriv (fun y ↦ q p.1 y) p.2)) :
    deriv (fun s ↦ deriv (fun s' ↦ q s' x) s) t =
      A *ᵥ (A *ᵥ deriv (fun y ↦ deriv (fun y' ↦ q t y') y) x) := by
  let L : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hq_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), ContDiffAt ℝ 2 (Function.uncurry q) p :=
    hq.eventually (by simp)
  have hqy_d : ∀ p : ℝ × ℝ, ContDiffAt ℝ 2 (Function.uncurry q) p →
      HasDerivAt (fun y ↦ q p.1 y) (deriv (fun y ↦ q p.1 y) p.2) p.2 := fun p hqp ↦ by
    change HasDerivAt (Function.uncurry q ∘ fun y ↦ (p.1, y))
      (deriv (Function.uncurry q ∘ fun y ↦ (p.1, y)) p.2) p.2
    exact ((hqp.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_snd_pair p.1 p.2)).differentiableAt.hasDerivAt
  have hpde' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
      deriv (fun s ↦ q s p.2) p.1 + deriv (fun y ↦ L (q p.1 y)) p.2 = 0 := by
    filter_upwards [hpde, hq_ev] with p hp hqp
    rw [show (fun y ↦ L (q p.1 y)) = L ∘ fun y ↦ q p.1 y from rfl,
      (L.hasFDerivAt.comp_hasDerivAt p.2 (hqy_d p hqp)).deriv, hp,
      show L (deriv (fun y ↦ q p.1 y) p.2) = A *ᵥ deriv (fun y ↦ q p.1 y) p.2 from rfl,
      neg_add_cancel]
  have hck := cauchyKovalevskaya_second_deriv hq L.contDiff.contDiffAt hpde'
  simp_rw [show ⇑L = fun w ↦ A *ᵥ w from rfl, fluxJacobian_linear] at hck
  have hqy_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (Function.uncurry q) (t, y) :=
    (by fun_prop : ContinuousAt (fun y : ℝ ↦ (t, y)) x).tendsto hq_ev
  have hy_ev : (fun y ↦ deriv (fun y' ↦ L (q t y')) y) =ᶠ[𝓝 x]
      fun y ↦ L (deriv (fun y' ↦ q t y') y) := by
    filter_upwards [hqy_ev] with y hqy
    exact (L.hasFDerivAt.comp_hasDerivAt y (hqy_d (t, y) hqy)).deriv
  have hdx_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ q t y') y) x := by
    have hs : (fun y ↦ deriv (fun y' ↦ q t y') y) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (Function.uncurry q) (t, y) (0, 1) := by
      filter_upwards [hqy_ev] with y hqy
      exact ((hqy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_snd_pair t y)).deriv
    rw [hs.differentiableAt_iff]
    exact ((hq.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt x
      (hasDerivAt_snd_pair t x)).differentiableAt
  rw [hck]; change deriv (⇑L ∘ fun y ↦ deriv (fun y' ↦ L (q t y')) y) x = _
  rw [(hy_ev.fun_comp L).deriv_eq]
  change deriv ((L.comp L) ∘ fun y ↦ deriv (fun y' ↦ q t y') y) x = _
  exact ((L.comp L).hasFDerivAt.comp_hasDerivAt x hdx_diff.hasDerivAt).deriv

/-- Second-order Taylor polynomial identity in physical variables `(t, x)` for linear
constant-coefficient systems (`numerics.tex:38, 57`). -/
theorem linear_taylor2_eq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    {q : ℝ → ℝ → (Fin M → ℝ)} {t x dt : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
      deriv (fun s ↦ q s p.2) p.1 = -(A *ᵥ deriv (fun y ↦ q p.1 y) p.2)) :
    q t x + dt • deriv (fun s ↦ q s x) t +
        (dt ^ 2 / 2) • deriv (fun s ↦ deriv (fun s' ↦ q s' x) s) t =
      q t x - dt • (A *ᵥ deriv (fun y ↦ q t y) x) +
        (dt ^ 2 / 2) • (A *ᵥ (A *ᵥ deriv (fun y ↦ deriv (fun y' ↦ q t y') y) x)) := by
  rw [hpde.self_of_nhds, linear_cauchyKovalevskaya A hq hpde, smul_neg, ← sub_eq_add_neg]

end CauchyKovalevskaya

/-! ### 2. Locally-Implicit Weak Prediction Step and Picard Iteration -/

section WeakPredictionStep

/-- Primitive-variable prediction RHS `Θ(α, α_ξ) = -(Δt / Δx) B(α) α_ξ` (`(4.11)`). -/
def predTheta (dt dx : ℝ) (αVal αXi : Fin 5 → ℝ) : Fin 5 → ℝ :=
  -((dt / dx) • (hyqmomPrimMatrix αVal *ᵥ αXi))

theorem predTheta_def (dt dx : ℝ) (αVal αXi : Fin 5 → ℝ) :
    predTheta dt dx αVal αXi = -((dt / dx) • (hyqmomPrimMatrix αVal *ᵥ αXi)) := rfl

@[simp, grind =] theorem predTheta_apply (dt dx : ℝ) (αVal αXi : Fin 5 → ℝ) (m : Fin 5) :
    predTheta dt dx αVal αXi m = -(dt / dx) * (hyqmomPrimMatrix αVal *ᵥ αXi) m := by
  simp [predTheta_def]

@[simp] theorem predTheta_zero_right (dt dx : ℝ) (αVal : Fin 5 → ℝ) :
    predTheta dt dx αVal 0 = 0 := by simp [predTheta_def, Matrix.mulVec_zero]

/-- Initial boundary projection matrix `B ∈ ℝ^{M_P × M_O}` (`(4.17b)` in `numerics.tex:181`),
with `(a, k)` entry `(1 / 4) * ∫ ξ in (-1)..1, Ψ_a(-1, ξ) Φ_k(ξ) dξ`. -/
def predBdyInitMat (M_O : ℕ) : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin M_O) ℝ :=
  Matrix.of fun a k ↦ (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
    dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ

theorem predBdyInitMat_def (M_O : ℕ) : predBdyInitMat M_O = Matrix.of fun a k ↦
    (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ := rfl

@[simp, grind =] theorem predBdyInitMat_apply (M_O : ℕ)
    (a : Fin (M_O * (M_O + 1) / 2)) (k : Fin M_O) :
    predBdyInitMat M_O a k = (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ := rfl

/-- Closed-form Kronecker-delta formula for `predBdyInitMat`. -/
theorem predBdyInitMat_eq_ite (M_O : ℕ) (a : Fin (M_O * (M_O + 1) / 2)) (k : Fin M_O) :
    predBdyInitMat M_O a k =
      if ((spaceTimeIdxEquiv M_O).symm a).1.2 = k.val then
        (1 / 2 : ℝ) * dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.1 (-1)
      else 0 := by
  set ia := (spaceTimeIdxEquiv M_O).symm a
  have hint : ∫ ξ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ =
      dgBasisFun ia.1.1 (-1) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun ia.1.2 ξ * dgBasisFun k.val ξ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [dgSpaceTimeBasisFun_def]; ring
  rw [predBdyInitMat_apply, hint, show (1 / 4 : ℝ) * (dgBasisFun ia.1.1 (-1) *
        ∫ ξ in (-1 : ℝ)..1, dgBasisFun ia.1.2 ξ * dgBasisFun k.val ξ) =
      ((1 / 2 : ℝ) * dgBasisFun ia.1.1 (-1)) *
        ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun ia.1.2 ξ * dgBasisFun k.val ξ) by ring,
    integral_dgBasisFun_mul]
  dsimp only [ia]; split_ifs <;> ring

/-- **Forward-and-reverse IBP identity** (`(4.15) = (4.16)` in `numerics.tex:142-164`). -/
theorem weak_prediction_forward_reverse_ibp (M_O : ℕ) (a : Fin (M_O * (M_O + 1) / 2))
    (α αStar : ℝ → ℝ → ℝ)
    (hα_diff : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ α t ξ) (deriv (fun t ↦ α t ξ) τ) τ)
    (hα_cont : Continuous (fun p : ℝ × ℝ ↦ α p.1 p.2))
    (hdα_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ α t p.2) p.1))
    (hS1 : IntervalIntegrable (fun ξ ↦ αStar 1 ξ * dgSpaceTimeBasisFun M_O a 1 ξ) volume (-1) 1)
    (hSn1 : IntervalIntegrable
      (fun ξ ↦ αStar (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ) volume (-1) 1) :
    (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1, αStar 1 ξ * dgSpaceTimeBasisFun M_O a 1 ξ) -
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1, αStar (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ) -
      (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        α τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t ξ) τ) =
    (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
        (αStar 1 ξ - α 1 ξ) * dgSpaceTimeBasisFun M_O a 1 ξ) -
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
        (αStar (-1) ξ - α (-1) ξ) * dgSpaceTimeBasisFun M_O a (-1) ξ) +
      (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ) := by
  have hdψ : ∀ τ ξ, deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t ξ) τ =
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm a).1.1).derivative.eval τ *
        dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.2 ξ :=
    fun τ ξ ↦ (hasDerivAt_dgSpaceTimeBasisFun_tau M_O a τ ξ).deriv
  have hc_dψ : Continuous (fun p : ℝ × ℝ ↦
      α p.1 p.2 * deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t p.2) p.1) := by
    simp_rw [hdψ]; fun_prop
  have hc_dα : Continuous (fun p : ℝ × ℝ ↦
      dgSpaceTimeBasisFun M_O a p.1 p.2 * deriv (fun t ↦ α t p.2) p.1) :=
    (continuous_dgSpaceTimeBasisFun M_O a).mul hdα_cont
  have hI_sum : ∫ ξ in (-1 : ℝ)..1, (∫ τ in (-1 : ℝ)..1,
        α τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t ξ) τ) +
      (∫ τ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ) =
      ∫ ξ in (-1 : ℝ)..1, α 1 ξ * dgSpaceTimeBasisFun M_O a 1 ξ -
        α (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    have hI1 : IntervalIntegrable
        (fun τ ↦ α τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t ξ) τ) volume (-1) 1 := by
      simp_rw [hdψ]
      exact ((hα_cont.comp (continuous_id.prodMk continuous_const)).mul
        (by fun_prop)).intervalIntegrable (-1) 1
    have hI2 : IntervalIntegrable
        (fun τ ↦ dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ) volume (-1) 1 :=
      (hc_dα.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ α τ ξ * dgSpaceTimeBasisFun M_O a τ ξ) (fun τ hτ ↦ ?_) (hI1.add hI2)
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    exact ((hα_diff ξ hξ τ hτ).mul ((hasDerivAt_dgSpaceTimeBasisFun_tau M_O a τ ξ).congr_deriv
      (hdψ τ ξ).symm)).congr_deriv (by ring)
  have hIb : ∀ t : ℝ,
      IntervalIntegrable (fun ξ ↦ α t ξ * dgSpaceTimeBasisFun M_O a t ξ) volume (-1) 1 :=
    fun t ↦ ((hα_cont.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_dgSpaceTimeBasisFun M_O a).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-1) 1
  have hcont_p (g : ℝ → ℝ → ℝ) (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
      IntervalIntegrable (fun ξ ↦ ∫ τ in (-1 : ℝ)..1, g τ ξ) volume (-1) 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ τ ↦ g τ ξ) (hg.comp continuous_swap) (-1) 1).intervalIntegrable (-1) 1
  rw [stIntegral_swap (fun τ ξ ↦ α τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O a t ξ) τ)
      hc_dψ,
    stIntegral_swap (fun τ ξ ↦ dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ) hc_dα]
  rw [intervalIntegral.integral_add (hcont_p _ hc_dψ) (hcont_p _ hc_dα),
    intervalIntegral.integral_sub (hIb 1) (hIb (-1))] at hI_sum
  have hsub : ∀ t, IntervalIntegrable
      (fun ξ ↦ αStar t ξ * dgSpaceTimeBasisFun M_O a t ξ) volume (-1) 1 →
      ∫ ξ in (-1 : ℝ)..1, (αStar t ξ - α t ξ) * dgSpaceTimeBasisFun M_O a t ξ =
        (∫ ξ in (-1 : ℝ)..1, αStar t ξ * dgSpaceTimeBasisFun M_O a t ξ) -
        (∫ ξ in (-1 : ℝ)..1, α t ξ * dgSpaceTimeBasisFun M_O a t ξ) := fun t ht ↦ by
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub ht (hIb t)
  rw [hsub 1 hS1, hsub (-1) hSn1]; linarith

/-- **Weak prediction IBP matrix identity** (`numerics.tex:155-189`): for modal ansatz
`α(τ, ξ) = ∑ b, W b m * Ψ_b(τ, ξ)` and boundary values `α*(1, ξ) = α(1, ξ)`,
`α*(-1, ξ) = ∑ k, A k m * Φ_k(ξ)`, the reverse-IBP residual equals
`(predStiffnessMat M_O *ᵥ (fun b ↦ W b m) - predBdyInitMat M_O *ᵥ (fun k ↦ A k m)) a`. -/
theorem weak_prediction_ibp_identity (M_O : ℕ) {M : ℕ}
    (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ) (A : Fin M_O → Fin M → ℝ)
    (m : Fin M) (a : Fin (M_O * (M_O + 1) / 2)) :
    let α : ℝ → ℝ → ℝ := fun τ ξ ↦ ∑ b, W b m * dgSpaceTimeBasisFun M_O b τ ξ
    let αStar : ℝ → ℝ → ℝ := fun τ ξ ↦
      if τ = 1 then α 1 ξ else ∑ k, A k m * dgBasisFun k.val ξ
    (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
        (αStar 1 ξ - α 1 ξ) * dgSpaceTimeBasisFun M_O a 1 ξ) -
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
        (αStar (-1) ξ - α (-1) ξ) * dgSpaceTimeBasisFun M_O a (-1) ξ) +
      (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ) =
      (predStiffnessMat M_O *ᵥ (fun b ↦ W b m) - predBdyInitMat M_O *ᵥ (fun k ↦ A k m)) a := by
  intro α αStar
  have hn1 : ∀ ξ : ℝ, αStar (-1) ξ = ∑ k : Fin M_O, A k m * dgBasisFun k.val ξ :=
    fun ξ ↦ by simp [αStar, show (-1 : ℝ) ≠ 1 by norm_num]
  have hderiv : ∀ τ ξ : ℝ, deriv (fun t ↦ α t ξ) τ =
      ∑ b, W b m * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ := fun τ ξ ↦
    (HasDerivAt.fun_sum fun b _ ↦ ((hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).congr_deriv
      (hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv.symm).const_mul (W b m)).deriv
  have hinit : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, αStar (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ =
      (predBdyInitMat M_O *ᵥ (fun k ↦ A k m)) a := by
    simp_rw [hn1, Finset.sum_mul, mul_assoc,
      mul_comm (dgBasisFun _ _) (dgSpaceTimeBasisFun _ _ _ _)]
    rw [← sum_mul_intervalIntegral_eq Finset.univ (fun k ↦ A k m)
        (fun k ξ ↦ dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ)
        (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1),
      Finset.mul_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [predBdyInitMat_apply]; ring
  have hbdy : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, α (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ =
      ∑ b, W b m * ((1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) := by
    simp_rw [α, Finset.sum_mul, mul_assoc,
      mul_comm (dgSpaceTimeBasisFun M_O _ (-1) _) (dgSpaceTimeBasisFun M_O a (-1) _)]
    rw [← sum_mul_intervalIntegral_eq Finset.univ (fun b ↦ W b m)
        (fun b ξ ↦ dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ)
        (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvol : (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ α t ξ) τ =
      ∑ b, W b m * ((1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) := by
    simp_rw [hderiv, Finset.mul_sum, show ∀ b τ ξ,
        dgSpaceTimeBasisFun M_O a τ ξ * (W b m * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) =
        W b m * ((dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.1 τ *
          (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ) *
          (dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.2 ξ *
            dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ)) from fun b τ ξ ↦ by
      rw [dgSpaceTimeBasisFun_def, (hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv]; ring]
    rw [← sum_mul_stIntegral_sep_eq Finset.univ (fun b ↦ W b m)
        (fun b τ ↦ dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.1 τ *
          (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ)
        (fun b ξ ↦ dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.2 ξ *
          dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ)
        (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [mul_left_comm]; congr 2
    refine intervalIntegral.integral_congr fun τ _ ↦ intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [dgSpaceTimeBasisFun_def, (hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv]; ring
  have hsplit : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (αStar (-1) ξ - α (-1) ξ) * dgSpaceTimeBasisFun M_O a (-1) ξ =
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1, αStar (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ) -
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1, α (-1) ξ * dgSpaceTimeBasisFun M_O a (-1) ξ) := by
    simp_rw [sub_mul]; rw [intervalIntegral.integral_sub
      (by simp_rw [hn1]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_sub]
  simp_rw [show ∀ ξ, (αStar 1 ξ - α 1 ξ) * dgSpaceTimeBasisFun M_O a 1 ξ = 0 from
      fun _ ↦ by simp [αStar], intervalIntegral.integral_zero, mul_zero, zero_sub]
  rw [hsplit, hinit, hbdy, hvol, neg_sub, sub_add_eq_add_sub, add_comm (∑ b, _),
    ← Finset.sum_add_distrib, Pi.sub_apply]
  congr 1; simp only [Matrix.mulVec, dotProduct, predStiffnessMat_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Exact Gauss–Legendre quadrature for `predBdyInitMat *ᵥ A`** (`(4.17b)` vs `(4.19)`). -/
theorem predBdyInitMat_mulVec_eq_glQuad {M_O : ℕ} (_hM : 0 < M_O)
    (A : Fin M_O → ℝ) (a : Fin (M_O * (M_O + 1) / 2)) :
    (predBdyInitMat M_O *ᵥ A) a = (1 / 4 : ℝ) * ∑ b : Fin M_O,
      glWeight M_O b * dgSpaceTimeBasisFun M_O a (-1) (glNode M_O b) *
        (∑ k : Fin M_O, A k * dgBasisFun k.val (glNode M_O b)) := by
  set ia := (spaceTimeIdxEquiv M_O).symm a
  have hquad : ∀ k : Fin M_O, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ =
      ∑ b : Fin M_O, glWeight M_O b *
        (dgSpaceTimeBasisFun M_O a (-1) (glNode M_O b) * dgBasisFun k.val (glNode M_O b)) := by
    intro k
    let p : ℝ[X] := Polynomial.C (dgBasisFun ia.1.1 (-1)) * dgBasisPoly ia.1.2 * dgBasisPoly k.val
    have hp_eval : ∀ ξ : ℝ, p.eval ξ = dgSpaceTimeBasisFun M_O a (-1) ξ * dgBasisFun k.val ξ :=
      fun ξ ↦ by simp [p, eval_dgBasisPoly, dgSpaceTimeBasisFun_def, mul_assoc]; rfl
    have hp_deg : p.natDegree < 2 * M_O := by
      have h1 := (Polynomial.natDegree_C_mul_le (dgBasisFun ia.1.1 (-1)) (dgBasisPoly ia.1.2)).trans
        (natDegree_dgBasisPoly ia.1.2).le
      have h2 := (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add h1 (natDegree_dgBasisPoly k.val).le)
      have hia : ia.1.2 < M_O := lt_of_le_of_lt (Nat.le_add_left _ _) ia.2
      exact lt_of_le_of_lt h2 (by omega)
    simpa only [hp_eval] using glQuad_exact M_O hp_deg
  rw [Matrix.mulVec, dotProduct]
  simp_rw [predBdyInitMat_apply, hquad, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Initial primitive-variable projection `A_i^n ∈ ℝ^{M_O × 5}` (`(4.18b)`). -/
def initPrimProj (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  fun k ↦ (1 / 2 : ℝ) • ∑ a : Fin M_O, (glWeight M_O a * dgBasisFun k.val (glNode M_O a)) •
    consToPrim (fun m ↦ ∑ ℓ : Fin M_O, Q ℓ m * dgBasisFun ℓ.val (glNode M_O a))

theorem initPrimProj_def (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) : initPrimProj M_O Q =
    fun k ↦ (1 / 2 : ℝ) • ∑ a : Fin M_O, (glWeight M_O a * dgBasisFun k.val (glNode M_O a)) •
      consToPrim (fun m ↦ ∑ ℓ : Fin M_O, Q ℓ m * dgBasisFun ℓ.val (glNode M_O a)) := rfl

@[simp, grind =] theorem initPrimProj_apply (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ)
    (k : Fin M_O) (m : Fin 5) :
    initPrimProj M_O Q k m = (1 / 2 : ℝ) * ∑ a : Fin M_O,
      glWeight M_O a * dgBasisFun k.val (glNode M_O a) *
        consToPrim (fun m' ↦ ∑ ℓ : Fin M_O, Q ℓ m' * dgBasisFun ℓ.val (glNode M_O a)) m := by
  simp [initPrimProj_def, Finset.sum_apply, mul_assoc]

/-- Constant-state initial primitive projection (`Q 0 = q₀`, higher modes `0`). -/
theorem initPrimProj_const {M_O : ℕ} (hM : 0 < M_O) (q₀ : Fin 5 → ℝ)
    {Q : Fin M_O → Fin 5 → ℝ} (hQ0 : Q ⟨0, hM⟩ = q₀)
    (hQr : ∀ ℓ : Fin M_O, ℓ.val ≠ 0 → Q ℓ = 0) (k : Fin M_O) :
    initPrimProj M_O Q k = if k.val = 0 then consToPrim q₀ else 0 := by
  ext m; rw [initPrimProj_apply]
  have hval : ∀ ξ : ℝ, (fun m' ↦ ∑ ℓ : Fin M_O, Q ℓ m' * dgBasisFun ℓ.val ξ) = q₀ := fun ξ ↦ by
    ext m'; rw [Fintype.sum_eq_single ⟨0, hM⟩ fun ℓ hℓ ↦ by
      rw [hQr ℓ (Fin.val_ne_of_ne hℓ), Pi.zero_apply, zero_mul]]; simp [hQ0]
  simp_rw [hval, show ∀ a : Fin M_O, glWeight M_O a * dgBasisFun k.val (glNode M_O a) *
      consToPrim q₀ m = (glWeight M_O a * dgBasisFun k.val (glNode M_O a) *
        dgBasisFun 0 (glNode M_O a)) * consToPrim q₀ m from fun a ↦ by simp,
    ← Finset.sum_mul, ← mul_assoc, sum_glWeight_mul_dgBasisFun_mul k.isLt hM]
  split_ifs <;> simp

/-- Weak prediction RHS (`(4.17)` with Gauss–Legendre quadrature, before inverting `L`). -/
def lxwPredRHS (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (c : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
    glWeight M_O i * glWeight M_O j * dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) *
      predTheta dt dx
        (fun m' ↦ ∑ b, W b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
        (fun m' ↦ ∑ b, W b m' *
          deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m +
  (1 / 4 : ℝ) * ∑ j : Fin M_O, glWeight M_O j * dgSpaceTimeBasisFun M_O c (-1) (glNode M_O j) *
    (∑ k : Fin M_O, A k m * dgBasisFun k.val (glNode M_O j))

theorem lxwPredRHS_def (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (c : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    lxwPredRHS M_O dt dx A W c m = (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
      glWeight M_O i * glWeight M_O j * dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) *
        predTheta dt dx
          (fun m' ↦ ∑ b, W b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
          (fun m' ↦ ∑ b, W b m' *
            deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m +
    (1 / 4 : ℝ) * ∑ j : Fin M_O, glWeight M_O j * dgSpaceTimeBasisFun M_O c (-1) (glNode M_O j) *
      (∑ k : Fin M_O, A k m * dgBasisFun k.val (glNode M_O j)) := rfl

/-- Single Picard iteration for the weak prediction step (`(4.19)` in `numerics.tex:204-209`). -/
def lxwPicardStep (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) : ℝ :=
  ((predStiffnessMat M_O)⁻¹ *ᵥ fun c ↦ lxwPredRHS M_O dt dx A W c m) b

theorem lxwPicardStep_def (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    lxwPicardStep M_O dt dx A W b m =
      ((predStiffnessMat M_O)⁻¹ *ᵥ fun c ↦ lxwPredRHS M_O dt dx A W c m) b := rfl

/-- Explicit `Ψ̂ = L⁻¹ Ψ` expansion of `lxwPicardStep` matching `(4.19)`. -/
theorem lxwPicardStep_eq_psiHat (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (r : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    let psiHat : ℝ → ℝ → Fin (M_O * (M_O + 1) / 2) → ℝ :=
      fun τ ξ ↦ (predStiffnessMat M_O)⁻¹ *ᵥ fun c ↦ dgSpaceTimeBasisFun M_O c τ ξ
    lxwPicardStep M_O dt dx A W r m =
      (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
        glWeight M_O i * glWeight M_O j * psiHat (glNode M_O i) (glNode M_O j) r *
          predTheta dt dx
            (fun m' ↦ ∑ b, W b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
            (fun m' ↦ ∑ b, W b m' *
              deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m +
      (1 / 4 : ℝ) * ∑ j : Fin M_O, glWeight M_O j * psiHat (-1) (glNode M_O j) r *
        (∑ k : Fin M_O, A k m * dgBasisFun k.val (glNode M_O j)) := by
  intro psiHat
  have hrhs : (fun c ↦ lxwPredRHS M_O dt dx A W c m) =
      (1 / 4 : ℝ) • ∑ i : Fin M_O, ∑ j : Fin M_O,
        (glWeight M_O i * glWeight M_O j * predTheta dt dx
          (fun m' ↦ ∑ b, W b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
          (fun m' ↦ ∑ b, W b m' *
            deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m) •
          (fun c ↦ dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j)) +
      (1 / 4 : ℝ) • ∑ j : Fin M_O,
        (glWeight M_O j * ∑ k : Fin M_O, A k m * dgBasisFun k.val (glNode M_O j)) •
          (fun c ↦ dgSpaceTimeBasisFun M_O c (-1) (glNode M_O j)) := by
    ext c; simp only [lxwPredRHS_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1 <;> congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [lxwPicardStep_def, hrhs, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, psiHat]
  congr 1 <;> congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fixed-point equivalence for `lxwPicardStep` via `isUnit_predStiffnessMat`. -/
theorem lxwPicardStep_fixedPoint_iff (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    lxwPicardStep M_O dt dx A W = W ↔
      ∀ m : Fin 5, predStiffnessMat M_O *ᵥ (fun b ↦ W b m) =
        fun c ↦ lxwPredRHS M_O dt dx A W c m := by
  have hdet := (predStiffnessMat M_O).isUnit_iff_isUnit_det.mp (isUnit_predStiffnessMat M_O)
  constructor
  · intro h m
    have hm : (predStiffnessMat M_O)⁻¹ *ᵥ (fun c ↦ lxwPredRHS M_O dt dx A W c m) =
        fun b ↦ W b m := by ext b; exact congrFun (congrFun h b) m
    rw [← hm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro h; ext b m
    have hm := congrArg (fun v ↦ ((predStiffnessMat M_O)⁻¹ *ᵥ v) b) (h m).symm
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm; exact hm

/-- **Constant-state fixed point**: for `0 < M_O`, a constant primitive state `α₀` produces a
constant space-time Picard fixed point (`W = fun b ↦ if b.val = 0 then α₀ else 0`). -/
theorem lxwPicardStep_const {M_O : ℕ} (hM : 0 < M_O) (dt dx : ℝ) (α₀ : Fin 5 → ℝ) :
    let A : Fin M_O → Fin 5 → ℝ := fun k ↦ if k.val = 0 then α₀ else 0
    let W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ := fun b ↦ if b.val = 0 then α₀ else 0
    lxwPicardStep M_O dt dx A W = W := by
  intro A W
  have hMP : 0 < M_O * (M_O + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  rw [lxwPicardStep_fixedPoint_iff]; intro m; ext c
  have hdxi : ∀ (i j : Fin M_O) (m' : Fin 5), (∑ b : Fin (M_O * (M_O + 1) / 2), W b m' *
      deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) = 0 := by
    intro i j m'
    rw [Fintype.sum_eq_single ⟨0, hMP⟩ fun b hb ↦ by simp [W, Fin.val_ne_of_ne hb],
      show (fun x ↦ dgSpaceTimeBasisFun M_O ⟨0, hMP⟩ (glNode M_O i) x) = fun _ ↦ 1 from
        funext fun x ↦ dgSpaceTimeBasisFun_zero hM _ x]; simp
  have hrhs_zero : (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
      glWeight M_O i * glWeight M_O j * dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) *
        predTheta dt dx
          (fun m' ↦ ∑ b, W b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
          (fun m' ↦ ∑ b, W b m' *
            deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m = 0 := by
    simp_rw [hdxi, show (fun _ : Fin 5 ↦ (0 : ℝ)) = 0 from rfl, predTheta_zero_right,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_zero]
  have hL0 : predStiffnessMat M_O c ⟨0, hMP⟩ = predBdyInitMat M_O c ⟨0, hM⟩ := by
    have hd0 : ∀ τ ξ : ℝ, deriv (fun t ↦ dgSpaceTimeBasisFun M_O ⟨0, hMP⟩ t ξ) τ = 0 :=
      fun τ ξ ↦ by rw [show (fun t ↦ dgSpaceTimeBasisFun M_O ⟨0, hMP⟩ t ξ) = fun _ ↦ 1 from
        funext fun t ↦ dgSpaceTimeBasisFun_zero hM t ξ, deriv_const]
    rw [predStiffnessMat_apply, predBdyInitMat_apply]
    simp_rw [hd0, mul_zero, intervalIntegral.integral_zero, mul_zero, zero_add,
      dgSpaceTimeBasisFun_zero hM, dgBasisFun_zero]
  rw [lxwPredRHS_def, hrhs_zero, zero_add, ← predBdyInitMat_mulVec_eq_glQuad hM (fun k ↦ A k m) c,
    Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single ⟨0, hMP⟩ (fun b hb ↦ by simp [W, Fin.val_ne_of_ne hb]),
    Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single ⟨0, hM⟩ (fun k hk ↦ by simp [A, Fin.val_ne_of_ne hk]), hL0]

end WeakPredictionStep

/-! ### 3. Linear Predictor–Corrector Equivalence (`numerics.tex:57`) -/

section LinearPredictorCorrector

/-- Linear constant-coefficient prediction RHS `Θ_lin(α_ξ) = -(Δt / Δx) (A *ᵥ α_ξ)`. -/
def linearPredTheta {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (αXi : Fin M → ℝ) : Fin M → ℝ := -((dt / dx) • (A *ᵥ αXi))

theorem linearPredTheta_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (αXi : Fin M → ℝ) : linearPredTheta A dt dx αXi = -((dt / dx) • (A *ᵥ αXi)) := rfl

@[simp, grind =] theorem linearPredTheta_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (αXi : Fin M → ℝ) (m : Fin M) :
    linearPredTheta A dt dx αXi m = -(dt / dx) * (A *ᵥ αXi) m := by
  simp [linearPredTheta_def]

/-- Linear constant-coefficient weak prediction RHS with Gauss–Legendre quadrature. -/
def linearPredRHS (M_O : ℕ) {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin M_O → Fin M → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ)
    (c : Fin (M_O * (M_O + 1) / 2)) (m : Fin M) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
    glWeight M_O i * glWeight M_O j *
      dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) *
      linearPredTheta A dt dx (fun m' ↦ ∑ b, W b m' *
        deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m +
  (1 / 4 : ℝ) * ∑ j : Fin M_O,
    glWeight M_O j * dgSpaceTimeBasisFun M_O c (-1) (glNode M_O j) *
      (∑ k : Fin M_O, Q k m * dgBasisFun k.val (glNode M_O j))

theorem linearPredRHS_def (M_O : ℕ) {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin M_O → Fin M → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ)
    (c : Fin (M_O * (M_O + 1) / 2)) (m : Fin M) :
    linearPredRHS M_O A dt dx Q W c m = (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O,
      glWeight M_O i * glWeight M_O j *
        dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) *
        linearPredTheta A dt dx (fun m' ↦ ∑ b, W b m' *
          deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m +
    (1 / 4 : ℝ) * ∑ j : Fin M_O,
      glWeight M_O j * dgSpaceTimeBasisFun M_O c (-1) (glNode M_O j) *
        (∑ k : Fin M_O, Q k m * dgBasisFun k.val (glNode M_O j)) := rfl

/-- Single Picard iteration for the linear constant-coefficient weak prediction step. -/
def linearPicardStep (M_O : ℕ) {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin M_O → Fin M → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin M) : ℝ :=
  ((predStiffnessMat M_O)⁻¹ *ᵥ fun c ↦ linearPredRHS M_O A dt dx Q W c m) b

theorem linearPicardStep_def (M_O : ℕ) {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin M_O → Fin M → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin M) :
    linearPicardStep M_O A dt dx Q W b m =
      ((predStiffnessMat M_O)⁻¹ *ᵥ fun c ↦ linearPredRHS M_O A dt dx Q W c m) b := rfl

/-- Exact 2nd-order space-time Taylor ansatz on `[-1, 1]^2` for `M_O = 3` spatial modes `Q`. -/
def linearTaylor2Ansatz {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin 3 → Fin M → ℝ) (τ ξ : ℝ) : Fin M → ℝ :=
  let q0 : Fin M → ℝ := fun m ↦ ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).eval ξ
  let q0' : Fin M → ℝ := fun m ↦ ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).derivative.eval ξ
  let q0'' : Fin M → ℝ := fun m ↦
    ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).derivative.derivative.eval ξ
  q0 - ((dt / dx) * (1 + τ)) • (A *ᵥ q0') +
    (((dt / dx) ^ 2 * (1 + τ) ^ 2) / 2) • (A *ᵥ (A *ᵥ q0''))

theorem linearTaylor2Ansatz_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ)
    (Q : Fin 3 → Fin M → ℝ) (τ ξ : ℝ) :
    linearTaylor2Ansatz A dt dx Q τ ξ =
      (fun m ↦ ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).eval ξ) -
      ((dt / dx) * (1 + τ)) •
        (A *ᵥ fun m ↦ ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).derivative.eval ξ) +
      (((dt / dx) ^ 2 * (1 + τ) ^ 2) / 2) • (A *ᵥ (A *ᵥ fun m ↦
        ∑ k : Fin 3, Q k m * (dgBasisPoly k.val).derivative.derivative.eval ξ)) := rfl

private lemma mvPoly_C_mul_deg_le (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.C r * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

private lemma mvPoly_sum_C_mul_deg_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → MvPolynomial (Fin 2) ℝ) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, MvPolynomial.C (c i) * f i).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi ↦ (mvPoly_C_mul_deg_le (c i) (f i)).trans (hf i hi))

private lemma mvPoly_pderiv_one_basis (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) (τ ξ : ℝ) :
    MvPolynomial.eval ![τ, ξ] (MvPolynomial.pderiv (1 : Fin 2) (dgSpaceTimeBasisMvPoly M_O b)) =
      deriv (fun x ↦ dgSpaceTimeBasisFun M_O b τ x) ξ := by
  rw [dgSpaceTimeBasisMvPoly_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hp0 : MvPolynomial.pderiv (1 : Fin 2) (Polynomial.aeval (MvPolynomial.X (R := ℝ) 0)
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1)) = 0 := by
    induction dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1 using Polynomial.induction_on' with
    | add _ _ hp hq => simp only [map_add, hp, hq, add_zero]
    | monomial _ _ => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [MvPolynomial.algebraMap_eq]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) (Polynomial.aeval (MvPolynomial.X (R := ℝ) 1)
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2)) =
      Polynomial.aeval (MvPolynomial.X (R := ℝ) 1)
        (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2).derivative := by
    induction dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2 using Polynomial.induction_on' with
    | add _ _ hp hq => simp only [map_add, hp, hq]
    | monomial n _ => cases n with
      | zero => simp
      | succ _ =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_X]
  rw [hp0, hp1, mul_zero, add_zero, map_mul, eval_aeval_mvPoly, eval_aeval_mvPoly,
    eval_dgBasisPoly, (hasDerivAt_dgSpaceTimeBasisFun_xi M_O b τ ξ).deriv]; simp

private lemma linearPicard_step_of_pde {M_O : ℕ} (hM : 0 < M_O) {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℝ) (dt dx : ℝ) (Q : Fin M_O → Fin M → ℝ)
    (W_u W_v : Fin (M_O * (M_O + 1) / 2) → Fin M → ℝ)
    (hbdy : ∀ ξ : ℝ, ∀ m : Fin M,
      (∑ b, W_v b m * dgSpaceTimeBasisFun M_O b (-1) ξ) = ∑ k : Fin M_O, Q k m * dgBasisFun k.val ξ)
    (hpde : ∀ τ ξ : ℝ, ∀ m : Fin M,
      deriv (fun t ↦ ∑ b, W_v b m * dgSpaceTimeBasisFun M_O b t ξ) τ =
        linearPredTheta A dt dx (fun m' ↦ ∑ b, W_u b m' *
          deriv (fun x ↦ dgSpaceTimeBasisFun M_O b τ x) ξ) m) :
    linearPicardStep M_O A dt dx Q W_u = W_v := by
  have hdet := (predStiffnessMat M_O).isUnit_iff_isUnit_det.mp (isUnit_predStiffnessMat M_O)
  ext b m
  suffices hstiff : predStiffnessMat M_O *ᵥ (fun b' ↦ W_v b' m) =
      fun c ↦ linearPredRHS M_O A dt dx Q W_u c m by
    have hm := congrArg (fun v ↦ ((predStiffnessMat M_O)⁻¹ *ᵥ v) b) hstiff.symm
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm; exact hm
  ext c
  have hibp := weak_prediction_ibp_identity M_O W_v Q m c
  dsimp only at hibp
  have hn1 : ∀ ξ : ℝ, ((if (-1 : ℝ) = 1 then ∑ b', W_v b' m * dgSpaceTimeBasisFun M_O b' 1 ξ
      else ∑ k, Q k m * dgBasisFun k.val ξ) - ∑ b', W_v b' m *
      dgSpaceTimeBasisFun M_O b' (-1) ξ) * dgSpaceTimeBasisFun M_O c (-1) ξ = 0 := fun ξ ↦ by
    rw [ite_eq_right_iff.mpr (by norm_num), hbdy ξ m, sub_self, zero_mul]
  simp only [ite_true, hn1, sub_self, zero_mul, intervalIntegral.integral_zero, mul_zero,
    zero_add] at hibp
  have hdiff : (predStiffnessMat M_O *ᵥ (fun b' ↦ W_v b' m)) c =
      (predStiffnessMat M_O *ᵥ (fun b' ↦ W_v b' m) - predBdyInitMat M_O *ᵥ (fun k ↦ Q k m)) c +
      (predBdyInitMat M_O *ᵥ (fun k ↦ Q k m)) c := by simp
  rw [hdiff, ← hibp, predBdyInitMat_mulVec_eq_glQuad hM (fun k ↦ Q k m) c, linearPredRHS_def]
  congr 1; simp_rw [hpde]
  let P : MvPolynomial (Fin 2) ℝ := dgSpaceTimeBasisMvPoly M_O c *
    (MvPolynomial.C (-(dt / dx)) * ∑ m' : Fin M, MvPolynomial.C (A m m') *
      ∑ b' : Fin (M_O * (M_O + 1) / 2), MvPolynomial.C (W_u b' m') *
        MvPolynomial.pderiv (1 : Fin 2) (dgSpaceTimeBasisMvPoly M_O b'))
  have hev_p : ∀ τ ξ : ℝ, MvPolynomial.eval ![τ, ξ] P =
      dgSpaceTimeBasisFun M_O c τ ξ * linearPredTheta A dt dx (fun m' ↦ ∑ b', W_u b' m' *
        deriv (fun x ↦ dgSpaceTimeBasisFun M_O b' τ x) ξ) m := fun τ ξ ↦ by
    simp only [P, map_mul, map_sum, MvPolynomial.eval_C, eval_dgSpaceTimeBasisMvPoly,
      mvPoly_pderiv_one_basis, linearPredTheta_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hdegP : P.totalDegree ≤ 2 * (M_O - 1) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add ?_ ?_).trans_eq (two_mul _).symm)
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (dgSpaceTimeBasisMvPoly_mem_restrictTotalDegree M_O c)
    · exact (mvPoly_C_mul_deg_le _ _).trans <| mvPoly_sum_C_mul_deg_le _ _ _ fun _ _ ↦
        mvPoly_sum_C_mul_deg_le _ _ _ fun b' _ ↦
          (MvPolynomial.mem_restrictTotalDegree _ _ _).mp <|
            (span_dgSpaceTimeBasisMvPoly_eq hM) ▸
              pderiv_one_dgSpaceTimeBasisMvPoly_mem_span M_O b'
  have hq := stGLQuad_exact M_O ((MvPolynomial.degreeOf_le_totalDegree P 0).trans_lt (by omega))
    ((MvPolynomial.degreeOf_le_totalDegree P 1).trans_lt (by omega))
  simp_rw [hev_p, ← mul_assoc] at hq; rw [hq]

private def q0PolyOf {M : ℕ} (Q : Fin 3 → Fin M → ℝ) (m : Fin M) : ℝ[X] :=
  ∑ k : Fin 3, Polynomial.C (Q k m) * dgBasisPoly k.val

private lemma q0PolyOf_eval {M : ℕ} (Q : Fin 3 → Fin M → ℝ) (ξ : ℝ) (j : Fin M) :
    (∑ k : Fin 3, Q k j * (dgBasisPoly k.val).eval ξ) = (q0PolyOf Q j).eval ξ := by
  simp [q0PolyOf, Polynomial.eval_finsetSum]

private lemma q0PolyOf_deg {M : ℕ} (Q : Fin 3 → Fin M → ℝ) (m : Fin M) :
    (q0PolyOf Q m).natDegree ≤ 2 :=
  (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [natDegree_dgBasisPoly]; exact Nat.lt_succ_iff.mp k.isLt))

private lemma q0PolyOf_deriv_deg {M : ℕ} (Q : Fin 3 → Fin M → ℝ) (m : Fin M) :
    (q0PolyOf Q m).derivative.natDegree ≤ 1 := by
  by_cases h : (q0PolyOf Q m).natDegree = 0
  · simp [Polynomial.derivative_of_natDegree_zero h]
  · have := Polynomial.natDegree_derivative_lt h; have := q0PolyOf_deg Q m; omega

private lemma q0PolyOf_deriv2_deg {M : ℕ} (Q : Fin 3 → Fin M → ℝ) (m : Fin M) :
    (q0PolyOf Q m).derivative.derivative.natDegree = 0 := by
  by_cases h : (q0PolyOf Q m).derivative.natDegree = 0
  · simp [Polynomial.derivative_of_natDegree_zero h]
  · have := Polynomial.natDegree_derivative_lt h; have := q0PolyOf_deriv_deg Q m; omega

private lemma linearTaylor2_eq_q0PolyOf {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (Q : Fin 3 → Fin M → ℝ) (τ ξ : ℝ) :
    linearTaylor2Ansatz A dt dx Q τ ξ =
      (fun m ↦ (q0PolyOf Q m).eval ξ) -
      ((dt / dx) * (1 + τ)) • (A *ᵥ fun m ↦ (q0PolyOf Q m).derivative.eval ξ) +
      (((dt / dx) ^ 2 * (1 + τ) ^ 2) / 2) •
        (A *ᵥ (A *ᵥ fun m ↦ (q0PolyOf Q m).derivative.derivative.eval ξ)) := by
  rw [linearTaylor2Ansatz_def]
  simp only [q0PolyOf, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

private lemma hasDerivAt_linearTaylor2_tau {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (Q : Fin 3 → Fin M → ℝ) (τ ξ : ℝ) (m : Fin M) :
    HasDerivAt (fun t ↦ linearTaylor2Ansatz A dt dx Q t ξ m)
      (-(dt / dx) * (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.eval ξ) m +
        (dt / dx) ^ 2 * (1 + τ) *
          (A *ᵥ (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ)) m) τ := by
  simp_rw [linearTaylor2_eq_q0PolyOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  let hid : HasDerivAt (fun t : ℝ ↦ t) 1 τ := hasDerivAt_id τ
  exact (((hasDerivAt_const τ ((q0PolyOf Q m).eval ξ)).fun_sub
    (((hid.const_add 1).const_mul (dt / dx)).mul_const _)).fun_add
    (((((hid.const_add 1).pow 2).const_mul ((dt / dx) ^ 2)).div_const 2).mul_const _)).congr_deriv
    (by ring)

private lemma hasDerivAt_linearTaylor2_xi {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (Q : Fin 3 → Fin M → ℝ) (τ ξ : ℝ) (m : Fin M) :
    HasDerivAt (fun x ↦ linearTaylor2Ansatz A dt dx Q τ x m)
      ((q0PolyOf Q m).derivative.eval ξ - ((dt / dx) * (1 + τ)) *
        (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ) m) ξ := by
  simp_rw [linearTaylor2_eq_q0PolyOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hd_q1 : HasDerivAt (fun x ↦ (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.eval x) m)
      ((A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ) m) ξ := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ ((q0PolyOf Q j).derivative.hasDerivAt ξ).const_mul (A m j)
  have hd_q2 : HasDerivAt
      (fun x ↦ (A *ᵥ (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval x)) m) 0 ξ := by
    simp only [Matrix.mulVec, dotProduct]
    have hzero : ∀ r : Fin M, (q0PolyOf Q r).derivative.derivative.derivative.eval ξ = 0 :=
      fun r ↦ by
        rw [Polynomial.derivative_of_natDegree_zero (q0PolyOf_deriv2_deg Q r), Polynomial.eval_zero]
    exact (HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun r _ ↦
      ((q0PolyOf Q r).derivative.derivative.hasDerivAt ξ).const_mul (A j r)).const_mul
      (A m j)).congr_deriv (by simp [hzero])
  simpa using (((q0PolyOf Q m).hasDerivAt ξ).fun_sub
    (hd_q1.const_mul ((dt / dx) * (1 + τ)))).fun_add
    (hd_q2.const_mul (((dt / dx) ^ 2 * (1 + τ) ^ 2) / 2))

private lemma continuous_linearTaylor2 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (Q : Fin 3 → Fin M → ℝ) (m : Fin M) :
    Continuous (fun p : ℝ × ℝ ↦ linearTaylor2Ansatz A dt dx Q p.1 p.2 m) := by
  simp only [linearTaylor2_eq_q0PolyOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]; fun_prop

/-- **Linear predictor–corrector equivalence with 2nd-order Taylor polynomial**
(`numerics.tex:38, 57, 199`): for `M_O = 3` and linear flux `f(q) = A *ᵥ q`, two Picard
iterations from `W₀` give the exact modal representation `W₂` of `linearTaylor2Ansatz` (a fixed
point of `linearPicardStep`), and the GL-quadrature correction equals the exact spatial Legendre
projection of `linearTaylor2Ansatz A dt dx Q 1`. -/
theorem linear_predictor_corrector_eq_taylor2 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (dt dx : ℝ) (Q : Fin 3 → Fin M → ℝ) :
    let q0Poly : Fin M → ℝ[X] := fun m ↦ ∑ k : Fin 3, Polynomial.C (Q k m) * dgBasisPoly k.val
    let stProj : (ℝ → ℝ → Fin M → ℝ) → Fin (3 * (3 + 1) / 2) → Fin M → ℝ := fun u b m ↦
      (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        u τ ξ m * dgSpaceTimeBasisFun 3 b τ ξ
    let W0 := stProj fun _ ξ m ↦ (q0Poly m).eval ξ
    let W1 := linearPicardStep 3 A dt dx Q W0
    let W2 := linearPicardStep 3 A dt dx Q W1
    (∀ τ ξ, (fun m ↦ ∑ b, W2 b m * dgSpaceTimeBasisFun 3 b τ ξ) =
      linearTaylor2Ansatz A dt dx Q τ ξ) ∧
    linearPicardStep 3 A dt dx Q W2 = W2 ∧
    ∀ ℓ : Fin 3,
      let FNeg1 : Fin M → ℝ := (1 / 2 : ℝ) • ∑ b : Fin 3, glWeight 3 b •
        (A *ᵥ fun m ↦ ∑ c, W2 c m * dgSpaceTimeBasisFun 3 c (glNode 3 b) (-1))
      let FPos1 : Fin M → ℝ := (1 / 2 : ℝ) • ∑ b : Fin 3, glWeight 3 b •
        (A *ᵥ fun m ↦ ∑ c, W2 c m * dgSpaceTimeBasisFun 3 c (glNode 3 b) 1)
      Q ℓ + (dt / (2 * dx)) • ∑ a : Fin 3, ∑ b : Fin 3,
          (glWeight 3 a * glWeight 3 b * (dgBasisPoly ℓ.val).derivative.eval (glNode 3 a)) •
            (A *ᵥ fun m ↦ ∑ c, W2 c m * dgSpaceTimeBasisFun 3 c (glNode 3 b) (glNode 3 a)) -
          (dt / dx) • (dgBasisFun ℓ.val 1 • FPos1 - dgBasisFun ℓ.val (-1) • FNeg1) =
        fun m ↦ (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
          dgBasisFun ℓ.val ξ * linearTaylor2Ansatz A dt dx Q 1 ξ m := by
  intro q0Poly stProj W0 W1 W2
  have hM : (0 : ℕ) < 3 := by norm_num
  have hq0_eq : q0Poly = q0PolyOf Q := rfl
  let u1 : ℝ → ℝ → Fin M → ℝ := fun τ ξ ↦ (fun m ↦ (q0PolyOf Q m).eval ξ) -
    ((dt / dx) * (1 + τ)) • (A *ᵥ fun m ↦ (q0PolyOf Q m).derivative.eval ξ)
  let W1' := stProj u1
  let W2' := stProj (linearTaylor2Ansatz A dt dx Q)
  let P0 : Fin M → MvPolynomial (Fin 2) ℝ := fun m ↦
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (q0PolyOf Q m)
  let P1 : Fin M → MvPolynomial (Fin 2) ℝ := fun m ↦
    P0 m - MvPolynomial.C (dt / dx) * (1 + MvPolynomial.X (0 : Fin 2)) *
      ∑ j : Fin M, MvPolynomial.C (A m j) *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (q0PolyOf Q j).derivative
  let P2 : Fin M → MvPolynomial (Fin 2) ℝ := fun m ↦
    P1 m + MvPolynomial.C ((dt / dx) ^ 2 / 2) * (1 + MvPolynomial.X (0 : Fin 2)) ^ 2 *
      ∑ j : Fin M, MvPolynomial.C ((A * A) m j) *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (q0PolyOf Q j).derivative.derivative
  have hX0_deg : (1 + MvPolynomial.X (R := ℝ) (0 : Fin 2)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) (by simp [MvPolynomial.totalDegree_X]))
  have hP0_deg : ∀ m, (P0 m).totalDegree ≤ 2 := fun m ↦
    (totalDegree_aeval_X_le _ 1).trans (q0PolyOf_deg Q m)
  have hP1_deg : ∀ m, (P1 m).totalDegree ≤ 2 := fun m ↦ (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (hP0_deg m) ((MvPolynomial.totalDegree_mul _ _).trans <| Nat.add_le_add
      ((mvPoly_C_mul_deg_le _ _).trans hX0_deg)
      (mvPoly_sum_C_mul_deg_le _ (fun j ↦ A m j) _ fun j _ ↦
        (totalDegree_aeval_X_le _ 1).trans (q0PolyOf_deriv_deg Q j))))
  have hP2_deg : ∀ m, (P2 m).totalDegree ≤ 2 := fun m ↦ (MvPolynomial.totalDegree_add _ _).trans
    (max_le (hP1_deg m) ((MvPolynomial.totalDegree_mul _ _).trans <| Nat.add_le_add
      ((mvPoly_C_mul_deg_le _ _).trans ((MvPolynomial.totalDegree_pow _ 2).trans (by omega)))
      (mvPoly_sum_C_mul_deg_le _ (fun j ↦ (A * A) m j) _ fun j _ ↦
        (totalDegree_aeval_X_le _ 1).trans (q0PolyOf_deriv2_deg Q j).le)))
  have hP0_ev : ∀ τ ξ m, MvPolynomial.eval ![τ, ξ] (P0 m) = (q0PolyOf Q m).eval ξ :=
    fun _ _ _ ↦ by simp [P0, eval_aeval_mvPoly]
  have hP1_ev : ∀ τ ξ m, MvPolynomial.eval ![τ, ξ] (P1 m) = u1 τ ξ m := fun τ ξ m ↦ by
    simp only [P1, map_sub, map_mul, map_add, map_one, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, hP0_ev, eval_aeval_mvPoly, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
  have hP2_ev : ∀ τ ξ m,
      MvPolynomial.eval ![τ, ξ] (P2 m) = linearTaylor2Ansatz A dt dx Q τ ξ m := fun τ ξ m ↦ by
    have hAA := congrFun (Matrix.mulVec_mulVec (fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ)
      A A) m
    rw [linearTaylor2_eq_q0PolyOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAA]
    simp only [P2, map_add, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, hP1_ev, eval_aeval_mvPoly, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]; ring
  have hW0_rep : ∀ τ ξ m, ∑ b, W0 b m * dgSpaceTimeBasisFun 3 b τ ξ = (q0PolyOf Q m).eval ξ :=
    fun τ ξ m ↦ by simpa only [W0, stProj, hq0_eq, hP0_ev] using stProj_mvPoly_eq hM (hP0_deg m) τ ξ
  have hW1'_rep : ∀ τ ξ m, ∑ b, W1' b m * dgSpaceTimeBasisFun 3 b τ ξ = u1 τ ξ m :=
    fun τ ξ m ↦ by simpa only [W1', stProj, hP1_ev] using stProj_mvPoly_eq hM (hP1_deg m) τ ξ
  have hW2'_rep : ∀ τ ξ m, ∑ b, W2' b m * dgSpaceTimeBasisFun 3 b τ ξ =
      linearTaylor2Ansatz A dt dx Q τ ξ m := fun τ ξ m ↦ by
    simpa only [W2', stProj, hP2_ev] using stProj_mvPoly_eq hM (hP2_deg m) τ ξ
  have hW1_eq : W1 = W1' := by
    refine linearPicard_step_of_pde hM A dt dx Q W0 W1' (fun ξ m ↦ ?_) (fun τ ξ m ↦ ?_)
    · rw [hW1'_rep (-1) ξ m]; simp [u1, ← q0PolyOf_eval, eval_dgBasisPoly]
    · simp_rw [fun t ↦ hW1'_rep t ξ m, fun m' ↦ deriv_sum_spaceTimeBasis_xi 3 W0 τ ξ m',
        fun m' x ↦ hW0_rep τ x m', fun m' ↦ ((q0PolyOf Q m').hasDerivAt ξ).deriv]
      have hd1 : HasDerivAt (fun t ↦ u1 t ξ m)
          (-(dt / dx) * (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.eval ξ) m) τ := by
        simp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact ((hasDerivAt_const τ ((q0PolyOf Q m).eval ξ)).fun_sub
          ((((hasDerivAt_id τ).const_add 1).const_mul (dt / dx)).mul_const _)).congr_deriv (by ring)
      rw [hd1.deriv, linearPredTheta_apply]
  have hdu1_xi : ∀ τ ξ m', deriv (fun x ↦ u1 τ x m') ξ = (q0PolyOf Q m').derivative.eval ξ -
      ((dt / dx) * (1 + τ)) * (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ) m' :=
    fun τ ξ m' ↦ by
      have hsum : HasDerivAt (fun x ↦ (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.eval x) m')
          ((A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ) m') ξ := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun j _ ↦ ((q0PolyOf Q j).derivative.hasDerivAt ξ).const_mul _
      exact (((q0PolyOf Q m').hasDerivAt ξ).fun_sub (hsum.const_mul _)).deriv
  have hlin_shared : ∀ τ ξ : ℝ, A *ᵥ (fun m' ↦ (q0PolyOf Q m').derivative.eval ξ -
      ((dt / dx) * (1 + τ)) * (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ) m') =
      (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.eval ξ) - ((dt / dx) * (1 + τ)) •
        (A *ᵥ (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ)) := fun τ ξ ↦ by
    change A *ᵥ ((fun m' ↦ (q0PolyOf Q m').derivative.eval ξ) - ((dt / dx) * (1 + τ)) •
      (A *ᵥ fun j ↦ (q0PolyOf Q j).derivative.derivative.eval ξ)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hW2_eq : W2 = W2' := by
    change linearPicardStep 3 A dt dx Q W1 = W2'; rw [hW1_eq]
    refine linearPicard_step_of_pde hM A dt dx Q W1' W2' (fun ξ m ↦ ?_) (fun τ ξ m ↦ ?_)
    · rw [hW2'_rep (-1) ξ m, linearTaylor2Ansatz_def]; simp [eval_dgBasisPoly]
    · simp_rw [fun t ↦ hW2'_rep t ξ m, fun m' ↦ deriv_sum_spaceTimeBasis_xi 3 W1' τ ξ m',
        fun m' x ↦ hW1'_rep τ x m', hdu1_xi]
      rw [(hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv, linearPredTheta_apply, hlin_shared]
      simp; ring
  have hW2_rep : ∀ τ ξ, (fun m ↦ ∑ b, W2 b m * dgSpaceTimeBasisFun 3 b τ ξ) =
      linearTaylor2Ansatz A dt dx Q τ ξ := fun τ ξ ↦ by ext m; rw [hW2_eq, hW2'_rep τ ξ m]
  have hW2_fix : linearPicardStep 3 A dt dx Q W2 = W2 := by
    rw [hW2_eq]
    refine linearPicard_step_of_pde hM A dt dx Q W2' W2' (fun ξ m ↦ ?_) (fun τ ξ m ↦ ?_)
    · rw [hW2'_rep (-1) ξ m, linearTaylor2Ansatz_def]; simp [eval_dgBasisPoly]
    · simp_rw [fun t ↦ hW2'_rep t ξ m, fun m' ↦ deriv_sum_spaceTimeBasis_xi 3 W2' τ ξ m',
        fun m' x ↦ hW2'_rep τ x m',
        fun m' ↦ (hasDerivAt_linearTaylor2_xi A dt dx Q τ ξ m').deriv]
      rw [(hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv, linearPredTheta_apply, hlin_shared]
      simp; ring
  refine ⟨hW2_rep, hW2_fix, fun ℓ ↦ ?_⟩; ext m
  simp only [hW2_rep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  let fT : ℝ → ℝ → ℝ := fun τ ξ ↦ (A *ᵥ linearTaylor2Ansatz A dt dx Q τ ξ) m
  let V : MvPolynomial (Fin 2) ℝ :=
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (dgBasisPoly ℓ.val).derivative *
      ∑ j : Fin M, MvPolynomial.C (A m j) * P2 j
  have hV_ev : ∀ τ ξ, MvPolynomial.eval ![τ, ξ] V =
      (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ := fun τ ξ ↦ by
    simp only [V, fT, map_mul, eval_aeval_mvPoly, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sum, MvPolynomial.eval_C, hP2_ev, Matrix.mulVec, dotProduct]
  have hV_deg : V.totalDegree ≤ 3 := by
    have h1 : (Polynomial.aeval (MvPolynomial.X (R := ℝ) (1 : Fin 2))
        (dgBasisPoly ℓ.val).derivative).totalDegree ≤ 1 := by
      refine (totalDegree_aeval_X_le _ 1).trans ?_
      by_cases h : (dgBasisPoly ℓ.val).natDegree = 0
      · simp [Polynomial.derivative_of_natDegree_zero h]
      · have := Polynomial.natDegree_derivative_lt h; rw [natDegree_dgBasisPoly] at this
        have := ℓ.isLt; omega
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add h1 (mvPoly_sum_C_mul_deg_le _ (fun j ↦ A m j) P2 fun j _ ↦ hP2_deg j))
  have hvol_int := stGLQuad_exact 3 ((MvPolynomial.degreeOf_le_totalDegree V 0).trans_lt (by omega))
    ((MvPolynomial.degreeOf_le_totalDegree V 1).trans_lt (by omega))
  simp_rw [hV_ev] at hvol_int
  have hvol_swap : (∑ a : Fin 3, ∑ b : Fin 3, glWeight 3 a * glWeight 3 b *
      (dgBasisPoly ℓ.val).derivative.eval (glNode 3 a) * fT (glNode 3 b) (glNode 3 a)) =
      ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ := by
    rw [hvol_int, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hFbdy : ∀ ξ : ℝ, (∑ b : Fin 3, glWeight 3 b * fT (glNode 3 b) ξ) =
      ∫ τ in (-1 : ℝ)..1, fT τ ξ := fun ξ ↦ by
    let pτ : ℝ[X] := ∑ j : Fin M, Polynomial.C (A m j) *
      (Polynomial.C ((q0PolyOf Q j).eval ξ) -
        Polynomial.C ((dt / dx) * (A *ᵥ fun r ↦ (q0PolyOf Q r).derivative.eval ξ) j) *
          (1 + Polynomial.X) + Polynomial.C (((dt / dx) ^ 2 / 2) *
          (A *ᵥ (A *ᵥ fun r ↦ (q0PolyOf Q r).derivative.derivative.eval ξ)) j) *
          (1 + Polynomial.X) ^ 2)
    have hpτ_eval : ∀ τ : ℝ, pτ.eval τ = fT τ ξ := fun τ ↦ by
      rw [show fT τ ξ = (A *ᵥ linearTaylor2Ansatz A dt dx Q τ ξ) m from rfl,
        linearTaylor2_eq_q0PolyOf]
      simp only [pτ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1x : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hpτ_le : pτ.natDegree ≤ 2 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_add_le _ _).trans <|
        max_le ((Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) <|
          (Polynomial.natDegree_C_mul_le _ _).trans (h1x.trans (by norm_num)))
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega)))
    simpa only [hpτ_eval] using (glQuad_exact 3 (hpτ_le.trans_lt (by norm_num))).symm
  have hd_lin : ∀ τ ξ, HasDerivAt (fun x ↦ fT τ x)
      (∑ j : Fin M, A m j * ((q0PolyOf Q j).derivative.eval ξ - ((dt / dx) * (1 + τ)) *
        (A *ᵥ fun r ↦ (q0PolyOf Q r).derivative.derivative.eval ξ) j)) ξ := fun τ ξ ↦ by
    simp only [fT, Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_linearTaylor2_xi A dt dx Q τ ξ j).const_mul _
  have hdt_pde : ∀ τ ξ, -(dt / dx) * deriv (fun x ↦ fT τ x) ξ =
      deriv (fun t ↦ linearTaylor2Ansatz A dt dx Q t ξ m) τ := fun τ ξ ↦ by
    rw [(hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv, (hd_lin τ ξ).deriv]
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (A m _), ← Finset.mul_sum]; ring
  have hcont_t2 : Continuous (fun p : ℝ × ℝ ↦ linearTaylor2Ansatz A dt dx Q p.1 p.2 m) :=
    continuous_linearTaylor2 A dt dx Q m
  have hcont_mat : Continuous (fun p : ℝ × ℝ ↦ fT p.1 p.2) := by
    have := continuous_linearTaylor2 A dt dx Q; simp only [fT, Matrix.mulVec, dotProduct]; fun_prop
  have hibp_ξ : ∀ τ : ℝ, (dgBasisFun ℓ.val 1 * fT τ 1 - dgBasisFun ℓ.val (-1) * fT τ (-1)) -
      ∫ ξ in (-1 : ℝ)..1, (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ =
      ∫ ξ in (-1 : ℝ)..1, dgBasisFun ℓ.val ξ * deriv (fun x ↦ fT τ x) ξ := fun τ ↦ by
    have hI1 : IntervalIntegrable (fun ξ ↦ (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ)
        volume (-1) 1 := ((dgBasisPoly ℓ.val).derivative.continuous.mul
      (hcont_mat.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-1) 1
    have hI2 : IntervalIntegrable (fun ξ ↦ dgBasisFun ℓ.val ξ * deriv (fun x ↦ fT τ x) ξ)
        volume (-1) 1 := by
      simp_rw [fun ξ ↦ (hd_lin τ ξ).deriv]
      exact ((continuous_dgBasisFun ℓ.val).mul (by fun_prop)).intervalIntegrable (-1) 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun ξ ↦ (dgBasisPoly ℓ.val).eval ξ * fT τ ξ) (fun ξ _ ↦ by
        have hmul := ((dgBasisPoly ℓ.val).hasDerivAt ξ).mul (hd_lin τ ξ)
        rw [← (hd_lin τ ξ).deriv, eval_dgBasisPoly] at hmul; exact hmul) (hI1.add hI2)
    rw [intervalIntegral.integral_add hI1 hI2, eval_dgBasisPoly, eval_dgBasisPoly] at hftc
    linarith
  have hcont_dt : Continuous (fun p : ℝ × ℝ ↦
      dgBasisFun ℓ.val p.2 * deriv (fun t ↦ linearTaylor2Ansatz A dt dx Q t p.2 m) p.1) := by
    simp_rw [fun τ ξ ↦ (hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv, Matrix.mulVec,
      dotProduct]; fun_prop
  have hI_vol : IntervalIntegrable (fun τ ↦ ∫ ξ in (-1 : ℝ)..1,
      (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ) volume (-1) 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((dgBasisPoly ℓ.val).derivative.continuous.comp continuous_snd |>.mul hcont_mat) (-1)
      1).intervalIntegrable (-1) 1
  have hIc : ∀ ξ : ℝ, IntervalIntegrable (fun τ ↦ dgBasisFun ℓ.val ξ * fT τ ξ) volume (-1) 1 :=
    fun ξ ↦ (continuous_const.mul
      (hcont_mat.comp (continuous_id.prodMk continuous_const))).intervalIntegrable (-1) 1
  have hcorr_step : (dt / (2 * dx)) * (∑ a : Fin 3, ∑ b : Fin 3,
        glWeight 3 a * glWeight 3 b * (dgBasisPoly ℓ.val).derivative.eval (glNode 3 a) *
          fT (glNode 3 b) (glNode 3 a)) -
      (dt / dx) * (dgBasisFun ℓ.val 1 * ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, fT τ 1) -
        dgBasisFun ℓ.val (-1) * ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, fT τ (-1))) =
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun ℓ.val ξ *
        (linearTaylor2Ansatz A dt dx Q 1 ξ m - linearTaylor2Ansatz A dt dx Q (-1) ξ m) := by
    rw [hvol_swap, show (dt / dx) *
          (dgBasisFun ℓ.val 1 * ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, fT τ 1) -
            dgBasisFun ℓ.val (-1) * ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, fT τ (-1))) =
        (dt / (2 * dx)) * ∫ τ in (-1 : ℝ)..1,
          (dgBasisFun ℓ.val 1 * fT τ 1 - dgBasisFun ℓ.val (-1) * fT τ (-1)) by
      rw [intervalIntegral.integral_sub (hIc 1) (hIc (-1)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]; simp_rw [div_eq_mul_inv, mul_inv_rev]; ring,
      ← mul_sub, ← intervalIntegral.integral_sub hI_vol ((hIc 1).sub (hIc (-1))),
      show ∫ τ in (-1 : ℝ)..1, ((∫ ξ in (-1 : ℝ)..1,
          (dgBasisPoly ℓ.val).derivative.eval ξ * fT τ ξ) -
        (dgBasisFun ℓ.val 1 * fT τ 1 - dgBasisFun ℓ.val (-1) * fT τ (-1))) =
        -∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgBasisFun ℓ.val ξ * deriv (fun x ↦ fT τ x) ξ by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun τ _ ↦ by linarith [hibp_ξ τ],
      show (dt / (2 * dx)) * (-∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
          dgBasisFun ℓ.val ξ * deriv (fun x ↦ fT τ x) ξ) = (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          ∫ ξ in (-1 : ℝ)..1, dgBasisFun ℓ.val ξ * (-(dt / dx) * deriv (fun x ↦ fT τ x) ξ) by
        simp_rw [← intervalIntegral.integral_const_mul, mul_left_comm (dgBasisFun ℓ.val _),
          intervalIntegral.integral_const_mul, div_eq_mul_inv, mul_inv_rev]; ring]
    simp_rw [hdt_pde]; rw [stIntegral_swap _ hcont_dt]
    congr 1; refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).congr_deriv
        (hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv.symm)
      ((by simp_rw [fun τ ↦ (hasDerivAt_linearTaylor2_tau A dt dx Q τ ξ m).deriv]
           fun_prop : Continuous fun τ ↦
          deriv (fun t ↦ linearTaylor2Ansatz A dt dx Q t ξ m) τ).intervalIntegrable (-1) 1)
  have hQ_orth : (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      dgBasisFun ℓ.val ξ * linearTaylor2Ansatz A dt dx Q (-1) ξ m = Q ℓ m := by
    simp_rw [show ∀ ξ, dgBasisFun ℓ.val ξ * linearTaylor2Ansatz A dt dx Q (-1) ξ m =
        ∑ k : Fin 3, Q k m * (dgBasisFun ℓ.val ξ * dgBasisFun k.val ξ) from fun ξ ↦ by
      simp [linearTaylor2Ansatz_def, eval_dgBasisPoly, Finset.mul_sum]; ring_nf]
    rw [← sum_mul_intervalIntegral_eq Finset.univ (fun k : Fin 3 ↦ Q k m)
        (fun k ξ ↦ dgBasisFun ℓ.val ξ * dgBasisFun k.val ξ)
        (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1), Finset.mul_sum]
    simp_rw [mul_left_comm (1 / 2 : ℝ), integral_dgBasisFun_mul]
    rw [Finset.sum_eq_single ℓ (fun k _ hk ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hk.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]; simp
  have hIc2 : ∀ τ, IntervalIntegrable (fun ξ ↦ dgBasisFun ℓ.val ξ *
      linearTaylor2Ansatz A dt dx Q τ ξ m) volume (-1) 1 := fun τ ↦
    ((continuous_dgBasisFun ℓ.val).mul
      (hcont_t2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-1) 1
  change Q ℓ m + (dt / (2 * dx)) * (∑ a : Fin 3, ∑ b : Fin 3,
      glWeight 3 a * glWeight 3 b * (dgBasisPoly ℓ.val).derivative.eval (glNode 3 a) *
        fT (glNode 3 b) (glNode 3 a)) - (dt / dx) *
      (dgBasisFun ℓ.val 1 * ((1 / 2 : ℝ) * ∑ b : Fin 3, glWeight 3 b * fT (glNode 3 b) 1) -
      dgBasisFun ℓ.val (-1) * ((1 / 2 : ℝ) * ∑ b : Fin 3, glWeight 3 b * fT (glNode 3 b) (-1))) = _
  rw [hFbdy 1, hFbdy (-1), add_sub_assoc, hcorr_step]
  simp_rw [mul_sub]; rw [intervalIntegral.integral_sub (hIc2 1) (hIc2 (-1)), mul_sub, hQ_orth]; ring

end LinearPredictorCorrector

/-! ### 4. Explicit Correction Step, Cell-Average Reduction, and Conservation -/

section CorrectionStep

/-- Left interface predicted primitive state `W_L(τ) = Ψ(τ, 1)^T W_L` (`(4.24)`). -/
def lxwInterfaceLeft (M_O : ℕ) (WLeft : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ : ℝ) :
    Fin 5 → ℝ := fun m ↦ ∑ b, WLeft b m * dgSpaceTimeBasisFun M_O b τ 1

theorem lxwInterfaceLeft_def (M_O : ℕ) (WLeft : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ : ℝ) :
    lxwInterfaceLeft M_O WLeft τ = fun m ↦ ∑ b, WLeft b m * dgSpaceTimeBasisFun M_O b τ 1 := rfl

@[simp, grind =] theorem lxwInterfaceLeft_apply (M_O : ℕ)
    (WLeft : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ : ℝ) (m : Fin 5) :
    lxwInterfaceLeft M_O WLeft τ m = ∑ b, WLeft b m * dgSpaceTimeBasisFun M_O b τ 1 := rfl

/-- Right interface predicted primitive state `W_R(τ) = Ψ(τ, -1)^T W_R` (`(4.24)`). -/
def lxwInterfaceRight (M_O : ℕ) (WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ : ℝ) :
    Fin 5 → ℝ := fun m ↦ ∑ b, WRight b m * dgSpaceTimeBasisFun M_O b τ (-1)

theorem lxwInterfaceRight_def (M_O : ℕ) (WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (τ : ℝ) : lxwInterfaceRight M_O WRight τ =
      fun m ↦ ∑ b, WRight b m * dgSpaceTimeBasisFun M_O b τ (-1) := rfl

@[simp, grind =] theorem lxwInterfaceRight_apply (M_O : ℕ)
    (WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ : ℝ) (m : Fin 5) :
    lxwInterfaceRight M_O WRight τ m = ∑ b, WRight b m * dgSpaceTimeBasisFun M_O b τ (-1) := rfl

/-- Pointwise Rusanov interface numerical flux from primitive trace states (`(4.23)`). -/
def lxwInterfaceFlux (lam : ℝ) (αL αR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  rusanovFlux lam (primToCons αL) (primToCons αR)

theorem lxwInterfaceFlux_def (lam : ℝ) (αL αR : Fin 5 → ℝ) :
    lxwInterfaceFlux lam αL αR = rusanovFlux lam (primToCons αL) (primToCons αR) := rfl

@[simp, grind =] theorem lxwInterfaceFlux_apply (lam : ℝ) (αL αR : Fin 5 → ℝ) (j : Fin 5) :
    lxwInterfaceFlux lam αL αR j = rusanovFlux lam (primToCons αL) (primToCons αR) j := rfl

@[simp] theorem lxwInterfaceFlux_self (lam : ℝ) (α : Fin 5 → ℝ) :
    lxwInterfaceFlux lam α α = hyqmomFlux (primToCons α) := by
  ext j; simp [lxwInterfaceFlux_apply, rusanovFlux_apply]; ring

/-- Time-averaged Rusanov numerical flux across an interface (`(4.22)` in `numerics.tex:270-271`).
-/
def lxwTimeAvgFlux (M_O : ℕ) (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (WLeft WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • ∑ a : Fin M_O, glWeight M_O a •
    (let αL := lxwInterfaceLeft M_O WLeft (glNode M_O a)
     let αR := lxwInterfaceRight M_O WRight (glNode M_O a)
     lxwInterfaceFlux (lambdaSpeed (primToCons αL) (primToCons αR)) αL αR)

theorem lxwTimeAvgFlux_def (M_O : ℕ) (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (WLeft WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    lxwTimeAvgFlux M_O lambdaSpeed WLeft WRight = (1 / 2 : ℝ) • ∑ a : Fin M_O, glWeight M_O a •
      (let αL := lxwInterfaceLeft M_O WLeft (glNode M_O a)
       let αR := lxwInterfaceRight M_O WRight (glNode M_O a)
       lxwInterfaceFlux (lambdaSpeed (primToCons αL) (primToCons αR)) αL αR) := rfl

@[simp, grind =] theorem lxwTimeAvgFlux_apply (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (WLeft WRight : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (j : Fin 5) :
    lxwTimeAvgFlux M_O lambdaSpeed WLeft WRight j = (1 / 2 : ℝ) * ∑ a : Fin M_O, glWeight M_O a *
      lxwInterfaceFlux (lambdaSpeed (primToCons (lxwInterfaceLeft M_O WLeft (glNode M_O a)))
        (primToCons (lxwInterfaceRight M_O WRight (glNode M_O a))))
        (lxwInterfaceLeft M_O WLeft (glNode M_O a))
        (lxwInterfaceRight M_O WRight (glNode M_O a)) j := by
  simp [lxwTimeAvgFlux_def, Finset.sum_apply]

/-- Single-cell explicit LxW-DG correction update (`(4.21)` in `numerics.tex:255-260`). -/
def lxwCorrUpdate (M_O : ℕ) (dt dx : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) : Fin 5 → ℝ :=
  Q ℓ + (dt / (2 * dx)) • ∑ a : Fin M_O, ∑ b : Fin M_O,
    (glWeight M_O a * glWeight M_O b * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a)) •
      hyqmomFlux (primToCons fun m ↦ ∑ c, W c m *
        dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) -
    (dt / dx) • (dgBasisFun ℓ.val 1 • FRight - dgBasisFun ℓ.val (-1) • FLeft)

theorem lxwCorrUpdate_def (M_O : ℕ) (dt dx : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ) (ℓ : Fin M_O) :
    lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ = Q ℓ + (dt / (2 * dx)) • ∑ a : Fin M_O,
      ∑ b : Fin M_O, (glWeight M_O a * glWeight M_O b *
        (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a)) • hyqmomFlux (primToCons fun m ↦
        ∑ c, W c m * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) -
      (dt / dx) • (dgBasisFun ℓ.val 1 • FRight - dgBasisFun ℓ.val (-1) • FLeft) := rfl

@[simp, grind =] theorem lxwCorrUpdate_apply (M_O : ℕ) (dt dx : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) (m : Fin 5) :
    lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ m = Q ℓ m + (dt / (2 * dx)) * ∑ a : Fin M_O,
      ∑ b : Fin M_O, glWeight M_O a * glWeight M_O b *
        (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) * hyqmomFlux (primToCons fun m' ↦
        ∑ c, W c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) m -
      (dt / dx) * (dgBasisFun ℓ.val 1 * FRight m - dgBasisFun ℓ.val (-1) * FLeft m) := by
  simp [lxwCorrUpdate_def, Finset.sum_apply, mul_assoc]

/-- Periodic `M_elem`-cell explicit LxW-DG correction step. -/
def lxwCorrStep {M_elem : ℕ} [NeZero M_elem] (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (i : Fin M_elem) (ℓ : Fin M_O) : Fin 5 → ℝ :=
  lxwCorrUpdate M_O dt dx (Q i) (W i) (lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))
    (lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))) ℓ

theorem lxwCorrStep_def {M_elem : ℕ} [NeZero M_elem] (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (i : Fin M_elem) (ℓ : Fin M_O) :
    lxwCorrStep M_O lambdaSpeed dt dx Q W i ℓ = lxwCorrUpdate M_O dt dx (Q i) (W i)
      (lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))
      (lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))) ℓ := rfl

/-- **Cell-average reduction** (`ℓ = 0`): updates cell averages in conservative finite-volume
form `Q 0 - (dt / dx) • (FRight - FLeft)`. -/
theorem lxwCorrUpdate_cellAvg {M_O : ℕ} (hM : 0 < M_O) (dt dx : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (FLeft FRight : Fin 5 → ℝ) :
    lxwCorrUpdate M_O dt dx Q W FLeft FRight ⟨0, hM⟩ =
      Q ⟨0, hM⟩ - (dt / dx) • (FRight - FLeft) := by
  rw [lxwCorrUpdate_def]
  simp [Polynomial.derivative_of_natDegree_zero (natDegree_dgBasisPoly 0)]

/-- **Global conservation of cell averages** over any periodic mesh `[NeZero M_elem]`. -/
theorem sum_lxwCorrUpdate_cellAvg_eq {M_elem M_O : ℕ} [NeZero M_elem] (hM : 0 < M_O)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    (∑ i : Fin M_elem, lxwCorrUpdate M_O dt dx (Q i) (W i)
        (lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))
        (lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))) ⟨0, hM⟩) =
      ∑ i : Fin M_elem, Q i ⟨0, hM⟩ := by
  simp_rw [lxwCorrUpdate_cellAvg hM, Finset.sum_sub_distrib, ← Finset.smul_sum]
  let F : Fin M_elem → Fin 5 → ℝ := fun i ↦ lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))
  have hshift : (∑ i : Fin M_elem, lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i)) =
      ∑ i : Fin M_elem, F i :=
    (Finset.sum_congr rfl fun _ _ ↦ by simp [F]).trans (Equiv.sum_comp (Equiv.subRight 1) F)
  have htel : (∑ i : Fin M_elem, (F i - lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  change (∑ i : Fin M_elem, Q i ⟨0, hM⟩) - (dt / dx) • ∑ i : Fin M_elem,
    (F i - lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i)) = _
  rw [htel, smul_zero, sub_zero]

/-- **Steady-state preservation for constant realizable states** in a single cell. -/
theorem lxwCorrUpdate_const_preserved {M_O : ℕ} (hM : 0 < M_O)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    {q₀ : Fin 5 → ℝ} (hq₀ : IsRealizableCons q₀) (Q : Fin M_O → Fin 5 → ℝ) (ℓ : Fin M_O) :
    let W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
      fun b ↦ if b.val = 0 then consToPrim q₀ else 0
    let F : Fin 5 → ℝ := lxwTimeAvgFlux M_O lambdaSpeed W W
    lxwCorrUpdate M_O dt dx Q W F F ℓ = Q ℓ := by
  intro W F
  have hMP : 0 < M_O * (M_O + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  obtain ⟨hρ, hp, _⟩ := (isRealizableCons_iff q₀).mp hq₀
  have hprim : primToCons (consToPrim q₀) = q₀ := primToCons_consToPrim hρ.ne' hp.ne'
  have hWev : ∀ τ ξ : ℝ, (fun m ↦ ∑ c, W c m * dgSpaceTimeBasisFun M_O c τ ξ) =
      consToPrim q₀ := fun τ ξ ↦ by
    ext m; rw [Fintype.sum_eq_single ⟨0, hMP⟩ fun b hb ↦ by simp [W, Fin.val_ne_of_ne hb]]
    simp [W, dgSpaceTimeBasisFun_zero hM]
  have hF_eq : F = hyqmomFlux q₀ := by
    ext m
    have hL : ∀ τ, lxwInterfaceLeft M_O W τ = consToPrim q₀ := fun τ ↦ by
      ext m'; simpa [lxwInterfaceLeft_def] using congrFun (hWev τ 1) m'
    have hR : ∀ τ, lxwInterfaceRight M_O W τ = consToPrim q₀ := fun τ ↦ by
      ext m'; simpa [lxwInterfaceRight_def] using congrFun (hWev τ (-1)) m'
    dsimp only [F]; rw [lxwTimeAvgFlux_apply]
    simp_rw [hL, hR, lxwInterfaceFlux_self, hprim, ← Finset.sum_mul, sum_glWeight hM]; ring
  have hderiv_quad : ∑ a : Fin M_O,
      glWeight M_O a * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) =
      dgBasisFun ℓ.val 1 - dgBasisFun ℓ.val (-1) := by
    have hdeg : (dgBasisPoly ℓ.val).derivative.natDegree < 2 * M_O := by
      have := Polynomial.natDegree_derivative_le (p := dgBasisPoly ℓ.val)
      rw [natDegree_dgBasisPoly] at this; omega
    rw [← glQuad_exact M_O hdeg]
    simpa [eval_dgBasisPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1) (fun x _ ↦ (dgBasisPoly ℓ.val).hasDerivAt x)
      ((dgBasisPoly ℓ.val).derivative.continuous.intervalIntegrable (-1) 1)
  ext m; rw [lxwCorrUpdate_apply, hF_eq]; simp_rw [hWev, hprim]
  have hsum : (∑ a : Fin M_O, ∑ b : Fin M_O, glWeight M_O a * glWeight M_O b *
      (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) * hyqmomFlux q₀ m) =
      2 * (dgBasisFun ℓ.val 1 - dgBasisFun ℓ.val (-1)) * hyqmomFlux q₀ m := by
    simp_rw [show ∀ a b : Fin M_O, glWeight M_O a * glWeight M_O b *
        (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) * hyqmomFlux q₀ m =
      (glWeight M_O a * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a)) *
        (glWeight M_O b * hyqmomFlux q₀ m) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_glWeight hM, hderiv_quad]; ring
  rw [hsum, show (dt / (2 * dx)) * (2 * (dgBasisFun ℓ.val 1 - dgBasisFun ℓ.val (-1)) *
      hyqmomFlux q₀ m) = (dt / dx) * (dgBasisFun ℓ.val 1 * hyqmomFlux q₀ m -
      dgBasisFun ℓ.val (-1) * hyqmomFlux q₀ m) by
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm dx⁻¹ (2⁻¹ : ℝ)]; ring, add_sub_cancel_right]

/-- **End-to-end constant realizable steady-state preservation** on a periodic mesh. -/
theorem lxwScheme_const_preserved {M_elem M_O : ℕ} [NeZero M_elem] (hM : 0 < M_O)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    {q₀ : Fin 5 → ℝ} (hq₀ : IsRealizableCons q₀)
    {Q : Fin M_elem → Fin M_O → Fin 5 → ℝ} (hQ0 : ∀ i, Q i ⟨0, hM⟩ = q₀)
    (hQr : ∀ i, ∀ ℓ : Fin M_O, ℓ.val ≠ 0 → Q i ℓ = 0) :
    let A : Fin M_elem → Fin M_O → Fin 5 → ℝ := fun i ↦ initPrimProj M_O (Q i)
    let W : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
      fun _ b ↦ if b.val = 0 then consToPrim q₀ else 0
    (∀ i, lxwPicardStep M_O dt dx (A i) (W i) = W i) ∧
    (∀ i ℓ, lxwCorrStep M_O lambdaSpeed dt dx Q W i ℓ = Q i ℓ) := by
  intro A W
  have hA : ∀ i, A i = fun k ↦ if k.val = 0 then consToPrim q₀ else 0 := fun i ↦ by
    ext k m; exact congrFun (initPrimProj_const hM q₀ (hQ0 i) (hQr i) k) m
  exact ⟨fun i ↦ by rw [hA i]; exact lxwPicardStep_const hM dt dx (consToPrim q₀),
    fun i ℓ ↦ lxwCorrUpdate_const_preserved hM lambdaSpeed dt dx hq₀ (Q i) ℓ⟩

end CorrectionStep

end Papers.arxiv_2111_03709
