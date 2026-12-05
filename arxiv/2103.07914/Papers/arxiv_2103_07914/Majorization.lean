module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Shiwa Chen,
   Yijie Mao, Jianyun Zhang, "Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and
   Communications", arXiv:2103.07914 (v1), https://arxiv.org/abs/2103.07914, DOI:
   https://doi.org/10.1109/JSTSP.2021.3110312. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07914.AdmmWmmse
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Majorization-Minimization Radar Subproblem and Computational Complexity

This module formalizes Sections V-B and V-C of *Rate-Splitting Multiple Access for Multi-Antenna
Joint Radar and Communications* (`arXiv:2103.07914v1`), covering:

* Stream block selection matrices $\mathbf{D}_{\mathrm{p},k}$ ($k = 1, \dots, K+2$) and the
  reformulated ADMM $\mathbf{u}$-update problem over $\mathbf{p}_{\mathrm{u}} =
  \mathbf{D}_{\mathrm{p}}\mathbf{u}$.
* The Hermitian quadratic majorization lemma (Lemma 1): for $n \times n$ Hermitian matrices
  $\mathbf{L}, \mathbf{M}$ with $\mathbf{M} \succeq \mathbf{L}$ and any $\mathbf{x}, \mathbf{x}_0
  \in \mathbb{C}^n$,
  $$\mathbf{x}^H \mathbf{L} \mathbf{x} \le \mathbf{x}^H \mathbf{M} \mathbf{x} +
  2 \mathfrak{R}\{\mathbf{x}^H(\mathbf{L} - \mathbf{M})\mathbf{x}_0\} +
  \mathbf{x}_0^H(\mathbf{M} - \mathbf{L})\mathbf{x}_0,$$
  with equality at $\mathbf{x} = \mathbf{x}_0$.
* Reduction of the $\mathbf{u}$-update problem on the constant-power per-antenna manifold to the
  quartic objective $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}) =
  \lambda \sum_{m=1}^M \lvert a_m - \mathbf{p}_{\mathrm{u}}^H \mathbf{Z}_m
  \mathbf{p}_{\mathrm{u}} \rvert^2 - \rho \mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H
  \hat{\mathbf{d}}^t\}$.
* Exact spectral characterization of $\mathbf{Q}_m = \mathrm{vec}(\mathbf{Z}_m)
  \mathrm{vec}(\mathbf{Z}_m)^H$ ($\lambda_{\max}(\mathbf{Q}_m) = (K+2)N_{\mathrm{t}}^2$) and
  $\lambda_{\max}(\mathbf{Q}')$, together with the two-stage Majorization-Minimization (MM) upper
  bounds $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}) \le
  f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k) \le
  f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$ with exact tangency at
  $\mathbf{p}_{\mathrm{u}} = \mathbf{p}_{\mathrm{u}}^k$.
* Per-antenna sub-vector decomposition $\hat{\mathbf{p}}_j \in \mathbb{C}^{K+2}$ ($j = 1, \dots,
  N_{\mathrm{t}}$), Cauchy-Schwarz closed-form optimal update
  $\hat{\mathbf{p}}_j^* = \frac{\sqrt{P_{\mathrm{t}}/N_{\mathrm{t}}}}{\lVert \hat{\mathbf{k}}_j
  \rVert_2} \hat{\mathbf{k}}_j$, and the monotone MM descent guarantee
  $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^*) \le f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^k)$.
* Computational complexity expressions and asymptotic cubic order equivalence for the WMMSE, MM,
  and ADMM iterations with and without radar sequence.

## Main declarations

* `Papers.arxiv_2103_07914.quadratic_majorization_of_posSemidef`,
  `Papers.arxiv_2103_07914.quadratic_majorization_self`: Lemma 1 quadratic majorization inequality
  and tangency identity.
* `Papers.arxiv_2103_07914.beampatternRankOneMatrix`,
  `Papers.arxiv_2103_07914.beampatternRankOneMaxEig_eq_max_eigenvalue`,
  `Papers.arxiv_2103_07914.firstMajorizerMaxEig`,
  `Papers.arxiv_2103_07914.posSemidef_firstMajorizerMaxEig_sub`: exact spectral bounds
  $\lambda_{\max}(\mathbf{Q}_m) = (K+2)N_{\mathrm{t}}^2$ and $\lambda_{\max}(\mathbf{Q}')$.
* `Papers.arxiv_2103_07914.uUpdateQuarticObjective`,
  `Papers.arxiv_2103_07914.uUpdateFirstMajorizer`,
  `Papers.arxiv_2103_07914.uUpdateSecondMajorizer`: quartic objective $f_{\mathrm{u}}$ and
  two-stage MM majorizers $f_{\mathrm{u}}^1, f_{\mathrm{u}}^2$.
* `Papers.arxiv_2103_07914.uUpdateQuarticObjective_le_firstMajorizer`,
  `Papers.arxiv_2103_07914.uUpdateFirstMajorizer_le_secondMajorizer`,
  `Papers.arxiv_2103_07914.uUpdateFirstMajorizer_le_secondMajorizer_maxEig`,
  `Papers.arxiv_2103_07914.uUpdateSecondMajorizer_self`: MM majorization chain and tangency.
* `Papers.arxiv_2103_07914.antennaSubvec`, `Papers.arxiv_2103_07914.pVecOfAntennaSubvecs`,
  `Papers.arxiv_2103_07914.mmClosedFormAntennaSubvec`,
  `Papers.arxiv_2103_07914.mmClosedFormAntennaSubvec_le`,
  `Papers.arxiv_2103_07914.uUpdateQuarticObjective_mmStep_le`,
  `Papers.arxiv_2103_07914.uUpdateQuarticObjective_mmStep_le_maxEig`: per-antenna decomposition,
  Cauchy-Schwarz closed-form update, and monotone MM descent theorems.

## Source correspondence

* Section V-B (``, ``, Lemma 1 ``,
  ``, ``, ``, ``,
  ``, ``, Algorithm 3, `RS_Radcom.tex:815-1041`):
  `streamSelectionMatrix`, `quadratic_majorization_of_posSemidef`, `quadratic_majorization_self`,
  `beampatternBlockMatrix`, `beampatternBlockMatrix_eq_sum`, `beampatternRankOneMatrix`,
  `beampatternRankOneMaxEig_eq_max_eigenvalue`, `beampatternQuadForm`, `uUpdateQuarticObjective`,
  `quarticTermMajorizer`, `uUpdateFirstMajorizer`, `firstMajorizerMaxEig`,
  `uUpdateSecondMajorizer`, `uUpdateQuarticObjective_le_firstMajorizer`,
  `uUpdateFirstMajorizer_le_secondMajorizer`, `uUpdateFirstMajorizer_le_secondMajorizer_maxEig`,
  `uUpdateSecondMajorizer_self`, `antennaSubvec`, `pVecOfAntennaSubvecs`,
  `mmClosedFormAntennaSubvec`, `mmClosedFormAntennaSubvec_normSq`,
  `mmClosedFormAntennaSubvec_le`, `uUpdateQuarticObjective_mmStep_le`,
  `uUpdateQuarticObjective_mmStep_le_maxEig`.
* Section V-C (`RS_Radcom.tex:1043-1050`): `wmmseQcqpComplexityOrder`,
  `admmIterationComplexityOrder`, `admmNoRadarComplexityOrder`,
  `admmNoRadarComplexityOrder_le_admmIterationComplexityOrder`,
  `admmIterationComplexityOrder_le_wmmseQcqpComplexityOrder`,
  `wmmseQcqpComplexityOrder_le_three_mul_admmIterationComplexityOrder`.

## Formalization Notes

* In Section V-B (`` and ``, `RS_Radcom.tex:911, 916`), the per-antenna
  constraint sum in Eq. (31b) is written with upper index $K+1$ instead of $K+2$, and the
  linear coefficient vector $\hat{\mathbf{k}}'$ in line 916 is defined as
  $-2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k -
  \rho\hat{\mathbf{d}}^t$ without negating the second term $-\rho\hat{\mathbf{d}}^t$ when
  converting the minimization of $\mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H[2(\mathbf{Q}' -
  \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t]\}$ into
  maximization of $\mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{k}}'\}$ in Eq. (33).
  Using the negated coefficient vector
  $\hat{\mathbf{k}}_{\mathrm{neg}}' = -2(\mathbf{Q}' -
  \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k + \rho\hat{\mathbf{d}}^t$
  minimizes Eq. (31) and guarantees monotone MM descent
  (`uUpdateQuarticObjective_mmStep_le_maxEig`), whereas the unflipped $-\rho\hat{\mathbf{d}}^t$
  sign can strictly increase the linear majorizer (`mmDirection_sign_discrepancy_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2103_07914

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ### Cauchy-Schwarz inequalities and Hermitian inner-product helpers -/

section CauchySchwarz

variable {n : Type*} [Fintype n]

/-- Product of conjugate-symmetric sums $(\sum_i v_i^* u_i)(\sum_i u_i^* v_i)$ equals the squared
magnitude $\lvert \mathbf{u}^H \mathbf{v} \rvert^2$. -/
lemma hermitianInner_comm_mul_self (u v : n → ℂ) :
    (∑ i : n, star (v i) * u i) * (∑ i : n, star (u i) * v i) =
      (Complex.normSq (hermitianInner u v) : ℂ) := by
  change hermitianInner v u * hermitianInner u v = (Complex.normSq (hermitianInner u v) : ℂ)
  rw [← star_hermitianInner u v, mul_comm, Complex.star_def, Complex.mul_conj]

/-- Product $(\sum_i u_i^* v_i)(\sum_i v_i u_i^*)$ equals the squared magnitude
$\lvert \mathbf{u}^H \mathbf{v} \rvert^2$. -/
lemma hermitianInner_mul_comm_self (u v : n → ℂ) :
    (∑ i : n, star (u i) * v i) * (∑ i : n, u i * star (v i)) =
      (Complex.normSq (hermitianInner u v) : ℂ) := by
  have h : (∑ i : n, u i * star (v i)) = star (hermitianInner u v) := by
    rw [hermitianInner_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  rw [h, ← hermitianInner_apply, Complex.star_def, Complex.mul_conj]

/-- Product $(\sum_i u_i^* v_i)(\sum_i v_i^* u_i)$ equals the squared magnitude
$\lvert \mathbf{u}^H \mathbf{v} \rvert^2$. -/
lemma hermitianInner_mul_conj_self (u v : n → ℂ) :
    (∑ i : n, star (u i) * v i) * (∑ i : n, star (v i) * u i) =
      (Complex.normSq (hermitianInner u v) : ℂ) := by
  change hermitianInner u v * hermitianInner v u = (Complex.normSq (hermitianInner u v) : ℂ)
  rw [← star_hermitianInner u v, Complex.star_def, Complex.mul_conj]

/-- Complex Cauchy-Schwarz inequality in squared-norm form:
$\lvert \mathbf{u}^H \mathbf{v} \rvert^2 \le \lVert \mathbf{u} \rVert_2^2
\lVert \mathbf{v} \rVert_2^2$. -/
theorem normSq_hermitianInner_le_vecNormSq_mul (u v : n → ℂ) :
    Complex.normSq (hermitianInner u v) ≤ vecNormSq u * vecNormSq v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_pos : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm ((vecNormSq_eq_zero_iff v).not.mpr hv))
    let V : ℝ := vecNormSq v
    let c : ℂ := hermitianInner v u
    have hnonneg : 0 ≤ vecNormSq ((V : ℂ) • u - c • v) := vecNormSq_nonneg _
    have hexpand :
        vecNormSq ((V : ℂ) • u - c • v) =
          V * (vecNormSq u * V - Complex.normSq (hermitianInner u v)) := by
      have hterm (i : n) :
          Complex.normSq ((V : ℂ) * u i - c * v i) =
            V ^ 2 * Complex.normSq (u i) -
              2 * V * (c * (star (u i) * v i)).re +
              Complex.normSq c * Complex.normSq (v i) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have hsum :
          vecNormSq ((V : ℂ) • u - c • v) =
            V ^ 2 * vecNormSq u - 2 * V * (c * hermitianInner u v).re +
              Complex.normSq c * V := by
        simp only [vecNormSq_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hterm,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hermitianInner_apply]
        have hre :
            (∑ i : n, (c * (star (u i) * v i)).re) =
              (c * ∑ i : n, star (u i) * v i).re := by
          rw [Finset.mul_sum, Complex.re_sum]
        rw [hre]
        rfl
      have hc : c = star (hermitianInner u v) := (star_hermitianInner u v).symm
      have hcre : (c * hermitianInner u v).re = Complex.normSq (hermitianInner u v) := by
        rw [hc, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hcnorm : Complex.normSq c = Complex.normSq (hermitianInner u v) := by
        rw [hc, Complex.star_def, Complex.normSq_conj]
      rw [hsum, hcre, hcnorm]
      ring
    rw [hexpand] at hnonneg
    have hsub : 0 ≤ vecNormSq u * V - Complex.normSq (hermitianInner u v) :=
      nonneg_of_mul_nonneg_right hnonneg hv_pos
    linarith

/-- Real-part Cauchy-Schwarz inequality:
$\mathfrak{R}(\mathbf{u}^H \mathbf{v}) \le \lVert \mathbf{u} \rVert_2
\lVert \mathbf{v} \rVert_2$. -/
theorem re_hermitianInner_le_vecNorm_mul (u v : n → ℂ) :
    (hermitianInner u v).re ≤ vecNorm u * vecNorm v := by
  rw [vecNorm_def, vecNorm_def, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  refine Real.le_sqrt_of_sq_le ?_
  calc
    (hermitianInner u v).re ^ 2
      ≤ Complex.normSq (hermitianInner u v) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (hermitianInner u v).im]
    _ ≤ vecNormSq u * vecNormSq v := normSq_hermitianInner_le_vecNormSq_mul u v

end CauchySchwarz

/-! ### Section V-B: Stream selection matrices, Lemma 1, and two-stage MM majorization -/

section MajorizationMinimization

variable {N_t K M : ℕ}

/-- Block selection operator $\mathbf{D}_{\mathrm{p},k}\mathbf{p}_{\mathrm{u}}$ extracting the
$k$-th stream column ($k \in \{1, \dots, K+2\}$) from the vectorized precoder
$\mathbf{p}_{\mathrm{u}} \in \mathbb{C}^{(K+2)N_{\mathrm{t}}}$. -/
def selectStreamBlock (k : Fin (K + 2)) (p_u : Fin (K + 2) × Fin N_t → ℂ) : Fin N_t → ℂ :=
  fun n ↦ p_u (k, n)

/-- Explicit $N_{\mathrm{t}} \times (K+2)N_{\mathrm{t}}$ block selection matrix
$\mathbf{D}_{\mathrm{p},k}$ ($k = 1, \dots, K+2$). -/
def streamSelectionMatrix (N_t K : ℕ) (k : Fin (K + 2)) :
    Matrix (Fin N_t) (Fin (K + 2) × Fin N_t) ℂ :=
  Matrix.of fun n ij ↦ if ij = (k, n) then 1 else 0

@[simp]
lemma streamSelectionMatrix_mulVec (k : Fin (K + 2)) (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    streamSelectionMatrix N_t K k *ᵥ p_u = selectStreamBlock k p_u := by
  ext n
  simp [streamSelectionMatrix, mulVec, dotProduct, selectStreamBlock]

@[simp]
lemma streamSelectionMatrix_conjTranspose_mulVec (k : Fin (K + 2)) (x : Fin N_t → ℂ) :
    (streamSelectionMatrix N_t K k)ᴴ *ᵥ x =
      fun ij : Fin (K + 2) × Fin N_t ↦ if ij.1 = k then x ij.2 else 0 := by
  ext ⟨i, n⟩
  simp only [streamSelectionMatrix, mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply,
    Prod.mk.injEq]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik]

/-- Sum of outer products of the $K+2$ stream blocks equals the transmit covariance matrix of
$\mathrm{precoderOfPVec}(\mathbf{p}_{\mathrm{u}})$:
$\sum_{k=1}^{K+2} \mathbf{D}_{\mathrm{p},k}\mathbf{p}_{\mathrm{u}}\mathbf{p}_{\mathrm{u}}^H
\mathbf{D}_{\mathrm{p},k}^H = \mathbf{P}\mathbf{P}^H$. -/
theorem sum_outerProduct_selectStreamBlock (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    (∑ k : Fin (K + 2), outerProduct (selectStreamBlock k p_u)) =
      transmitCovariance (precoderOfPVec p_u) := by
  ext m n
  simp [transmitCovariance_def, Matrix.mul_apply, Matrix.sum_apply, selectStreamBlock,
    precoderOfPVec_apply]

/-- For a Hermitian matrix $\mathbf{H}$, the quadratic form $\mathbf{x}^H \mathbf{H} \mathbf{x}$ is
real (its imaginary part vanishes). -/
lemma hermitianInner_mulVec_im_eq_zero {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    (hermitianInner x (H *ᵥ x)).im = 0 := by
  have hconj : star (hermitianInner x (H *ᵥ x)) = hermitianInner x (H *ᵥ x) := by
    rw [star_hermitianInner, hermitianInner_def, star_mulVec, hH.eq, ← dotProduct_mulVec,
      ← hermitianInner_def]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Symmetry of the real part of a Hermitian bilinear form:
$\mathfrak{R}(\mathbf{y}^H \mathbf{H} \mathbf{x}) =
\mathfrak{R}(\mathbf{x}^H \mathbf{H} \mathbf{y})$. -/
lemma re_hermitianInner_mulVec_comm {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x y : n → ℂ) :
    (hermitianInner y (H *ᵥ x)).re = (hermitianInner x (H *ᵥ y)).re := by
  have h : star (hermitianInner x (H *ᵥ y)) = hermitianInner y (H *ᵥ x) := by
    rw [star_hermitianInner, hermitianInner_def, star_mulVec, hH.eq, ← dotProduct_mulVec,
      ← hermitianInner_def]
  rw [← h, Complex.star_def, Complex.conj_re]

/-- Lemma 1 (Quadratic majorization inequality for Hermitian matrices):
Let $\mathbf{L}, \mathbf{M}$ be $n \times n$ Hermitian matrices with $\mathbf{M} \succeq
\mathbf{L}$ (i.e. $\mathbf{M} - \mathbf{L}$ is positive semidefinite). For any $\mathbf{x},
\mathbf{x}_0 \in \mathbb{C}^n$,
$$\mathfrak{R}(\mathbf{x}^H \mathbf{L} \mathbf{x}) \le
\mathfrak{R}(\mathbf{x}^H \mathbf{M} \mathbf{x}) +
2 \mathfrak{R}\{\mathbf{x}^H (\mathbf{L} - \mathbf{M}) \mathbf{x}_0\} +
\mathfrak{R}\{\mathbf{x}_0^H (\mathbf{M} - \mathbf{L}) \mathbf{x}_0\}.$$ -/
theorem quadratic_majorization_of_posSemidef {n : Type*} [Fintype n]
    {L M : Matrix n n ℂ} (hML : (M - L).PosSemidef) (x x₀ : n → ℂ) :
    (hermitianInner x (L *ᵥ x)).re ≤
      (hermitianInner x (M *ᵥ x)).re +
        2 * (hermitianInner x ((L - M) *ᵥ x₀)).re +
        (hermitianInner x₀ ((M - L) *ᵥ x₀)).re := by
  have hnonneg : 0 ≤ (hermitianInner (x - x₀) ((M - L) *ᵥ (x - x₀))).re :=
    (Complex.nonneg_iff.mp (hML.dotProduct_mulVec_nonneg (x - x₀))).1
  have hHerm : (M - L).IsHermitian := hML.isHermitian
  have hsymm :
      (hermitianInner x₀ ((M - L) *ᵥ x)).re = (hermitianInner x ((M - L) *ᵥ x₀)).re :=
    re_hermitianInner_mulVec_comm hHerm x x₀
  have hneg :
      (hermitianInner x ((L - M) *ᵥ x₀)).re = -(hermitianInner x ((M - L) *ᵥ x₀)).re := by
    have hsub : L - M = -(M - L) := (neg_sub M L).symm
    rw [hsub, neg_mulVec, ← neg_one_smul ℂ ((M - L) *ᵥ x₀), hermitianInner_smul_right]
    simp
  have hexpand :
      (hermitianInner (x - x₀) ((M - L) *ᵥ (x - x₀))).re =
        (hermitianInner x (M *ᵥ x)).re - (hermitianInner x (L *ᵥ x)).re -
          2 * (hermitianInner x ((M - L) *ᵥ x₀)).re +
          (hermitianInner x₀ ((M - L) *ᵥ x₀)).re := by
    have h1 :
        hermitianInner (x - x₀) ((M - L) *ᵥ (x - x₀)) =
          hermitianInner x (M *ᵥ x) - hermitianInner x (L *ᵥ x) -
            hermitianInner x ((M - L) *ᵥ x₀) -
            hermitianInner x₀ ((M - L) *ᵥ x) +
            hermitianInner x₀ ((M - L) *ᵥ x₀) := by
      simp only [hermitianInner_def, star_sub, mulVec_sub, sub_mulVec, dotProduct_sub,
        sub_dotProduct]
      ring
    rw [h1]
    simp only [Complex.add_re, Complex.sub_re, hsymm]
    ring
  linarith

/-- Tangency identity for Lemma 1 at $\mathbf{x} = \mathbf{x}_0$: the quadratic majorizer coincides
with $\mathfrak{R}(\mathbf{x}_0^H \mathbf{L} \mathbf{x}_0)$ at the expansion point
$\mathbf{x}_0$. -/
@[simp]
theorem quadratic_majorization_self {n : Type*} [Fintype n]
    (L M : Matrix n n ℂ) (x₀ : n → ℂ) :
    (hermitianInner x₀ (M *ᵥ x₀)).re +
        2 * (hermitianInner x₀ ((L - M) *ᵥ x₀)).re +
        (hermitianInner x₀ ((M - L) *ᵥ x₀)).re =
      (hermitianInner x₀ (L *ᵥ x₀)).re := by
  have h :
      hermitianInner x₀ (M *ᵥ x₀) +
          2 * hermitianInner x₀ ((L - M) *ᵥ x₀) +
          hermitianInner x₀ ((M - L) *ᵥ x₀) =
        hermitianInner x₀ (L *ᵥ x₀) := by
    simp only [hermitianInner_def, sub_mulVec, dotProduct_sub]
    ring
  have hre := congrArg Complex.re h
  simpa using hre

/-- Block-diagonal radar steering matrix
$\mathbf{Z}_m = \sum_{k=1}^{K+2} \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)
\mathbf{a}^H(\theta_m) \mathbf{D}_{\mathrm{p},k}$. -/
noncomputable def beampatternBlockMatrix (Δ θ_m : ℝ) :
    Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ :=
  Matrix.of fun ij₁ ij₂ ↦
    if ij₁.1 = ij₂.1 then
      steeringVector N_t Δ θ_m ij₁.2 * star (steeringVector N_t Δ θ_m ij₂.2)
    else 0

theorem beampatternBlockMatrix_isHermitian (Δ θ_m : ℝ) :
    (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).IsHermitian := by
  ext ⟨i₁, n₁⟩ ⟨i₂, n₂⟩
  simp only [beampatternBlockMatrix, conjTranspose_apply, Matrix.of_apply]
  by_cases h : i₁ = i₂
  · subst h
    simp [mul_comm]
  · have h' : i₂ ≠ i₁ := Ne.symm h
    simp [h, h']

/-- Explicit block-sum representation matching `RS_Radcom.tex:841`:
$$\mathbf{Z}_m = \sum_{k=1}^{K+2} \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)
\mathbf{a}^H(\theta_m) \mathbf{D}_{\mathrm{p},k}.$$ -/
theorem beampatternBlockMatrix_eq_sum (Δ θ_m : ℝ) :
    beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m =
      ∑ k : Fin (K + 2),
        (streamSelectionMatrix N_t K k)ᴴ * outerProduct (steeringVector N_t Δ θ_m) *
          streamSelectionMatrix N_t K k := by
  ext ⟨i₁, n₁⟩ ⟨i₂, n₂⟩
  simp only [beampatternBlockMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, streamSelectionMatrix, outerProduct_apply]
  have hterm (k : Fin (K + 2)) :
      (∑ x : Fin N_t,
        (∑ y : Fin N_t,
          star (if (i₁, n₁) = (k, y) then (1 : ℂ) else 0) *
            (steeringVector N_t Δ θ_m y * star (steeringVector N_t Δ θ_m x))) *
        if (i₂, n₂) = (k, x) then (1 : ℂ) else 0) =
      if i₁ = k ∧ i₂ = k then
        steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)
      else 0 := by
    by_cases h1 : i₁ = k
    · by_cases h2 : i₂ = k
      · subst h1; subst h2
        simp only [true_and, ↓reduceIte, Prod.mk.injEq, and_true]
        simp only [eq_comm (a := n₁), eq_comm (a := n₂), apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hterm]
  by_cases h12 : i₁ = i₂
  · subst h12
    simp
  · simp only [h12, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i₁ = k
    · subst hk
      simp [Ne.symm h12]
    · simp [hk]

/-- Quadratic form $q_m(\mathbf{p}_{\mathrm{u}}) =
\mathfrak{R}(\mathbf{p}_{\mathrm{u}}^H \mathbf{Z}_m \mathbf{p}_{\mathrm{u}})$ representing the
transmit beampattern at angle $\theta_m$ in terms of $\mathbf{p}_{\mathrm{u}}$. -/
noncomputable def beampatternQuadForm (Δ θ_m : ℝ) (p_u : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  (hermitianInner p_u (beampatternBlockMatrix Δ θ_m *ᵥ p_u)).re

/-- The quadratic form $q_m(\mathbf{p}_{\mathrm{u}}) =
\mathbf{p}_{\mathrm{u}}^H \mathbf{Z}_m \mathbf{p}_{\mathrm{u}}$ equals the transmit beampattern
$\mathbf{a}^H(\theta_m)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta_m)$ of
$\mathbf{P} = \mathrm{precoderOfPVec}(\mathbf{p}_{\mathrm{u}})$. -/
theorem beampatternQuadForm_eq_transmitBeampattern (Δ θ_m : ℝ)
    (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    beampatternQuadForm Δ θ_m p_u =
      transmitBeampattern Δ θ_m (precoderOfPVec p_u) := by
  have hcomplex :
      hermitianInner p_u (beampatternBlockMatrix Δ θ_m *ᵥ p_u) =
        (transmitBeampattern Δ θ_m (precoderOfPVec p_u) : ℂ) := by
    simp only [hermitianInner_apply, beampatternBlockMatrix, mulVec, dotProduct, Matrix.of_apply,
      transmitBeampattern_def, precoderOfPVec_apply, Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ n₁ : Fin N_t, star (p_u (i, n₁)) *
          ∑ i₂ : Fin (K + 2), ∑ n₂ : Fin N_t,
            (if i = i₂ then
              steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)
            else 0) * p_u (i₂, n₂)
        = ∑ n₁ : Fin N_t, star (p_u (i, n₁)) *
            ∑ n₂ : Fin N_t,
              (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) *
                p_u (i, n₂) := by
          refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
          congr 1
          simp
      _ = (∑ n₁ : Fin N_t, star (p_u (i, n₁)) * steeringVector N_t Δ θ_m n₁) *
          (∑ n₂ : Fin N_t, star (steeringVector N_t Δ θ_m n₂) * p_u (i, n₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
      _ = (Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m)
            (fun n ↦ p_u (i, n))) : ℂ) := by
          rw [← hermitianInner_apply]
          exact hermitianInner_comm_mul_self (steeringVector N_t Δ θ_m) (fun n ↦ p_u (i, n))
  unfold beampatternQuadForm
  rw [hcomplex, Complex.ofReal_re]

lemma beampatternQuadForm_nonneg (Δ θ_m : ℝ) (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    0 ≤ beampatternQuadForm Δ θ_m p_u := by
  rw [beampatternQuadForm_eq_transmitBeampattern]
  exact transmitBeampattern_nonneg Δ θ_m _

/-- Upper bound $q_m(\mathbf{p}_{\mathrm{u}}) \le N_{\mathrm{t}} \lVert \mathbf{p}_{\mathrm{u}}
\rVert_2^2$ on the beampattern quadratic form. -/
theorem beampatternQuadForm_le_mul_vecNormSq (Δ θ_m : ℝ)
    (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    beampatternQuadForm Δ θ_m p_u ≤ (N_t : ℝ) * vecNormSq p_u := by
  rw [beampatternQuadForm_eq_transmitBeampattern]
  simp only [transmitBeampattern_def, precoderOfPVec_apply, vecNormSq_def, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := normSq_hermitianInner_le_vecNormSq_mul
    (steeringVector N_t Δ θ_m) (fun n ↦ p_u (i, n))
  rw [vecNormSq_steeringVector, vecNormSq_def] at hcs
  exact hcs

/-- The Frobenius squared norm $\lVert \mathrm{vec}(\mathbf{Z}_m) \rVert_2^2$ (which equals the
maximum eigenvalue $\lambda_{\max}(\mathbf{Q}_m)$ of the rank-one matrix
$\mathbf{Q}_m = \mathrm{vec}(\mathbf{Z}_m)\mathrm{vec}(\mathbf{Z}_m)^H$) is
$(K + 2) N_{\mathrm{t}}^2$. -/
def beampatternRankOneMaxEig (N_t K : ℕ) : ℝ :=
  ((K + 2 : ℕ) : ℝ) * (N_t : ℝ) ^ 2

@[simp]
theorem vecNormSq_beampatternBlockMatrix (Δ θ_m : ℝ) :
    vecNormSq (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).vec =
      beampatternRankOneMaxEig N_t K := by
  simp only [vecNormSq_def, Matrix.vec, beampatternBlockMatrix, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hinner (i₁ i₂ : Fin (K + 2)) (n₁ n₂ : Fin N_t) :
      Complex.normSq (if i₂ = i₁ then
        steeringVector N_t Δ θ_m n₂ * star (steeringVector N_t Δ θ_m n₁) else 0) =
        if i₂ = i₁ then 1 else 0 := by
    split_ifs
    · rw [map_mul, Complex.star_def, Complex.normSq_conj, normSq_steeringVector_apply,
        normSq_steeringVector_apply, mul_one]
    · simp
  simp_rw [hinner]
  simp [beampatternRankOneMaxEig, sq]

lemma beampatternRankOneMaxEig_nonneg (N_t K : ℕ) :
    0 ≤ beampatternRankOneMaxEig N_t K := by
  unfold beampatternRankOneMaxEig
  positivity

/-- For any Hermitian matrix $\mathbf{H}$ on a nonempty finite index type,
$\lambda_{\max}(\mathbf{H})\mathbf{I} - \mathbf{H} \succeq 0$. -/
private lemma hermitian_maxEig_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (((Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      H).PosSemidef := by
  set μ : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hdiag :
      ((μ : ℂ) • (1 : Matrix n n ℂ) - H) =
        U * Matrix.diagonal (fun i ↦ ((μ - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      have hs := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
    have hdiag_const : Matrix.diagonal (fun _ : n ↦ (μ : ℂ)) = (μ : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have h1 : (μ : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun _ : n ↦ (μ : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    calc
      (μ : ℂ) • (1 : Matrix n n ℂ) - H
        = U * Matrix.diagonal (fun _ : n ↦ (μ : ℂ)) * Uᴴ -
            U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
          rw [h1]
          exact congrArg _ hspec
      _ = U * Matrix.diagonal (fun i ↦ ((μ - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [Complex.ofReal_sub]
          · simp [hij]
  rw [hdiag]
  have hD : (Matrix.diagonal (fun i : n ↦ ((μ - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hle : hH.eigenvalues i ≤ μ := Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle)
  exact hD.mul_mul_conjTranspose_same U

/-- Rank-one Hermitian matrix
$\mathbf{Q}_m = \mathrm{vec}(\mathbf{Z}_m)\mathrm{vec}(\mathbf{Z}_m)^H$ from `RS_Radcom.tex:849`. -/
noncomputable def beampatternRankOneMatrix (Δ θ_m : ℝ) :
    Matrix ((Fin (K + 2) × Fin N_t) × (Fin (K + 2) × Fin N_t))
      ((Fin (K + 2) × Fin N_t) × (Fin (K + 2) × Fin N_t)) ℂ :=
  outerProduct (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).vec

theorem beampatternRankOneMatrix_isHermitian (Δ θ_m : ℝ) :
    (beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m).IsHermitian := by
  ext i j
  simp [beampatternRankOneMatrix, outerProduct_apply, mul_comm]

/-- Eigenvector identity $\mathbf{Q}_m \mathrm{vec}(\mathbf{Z}_m) =
(K + 2) N_{\mathrm{t}}^2 \mathrm{vec}(\mathbf{Z}_m)$. -/
theorem beampatternRankOneMatrix_mulVec_self (Δ θ_m : ℝ) :
    beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m *ᵥ
        (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).vec =
      (beampatternRankOneMaxEig N_t K : ℂ) •
        (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).vec := by
  ext i
  simp only [beampatternRankOneMatrix, mulVec, dotProduct, outerProduct_apply, Pi.smul_apply,
    smul_eq_mul]
  calc
    ∑ j, (beampatternBlockMatrix Δ θ_m).vec i * star ((beampatternBlockMatrix Δ θ_m).vec j) *
        (beampatternBlockMatrix Δ θ_m).vec j
      = (beampatternBlockMatrix Δ θ_m).vec i *
          hermitianInner (beampatternBlockMatrix Δ θ_m).vec (beampatternBlockMatrix Δ θ_m).vec := by
        rw [hermitianInner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (beampatternRankOneMaxEig N_t K : ℂ) * (beampatternBlockMatrix Δ θ_m).vec i := by
        rw [hermitianInner_self_eq_ofReal_vecNormSq, vecNormSq_beampatternBlockMatrix, mul_comm]

/-- Spectral dominance $(K + 2) N_{\mathrm{t}}^2 \mathbf{I} \succeq \mathbf{Q}_m$. -/
theorem posSemidef_beampatternRankOneMaxEig_sub (Δ θ_m : ℝ) :
    ((beampatternRankOneMaxEig N_t K : ℂ) • (1 : Matrix _ _ ℂ) -
      beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, beampatternRankOneMatrix,
      outerProduct_apply, conjTranspose_apply, smul_eq_mul, map_sub, map_mul, Complex.star_def,
      Complex.conj_ofReal]
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', mul_comm]
  · have hquad :
        star x ⬝ᵥ (((beampatternRankOneMaxEig N_t K : ℂ) • (1 : Matrix _ _ ℂ) -
            beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m) *ᵥ x) =
          ((beampatternRankOneMaxEig N_t K * vecNormSq x -
            Complex.normSq (hermitianInner (beampatternBlockMatrix Δ θ_m).vec x) : ℝ) : ℂ) := by
      have h1 :
          star x ⬝ᵥ (((beampatternRankOneMaxEig N_t K : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ x) =
            ((beampatternRankOneMaxEig N_t K * vecNormSq x : ℝ) : ℂ) := by
        rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hermitianInner_def,
          hermitianInner_self_eq_ofReal_vecNormSq, Complex.ofReal_mul]
      have h2 :
          star x ⬝ᵥ (beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m *ᵥ x) =
            (Complex.normSq (hermitianInner (beampatternBlockMatrix Δ θ_m).vec x) : ℂ) := by
        simp only [beampatternRankOneMatrix, mulVec, dotProduct, outerProduct_apply]
        calc
          ∑ i, star (x i) * ∑ j, (beampatternBlockMatrix Δ θ_m).vec i *
              star ((beampatternBlockMatrix Δ θ_m).vec j) * x j
            = (∑ i, star (x i) * (beampatternBlockMatrix Δ θ_m).vec i) *
                (∑ j, star ((beampatternBlockMatrix Δ θ_m).vec j) * x j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (Complex.normSq (hermitianInner (beampatternBlockMatrix Δ θ_m).vec x) : ℂ) :=
              hermitianInner_comm_mul_self (beampatternBlockMatrix Δ θ_m).vec x
      rw [sub_mulVec, dotProduct_sub, h1, h2, Complex.ofReal_sub]
    rw [hquad]
    have hcs := normSq_hermitianInner_le_vecNormSq_mul (beampatternBlockMatrix (N_t := N_t)
      (K := K) Δ θ_m).vec x
    rw [vecNormSq_beampatternBlockMatrix] at hcs
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hcs)

/-- Exact maximum eigenvalue identity $\lambda_{\max}(\mathbf{Q}_m) = (K + 2) N_{\mathrm{t}}^2$
for $N_{\mathrm{t}} > 0$ (`RS_Radcom.tex:849, 873-874`, Eq. (26)). -/
theorem beampatternRankOneMaxEig_eq_max_eigenvalue [NeZero N_t] (Δ θ_m : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (beampatternRankOneMatrix_isHermitian (N_t := N_t) (K := K) Δ θ_m).eigenvalues =
      beampatternRankOneMaxEig N_t K := by
  set hQ := beampatternRankOneMatrix_isHermitian (N_t := N_t) (K := K) Δ θ_m
  set μ := Finset.univ.sup' Finset.univ_nonempty hQ.eigenvalues
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    let v := ⇑(hQ.eigenvectorBasis i)
    have hv_norm : vecNormSq v = 1 := by
      have h := hQ.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hQ.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [v, vecNormSq_def, Complex.normSq_eq_norm_sq] using hsq
    have hpsd := posSemidef_beampatternRankOneMaxEig_sub (N_t := N_t) (K := K) Δ θ_m
    have hnonneg : 0 ≤ (star v ⬝ᵥ (((beampatternRankOneMaxEig N_t K : ℂ) • (1 : Matrix _ _ ℂ) -
        beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    have h1 : (star v ⬝ᵥ (((beampatternRankOneMaxEig N_t K : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v)).re =
        beampatternRankOneMaxEig N_t K := by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hermitianInner_def,
        hermitianInner_self_eq_ofReal_vecNormSq, hv_norm]
      simp
    have h2 : (star v ⬝ᵥ (beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m *ᵥ v)).re =
        hQ.eigenvalues i := by
      simpa [v] using (hQ.eigenvalues_eq i).symm
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2] at hnonneg
    linarith
  · have hpsd := hermitian_maxEig_sub_posSemidef hQ
    let z := (beampatternBlockMatrix (N_t := N_t) (K := K) Δ θ_m).vec
    have hnonneg : 0 ≤ (star z ⬝ᵥ (((μ : ℂ) • (1 : Matrix _ _ ℂ) -
        beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m) *ᵥ z)).re :=
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg z)).1
    have hz_pos : 0 < beampatternRankOneMaxEig N_t K := by
      unfold beampatternRankOneMaxEig
      have hNt : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N_t))
      positivity
    have heval :
        (star z ⬝ᵥ (((μ : ℂ) • (1 : Matrix _ _ ℂ) -
          beampatternRankOneMatrix (N_t := N_t) (K := K) Δ θ_m) *ᵥ z)).re =
          (μ - beampatternRankOneMaxEig N_t K) * beampatternRankOneMaxEig N_t K := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        beampatternRankOneMatrix_mulVec_self, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← hermitianInner_def, hermitianInner_self_eq_ofReal_vecNormSq,
        vecNormSq_beampatternBlockMatrix]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      ring
    rw [heval] at hnonneg
    have hsub := nonneg_of_mul_nonneg_left hnonneg hz_pos
    linarith

/-- Equivalent quartic objective function $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}})$ for the ADMM
$\mathbf{u}$-update subproblem:
$$f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}) =
\lambda \sum_{m=1}^M \left\lvert P_{\mathrm{d}}(\theta_m) -
\mathbf{p}_{\mathrm{u}}^H \mathbf{Z}_m \mathbf{p}_{\mathrm{u}} \right\rvert^2 -
\rho \mathfrak{R}\left\{\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{d}}^t\right\}.$$ -/
noncomputable def uUpdateQuarticObjective (lam ρ : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ) (p_u : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  lam * (∑ m : Fin M, (P_d m - beampatternQuadForm Δ (θ m) p_u) ^ 2) -
    ρ * (hermitianInner p_u d_hat).re

/-- On the constant-norm feasible manifold $\lVert \mathbf{p}_{\mathrm{u}} \rVert_2^2 =
P_{\mathrm{t}}$, the ADMM $\mathbf{u}$-update objective `admmUUpdateObjective` differs from
`uUpdateQuarticObjective` by the constant $\frac{\rho}{2}(\lVert \hat{\mathbf{d}}^t \rVert_2^2 +
P_{\mathrm{t}})$, where $\hat{\mathbf{d}}^t = \mathbf{D}_{\mathrm{p}}\mathbf{v}^{t+1} +
\mathbf{d}^t$. -/
theorem admmUUpdateObjective_eq_uUpdateQuarticObjective_add_const
    (lam ρ P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (v_next : AdmmVar N_t K) (d_t : Fin (K + 2) × Fin N_t → ℂ)
    {u : AdmmVar N_t K} (hnorm : vecNormSq (selectPVec u) = P_t) :
    admmUUpdateObjective lam ρ Δ θ P_d v_next d_t u =
      uUpdateQuarticObjective lam ρ Δ θ P_d (selectPVec v_next + d_t) (selectPVec u) +
        (ρ / 2) * (vecNormSq (selectPVec v_next + d_t) + P_t) := by
  unfold uUpdateQuarticObjective
  rw [admmUUpdateObjective_def, admmRadarObjective_def, beampatternMse_def]
  simp_rw [← beampatternQuadForm_eq_transmitBeampattern]
  set p_u := selectPVec u
  set d_hat := selectPVec v_next + d_t
  have hpu : u.pVec = p_u := rfl
  rw [hpu]
  have hshift : selectPVec v_next - p_u + d_t = d_hat - p_u := by
    simp only [d_hat]
    abel
  have hnorm_sub :
      vecNormSq (d_hat - p_u) =
        vecNormSq d_hat + vecNormSq p_u - 2 * (hermitianInner p_u d_hat).re := by
    have hpt (ij : Fin (K + 2) × Fin N_t) :
        Complex.normSq (d_hat ij - p_u ij) =
          Complex.normSq (d_hat ij) + Complex.normSq (p_u ij) -
            2 * (star (p_u ij) * d_hat ij).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp only [vecNormSq_def, Pi.sub_apply, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hermitianInner_apply]
    have hre :
        (∑ ij : Fin (K + 2) × Fin N_t, 2 * (star (p_u ij) * d_hat ij).re) =
          2 * (∑ ij : Fin (K + 2) × Fin N_t, star (p_u ij) * d_hat ij).re := by
      rw [← Finset.mul_sum, Complex.re_sum]
    rw [hre]
  rw [hshift, hnorm_sub, hnorm]
  ring

/-- First-stage quadratic majorizer for $q_m(\mathbf{p}_{\mathrm{u}})^2$ at iterate
$\mathbf{p}_{\mathrm{u}}^k$:
$$2 \lambda_{\max}(\mathbf{Q}_m) P_{\mathrm{t}}^2 - q_m(\mathbf{p}_{\mathrm{u}}^k)^2 +
2 \mathfrak{R}\left\{q_m(\mathbf{p}_{\mathrm{u}}^k) q_m(\mathbf{p}_{\mathrm{u}}) -
\lambda_{\max}(\mathbf{Q}_m)
(\mathbf{p}_{\mathrm{u}}^H \mathbf{p}_{\mathrm{u}}^k (\mathbf{p}_{\mathrm{u}}^k)^H
\mathbf{p}_{\mathrm{u}})\right\}.$$ -/
noncomputable def quarticTermMajorizer (P_t : ℝ) (Δ θ_m : ℝ)
    (p_u p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  2 * beampatternRankOneMaxEig N_t K * P_t ^ 2 -
    beampatternQuadForm Δ θ_m p_uk ^ 2 +
    2 * (beampatternQuadForm Δ θ_m p_uk * beampatternQuadForm Δ θ_m p_u -
      beampatternRankOneMaxEig N_t K * Complex.normSq (hermitianInner p_u p_uk))

/-- Proof of the first-stage MM inequality (Eq. (26)): for all
$\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k$ satisfying
$\lVert \mathbf{p}_{\mathrm{u}} \rVert_2^2 = \lVert \mathbf{p}_{\mathrm{u}}^k \rVert_2^2 =
P_{\mathrm{t}}$,
$q_m(\mathbf{p}_{\mathrm{u}})^2 \le \mathrm{quarticTermMajorizer}(P_{\mathrm{t}}, \Delta, \theta_m,
\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$. -/
theorem beampatternQuadForm_sq_le_quarticTermMajorizer {P_t : ℝ} (Δ θ_m : ℝ)
    {p_u p_uk : Fin (K + 2) × Fin N_t → ℂ}
    (hp : vecNormSq p_u = P_t) (hpk : vecNormSq p_uk = P_t) :
    beampatternQuadForm Δ θ_m p_u ^ 2 ≤ quarticTermMajorizer P_t Δ θ_m p_u p_uk := by
  let R_p : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ := outerProduct p_u
  let R_pk : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ := outerProduct p_uk
  let Z : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ :=
    beampatternBlockMatrix Δ θ_m
  have hdiff_nonneg :
      (beampatternQuadForm Δ θ_m p_u - beampatternQuadForm Δ θ_m p_uk) ^ 2 ≤
        beampatternRankOneMaxEig N_t K *
          (2 * P_t ^ 2 - 2 * Complex.normSq (hermitianInner p_u p_uk)) := by
    have hZ_inner (x : Fin (K + 2) × Fin N_t → ℂ) :
        hermitianInner Z.vec (outerProduct x).vec = (beampatternQuadForm Δ θ_m x : ℂ) := by
      have hHerm := beampatternBlockMatrix_isHermitian (N_t := N_t) (K := K) Δ θ_m
      have hreal :
          hermitianInner x (Z *ᵥ x) = (beampatternQuadForm Δ θ_m x : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using hermitianInner_mulVec_im_eq_zero hHerm x
      rw [← hreal]
      rw [hermitianInner_apply, hermitianInner_apply,
        Fintype.sum_prod_type (α₁ := Fin (K + 2) × Fin N_t) (α₂ := Fin (K + 2) × Fin N_t)]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      simp only [Matrix.vec, outerProduct_apply, mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      change (Zᴴ i₁ i₂) * (x i₂ * star (x i₁)) = star (x i₁) * (Z i₁ i₂ * x i₂)
      rw [hHerm.eq]
      ring
    have hdiff_inner :
        hermitianInner Z.vec (R_p.vec - R_pk.vec) =
          ((beampatternQuadForm Δ θ_m p_u - beampatternQuadForm Δ θ_m p_uk : ℝ) : ℂ) := by
      rw [hermitianInner_def, dotProduct_sub, ← hermitianInner_def, ← hermitianInner_def,
        hZ_inner p_u, hZ_inner p_uk, Complex.ofReal_sub]
    have hcs := normSq_hermitianInner_le_vecNormSq_mul Z.vec (R_p.vec - R_pk.vec)
    rw [hdiff_inner, Complex.normSq_ofReal, vecNormSq_beampatternBlockMatrix] at hcs
    have hvec_norm :
        vecNormSq (R_p.vec - R_pk.vec) =
          2 * P_t ^ 2 - 2 * Complex.normSq (hermitianInner p_u p_uk) := by
      have hterm (ij : (Fin (K + 2) × Fin N_t) × (Fin (K + 2) × Fin N_t)) :
          Complex.normSq (R_p.vec ij - R_pk.vec ij) =
            Complex.normSq (p_u ij.2) * Complex.normSq (p_u ij.1) +
              Complex.normSq (p_uk ij.2) * Complex.normSq (p_uk ij.1) -
              2 * ((star (p_u ij.2) * p_uk ij.2) * (p_u ij.1 * star (p_uk ij.1))).re := by
        simp only [Matrix.vec, R_p, R_pk, outerProduct_apply, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [vecNormSq_def,
        Fintype.sum_prod_type (α₁ := Fin (K + 2) × Fin N_t) (α₂ := Fin (K + 2) × Fin N_t)]
      simp only [Pi.sub_apply, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum1 (x : Fin (K + 2) × Fin N_t → ℂ) :
          (∑ i₁ : Fin (K + 2) × Fin N_t, ∑ i₂ : Fin (K + 2) × Fin N_t,
            Complex.normSq (x i₂) * Complex.normSq (x i₁)) =
            (vecNormSq x) ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, vecNormSq_def, sq]
      have hsum2 :
          (∑ i₁ : Fin (K + 2) × Fin N_t, ∑ i₂ : Fin (K + 2) × Fin N_t,
            2 * ((star (p_u i₂) * p_uk i₂) * (p_u i₁ * star (p_uk i₁))).re) =
            2 * Complex.normSq (hermitianInner p_u p_uk) := by
        simp_rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hermitianInner_mul_comm_self, Complex.ofReal_re]
      rw [hsum1 p_u, hsum1 p_uk, hsum2, hp, hpk]
      ring
    rw [hvec_norm] at hcs
    linarith [sq (beampatternQuadForm Δ θ_m p_u - beampatternQuadForm Δ θ_m p_uk)]
  unfold quarticTermMajorizer
  linarith

@[simp]
theorem quarticTermMajorizer_self {P_t : ℝ} (Δ θ_m : ℝ)
    {p_uk : Fin (K + 2) × Fin N_t → ℂ} (hpk : vecNormSq p_uk = P_t) :
    quarticTermMajorizer P_t Δ θ_m p_uk p_uk = beampatternQuadForm Δ θ_m p_uk ^ 2 := by
  unfold quarticTermMajorizer
  rw [hermitianInner_self_eq_ofReal_vecNormSq, hpk, Complex.normSq_ofReal]
  ring

/-- Constant term $C_{\mathrm{u}}$ of the first-stage MM surrogate
$f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$:
$$C_{\mathrm{u}} = \lambda \sum_{m=1}^M \left[2 \lambda_{\max}(\mathbf{Q}_m) P_{\mathrm{t}}^2 -
q_m(\mathbf{p}_{\mathrm{u}}^k)^2 + a_m^2\right].$$ -/
noncomputable def firstMajorizerConst (lam P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  lam * ∑ m : Fin M,
    (2 * beampatternRankOneMaxEig N_t K * P_t ^ 2 -
      beampatternQuadForm Δ (θ m) p_uk ^ 2 + P_d m ^ 2)

/-- Hermitian matrix $\mathbf{Q}'$ of the first-stage MM surrogate
$f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$:
$$\mathbf{Q}' = \lambda \sum_{m=1}^M \left[2\left(q_m(\mathbf{p}_{\mathrm{u}}^k) - a_m\right)
\mathbf{Z}_m - 2 \lambda_{\max}(\mathbf{Q}_m) \mathbf{p}_{\mathrm{u}}^k
(\mathbf{p}_{\mathrm{u}}^k)^H\right].$$ -/
noncomputable def firstMajorizerMatrix (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ :=
  (lam : ℂ) • ∑ m : Fin M,
    (((2 * (beampatternQuadForm Δ (θ m) p_uk - P_d m) : ℝ) : ℂ) •
        beampatternBlockMatrix Δ (θ m) -
      ((2 * beampatternRankOneMaxEig N_t K : ℝ) : ℂ) • outerProduct p_uk)

theorem firstMajorizerMatrix_isHermitian (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    (firstMajorizerMatrix lam Δ θ P_d p_uk).IsHermitian := by
  ext ⟨i₁, n₁⟩ ⟨i₂, n₂⟩
  simp only [firstMajorizerMatrix, conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, beampatternBlockMatrix, outerProduct_apply, Matrix.of_apply,
    smul_eq_mul, Complex.star_def, map_mul, map_sum, map_sub, Complex.conj_ofReal]
  refine congrArg ((lam : ℂ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  by_cases h : i₁ = i₂
  · subst h
    simp [mul_comm]
  · have h' : i₂ ≠ i₁ := Ne.symm h
    simp [h, h', mul_comm]

/-- Quadratic form evaluation of $\mathbf{p}_{\mathrm{u}}^H \mathbf{Q}' \mathbf{p}_{\mathrm{u}}$. -/
theorem re_hermitianInner_firstMajorizerMatrix (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (p_u p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    (hermitianInner p_u (firstMajorizerMatrix lam Δ θ P_d p_uk *ᵥ p_u)).re =
      lam * ∑ m : Fin M,
        (2 * (beampatternQuadForm Δ (θ m) p_uk - P_d m) * beampatternQuadForm Δ (θ m) p_u -
          2 * beampatternRankOneMaxEig N_t K *
            Complex.normSq (hermitianInner p_u p_uk)) := by
  have houter :
      (hermitianInner p_u (outerProduct p_uk *ᵥ p_u)).re =
        Complex.normSq (hermitianInner p_u p_uk) := by
    have h1 :
        hermitianInner p_u (outerProduct p_uk *ᵥ p_u) =
          (Complex.normSq (hermitianInner p_u p_uk) : ℂ) := by
      simp only [hermitianInner_apply, mulVec, dotProduct, outerProduct_apply]
      calc
        ∑ i₁ : Fin (K + 2) × Fin N_t,
            star (p_u i₁) * ∑ i₂ : Fin (K + 2) × Fin N_t, p_uk i₁ * star (p_uk i₂) * p_u i₂
          = (∑ i₁ : Fin (K + 2) × Fin N_t, star (p_u i₁) * p_uk i₁) *
              (∑ i₂ : Fin (K + 2) × Fin N_t, star (p_uk i₂) * p_u i₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
        _ = (Complex.normSq (hermitianInner p_u p_uk) : ℂ) :=
            hermitianInner_mul_conj_self p_u p_uk
    rw [h1, Complex.ofReal_re]
  unfold firstMajorizerMatrix
  simp only [smul_mulVec, hermitianInner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [sum_mulVec, hermitianInner_def, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hermitianInner_def, sub_mulVec, smul_mulVec, smul_mulVec,
    hermitianInner_def, dotProduct_sub, ← hermitianInner_def, ← hermitianInner_def,
    hermitianInner_smul_right, hermitianInner_smul_right]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, houter, beampatternQuadForm]

/-- First-stage MM majorization function (Eq. (27)):
$$f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k) =
C_{\mathrm{u}} + \mathfrak{R}(\mathbf{p}_{\mathrm{u}}^H \mathbf{Q}' \mathbf{p}_{\mathrm{u}}) -
\rho \mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{d}}^t\}.$$ -/
noncomputable def uUpdateFirstMajorizer (lam ρ P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    (p_u p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  firstMajorizerConst lam P_t Δ θ P_d p_uk +
    (hermitianInner p_u (firstMajorizerMatrix lam Δ θ P_d p_uk *ᵥ p_u)).re -
    ρ * (hermitianInner p_u d_hat).re

/-- First-stage MM majorization theorem (Eq. (27)): for $\lambda \ge 0$ and
$\lVert \mathbf{p}_{\mathrm{u}} \rVert_2^2 = \lVert \mathbf{p}_{\mathrm{u}}^k \rVert_2^2 =
P_{\mathrm{t}}$,
$f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}) \le
f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$. -/
theorem uUpdateQuarticObjective_le_firstMajorizer {lam : ℝ} (hlam : 0 ≤ lam) (ρ P_t : ℝ)
    (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_u p_uk : Fin (K + 2) × Fin N_t → ℂ}
    (hp : vecNormSq p_u = P_t) (hpk : vecNormSq p_uk = P_t) :
    uUpdateQuarticObjective lam ρ Δ θ P_d d_hat p_u ≤
      uUpdateFirstMajorizer lam ρ P_t Δ θ P_d d_hat p_u p_uk := by
  unfold uUpdateQuarticObjective uUpdateFirstMajorizer firstMajorizerConst
  rw [re_hermitianInner_firstMajorizerMatrix, ← mul_add, ← Finset.sum_add_distrib]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hlam) _
  have h1 := beampatternQuadForm_sq_le_quarticTermMajorizer Δ (θ m) hp hpk
  unfold quarticTermMajorizer at h1
  linarith

@[simp]
theorem uUpdateFirstMajorizer_self (lam ρ P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_uk : Fin (K + 2) × Fin N_t → ℂ} (hpk : vecNormSq p_uk = P_t) :
    uUpdateFirstMajorizer lam ρ P_t Δ θ P_d d_hat p_uk p_uk =
      uUpdateQuarticObjective lam ρ Δ θ P_d d_hat p_uk := by
  unfold uUpdateFirstMajorizer uUpdateQuarticObjective firstMajorizerConst
  rw [re_hermitianInner_firstMajorizerMatrix, ← mul_add, ← Finset.sum_add_distrib,
    hermitianInner_self_eq_ofReal_vecNormSq, hpk, Complex.normSq_ofReal]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Constant term $C_{\mathrm{u}}'$ of the second-stage linear MM surrogate
$f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$:
$$C_{\mathrm{u}}' = C_{\mathrm{u}} + \lambda_{\max}(\mathbf{Q}') P_{\mathrm{t}} +
(\mathbf{p}_{\mathrm{u}}^k)^H(\lambda_{\max}(\mathbf{Q}')\mathbf{I} -
\mathbf{Q}')\mathbf{p}_{\mathrm{u}}^k.$$ -/
noncomputable def secondMajorizerConst (lam ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  firstMajorizerConst lam P_t Δ θ P_d p_uk +
    ρ_eig * P_t +
    (hermitianInner p_uk
      ((((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) -
        firstMajorizerMatrix lam Δ θ P_d p_uk) *ᵥ p_uk)).re

/-- Second-stage linear MM majorization function:
$$f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k) =
C_{\mathrm{u}}' + \mathfrak{R}\left\{\mathbf{p}_{\mathrm{u}}^H\left[
2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k -
\rho\hat{\mathbf{d}}^t\right]\right\}.$$ -/
noncomputable def uUpdateSecondMajorizer (lam ρ ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    (p_u p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  secondMajorizerConst lam ρ_eig P_t Δ θ P_d p_uk +
    (hermitianInner p_u
      ((2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
          (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ p_uk) -
        (ρ : ℂ) • d_hat)).re

/-- Second-stage MM majorization theorem: whenever $\lambda_{\max}\mathbf{I} \succeq \mathbf{Q}'$
and $\lVert \mathbf{p}_{\mathrm{u}} \rVert_2^2 = P_{\mathrm{t}}$,
$f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k) \le
f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$. -/
theorem uUpdateFirstMajorizer_le_secondMajorizer (lam ρ ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_u p_uk : Fin (K + 2) × Fin N_t → ℂ}
    (hQ : (((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) -
      firstMajorizerMatrix lam Δ θ P_d p_uk).PosSemidef)
    (hp : vecNormSq p_u = P_t) :
    uUpdateFirstMajorizer lam ρ P_t Δ θ P_d d_hat p_u p_uk ≤
      uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat p_u p_uk := by
  have hquad := quadratic_majorization_of_posSemidef hQ p_u p_uk
  have hId :
      (hermitianInner p_u
        (((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
          p_u)).re = ρ_eig * P_t := by
    rw [smul_mulVec, one_mulVec, hermitianInner_smul_right,
      hermitianInner_self_eq_ofReal_vecNormSq, hp]
    simp
  have hlin :
      (hermitianInner p_u
        ((2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
            (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
            p_uk) - (ρ : ℂ) • d_hat)).re =
        2 * (hermitianInner p_u
          ((firstMajorizerMatrix lam Δ θ P_d p_uk -
            (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
            p_uk)).re - ρ * (hermitianInner p_u d_hat).re := by
    rw [hermitianInner_def, dotProduct_sub, ← hermitianInner_def, ← hermitianInner_def,
      hermitianInner_smul_right, hermitianInner_smul_right]
    simp
  unfold uUpdateFirstMajorizer uUpdateSecondMajorizer secondMajorizerConst
  rw [hId] at hquad
  rw [hlin]
  linarith

@[simp]
theorem uUpdateSecondMajorizer_self (lam ρ ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_uk : Fin (K + 2) × Fin N_t → ℂ} (hpk : vecNormSq p_uk = P_t) :
    uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk p_uk =
      uUpdateFirstMajorizer lam ρ P_t Δ θ P_d d_hat p_uk p_uk := by
  have hself := quadratic_majorization_self
    (firstMajorizerMatrix lam Δ θ P_d p_uk)
    ((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ))
    p_uk
  have hId :
      (hermitianInner p_uk
        (((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
          p_uk)).re = ρ_eig * P_t := by
    rw [smul_mulVec, one_mulVec, hermitianInner_smul_right,
      hermitianInner_self_eq_ofReal_vecNormSq, hpk]
    simp
  have hlin :
      (hermitianInner p_uk
        ((2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
            (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
            p_uk) - (ρ : ℂ) • d_hat)).re =
        2 * (hermitianInner p_uk
          ((firstMajorizerMatrix lam Δ θ P_d p_uk -
            (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
            p_uk)).re - ρ * (hermitianInner p_uk d_hat).re := by
    rw [hermitianInner_def, dotProduct_sub, ← hermitianInner_def, ← hermitianInner_def,
      hermitianInner_smul_right, hermitianInner_smul_right]
    simp
  unfold uUpdateSecondMajorizer uUpdateFirstMajorizer secondMajorizerConst
  rw [hId] at hself
  rw [hlin]
  linarith

/-! ### Per-antenna decomposition, Cauchy-Schwarz closed-form update, and MM descent -/

/-- Extracts the $j$-th antenna sub-vector
$\hat{\mathbf{p}}_j = [[p_{\mathrm{u}}]_j, [p_{\mathrm{u}}]_{N_{\mathrm{t}}+j}, \dots,
[p_{\mathrm{u}}]_{(K+1)N_{\mathrm{t}}+j}]^T \in \mathbb{C}^{K+2}$ ($j \in \{1, \dots,
N_{\mathrm{t}}\}$) from $\mathbf{p}_{\mathrm{u}}$. -/
def antennaSubvec (p_u : Fin (K + 2) × Fin N_t → ℂ) (j : Fin N_t) : Fin (K + 2) → ℂ :=
  fun i ↦ p_u (i, j)

/-- Reconstructs $\mathbf{p}_{\mathrm{u}} \in \mathbb{C}^{(K+2)N_{\mathrm{t}}}$ from its
$N_{\mathrm{t}}$ antenna sub-vectors $\hat{\mathbf{p}}_j \in \mathbb{C}^{K+2}$. -/
def pVecOfAntennaSubvecs (p_hat : Fin N_t → Fin (K + 2) → ℂ) : Fin (K + 2) × Fin N_t → ℂ :=
  fun ij ↦ p_hat ij.2 ij.1

@[simp]
lemma antennaSubvec_pVecOfAntennaSubvecs (p_hat : Fin N_t → Fin (K + 2) → ℂ) (j : Fin N_t) :
    antennaSubvec (pVecOfAntennaSubvecs p_hat) j = p_hat j := rfl

@[simp]
lemma pVecOfAntennaSubvecs_antennaSubvec (p_u : Fin (K + 2) × Fin N_t → ℂ) :
    pVecOfAntennaSubvecs (antennaSubvec p_u) = p_u := rfl

/-- The squared norm $\lVert \hat{\mathbf{p}}_j \rVert_2^2$ of the $j$-th antenna sub-vector equals
the $j$-th antenna's average transmit power $\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_j$. -/
@[simp]
theorem vecNormSq_antennaSubvec (p_u : Fin (K + 2) × Fin N_t → ℂ) (j : Fin N_t) :
    vecNormSq (antennaSubvec p_u j) = antennaTransmitPower (precoderOfPVec p_u) j := rfl

/-- Antenna-wise decomposition of the Hermitian inner product:
$\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{k}}' = \sum_{j=1}^{N_{\mathrm{t}}}
\hat{\mathbf{p}}_j^H \hat{\mathbf{k}}_j$. -/
theorem hermitianInner_eq_sum_antennaSubvec (p_u k_prime : Fin (K + 2) × Fin N_t → ℂ) :
    hermitianInner p_u k_prime =
      ∑ j : Fin N_t, hermitianInner (antennaSubvec p_u j) (antennaSubvec k_prime j) := by
  simp only [hermitianInner_apply, antennaSubvec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Closed-form optimal antenna sub-vector (Eq. (33)):
$$\hat{\mathbf{p}}_j^* =
\frac{\sqrt{P_{\mathrm{t}} / N_{\mathrm{t}}}}{\lVert \hat{\mathbf{k}}_j \rVert_2}
\hat{\mathbf{k}}_j.$$ -/
noncomputable def mmClosedFormAntennaSubvec (P_t : ℝ) (k_j : Fin (K + 2) → ℂ) :
    Fin (K + 2) → ℂ :=
  ((Real.sqrt (P_t / (N_t : ℝ)) / vecNorm k_j : ℝ) : ℂ) • k_j

/-- When $\hat{\mathbf{k}}_j \ne 0$ and $P_{\mathrm{t}} \ge 0$, the closed-form solution
$\hat{\mathbf{p}}_j^*$ satisfies the per-antenna power constraint
$\lVert \hat{\mathbf{p}}_j^* \rVert_2^2 = P_{\mathrm{t}} / N_{\mathrm{t}}$. -/
theorem mmClosedFormAntennaSubvec_normSq {P_t : ℝ} (hPt : 0 ≤ P_t)
    {k_j : Fin (K + 2) → ℂ} (hk : k_j ≠ 0) :
    vecNormSq (mmClosedFormAntennaSubvec (N_t := N_t) P_t k_j) = P_t / (N_t : ℝ) := by
  have hnorm_ne : vecNorm k_j ≠ 0 := (vecNorm_eq_zero_iff k_j).not.mpr hk
  have hdiv_nonneg : 0 ≤ P_t / (N_t : ℝ) := div_nonneg hPt (Nat.cast_nonneg N_t)
  simp only [mmClosedFormAntennaSubvec, vecNormSq_def, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum]
  change (Real.sqrt (P_t / (N_t : ℝ)) / vecNorm k_j) *
      (Real.sqrt (P_t / (N_t : ℝ)) / vecNorm k_j) * vecNormSq k_j = P_t / (N_t : ℝ)
  have hsq : vecNormSq k_j = vecNorm k_j ^ 2 := (vecNorm_sq k_j).symm
  have hsqrt : Real.sqrt (P_t / (N_t : ℝ)) * Real.sqrt (P_t / (N_t : ℝ)) = P_t / (N_t : ℝ) :=
    Real.mul_self_sqrt hdiv_nonneg
  rw [hsq]
  field_simp [hnorm_ne]
  linarith

/-- Evaluating $\mathfrak{R}\{(\hat{\mathbf{p}}_j^*)^H \hat{\mathbf{k}}_j\}$ at the closed-form
solution yields $\sqrt{P_{\mathrm{t}} / N_{\mathrm{t}}} \lVert \hat{\mathbf{k}}_j \rVert_2$. -/
theorem re_hermitianInner_mmClosedFormAntennaSubvec (P_t : ℝ)
    {k_j : Fin (K + 2) → ℂ} (hk : k_j ≠ 0) :
    (hermitianInner (mmClosedFormAntennaSubvec (N_t := N_t) P_t k_j) k_j).re =
      Real.sqrt (P_t / (N_t : ℝ)) * vecNorm k_j := by
  have hnorm_ne : vecNorm k_j ≠ 0 := (vecNorm_eq_zero_iff k_j).not.mpr hk
  unfold mmClosedFormAntennaSubvec
  rw [hermitianInner_smul_left, hermitianInner_self_eq_ofReal_vecNormSq]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq : vecNormSq k_j = vecNorm k_j ^ 2 := (vecNorm_sq k_j).symm
  rw [hsq]
  field_simp [hnorm_ne]

/-- Cauchy-Schwarz optimality of the closed-form antenna update (Eq. (33)): for every
antenna vector $\hat{\mathbf{p}}_j \in \mathbb{C}^{K+2}$ satisfying
$\lVert \hat{\mathbf{p}}_j \rVert_2^2 = P_{\mathrm{t}} / N_{\mathrm{t}}$ (with
$\hat{\mathbf{k}}_j \ne 0$),
$$\mathfrak{R}\{\hat{\mathbf{p}}_j^H \hat{\mathbf{k}}_j\} \le
\sqrt{\frac{P_{\mathrm{t}}}{N_{\mathrm{t}}}} \lVert \hat{\mathbf{k}}_j \rVert_2 =
\mathfrak{R}\{(\hat{\mathbf{p}}_j^*)^H \hat{\mathbf{k}}_j\}.$$ -/
theorem mmClosedFormAntennaSubvec_le {P_t : ℝ}
    {p_j k_j : Fin (K + 2) → ℂ} (hp : vecNormSq p_j = P_t / (N_t : ℝ)) (hk : k_j ≠ 0) :
    (hermitianInner p_j k_j).re ≤
      (hermitianInner (mmClosedFormAntennaSubvec (N_t := N_t) P_t k_j) k_j).re := by
  rw [re_hermitianInner_mmClosedFormAntennaSubvec P_t hk]
  have hcs := re_hermitianInner_le_vecNorm_mul p_j k_j
  rw [vecNorm_def] at hcs
  rwa [hp] at hcs

/-- Repaired negative linear direction vector for the MM subproblem Eq. (31):
$$\hat{\mathbf{k}}_{\mathrm{neg}}' =
-2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k +
\rho\hat{\mathbf{d}}^t.$$ -/
noncomputable def mmNegLinearDirection (lam ρ ρ_eig : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ) (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    Fin (K + 2) × Fin N_t → ℂ :=
  -((2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
      (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ p_uk) -
    (ρ : ℂ) • d_hat)

/-- Full MM update $\mathbf{p}_{\mathrm{u}}^*$ reconstructed from the per-antenna closed-form
solutions $\hat{\mathbf{p}}_j^*$ along `mmNegLinearDirection`. -/
noncomputable def mmUpdatedPVec (lam ρ ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ) (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    Fin (K + 2) × Fin N_t → ℂ :=
  pVecOfAntennaSubvecs fun j ↦
    mmClosedFormAntennaSubvec (N_t := N_t) P_t
      (antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j)

@[simp]
lemma antennaSubvec_mmUpdatedPVec (lam ρ ρ_eig P_t : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (d_hat p_uk : Fin (K + 2) × Fin N_t → ℂ) (j : Fin N_t) :
    antennaSubvec (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) j =
      mmClosedFormAntennaSubvec (N_t := N_t) P_t
        (antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j) :=
  rfl

/-- Monotone descent theorem for the MM $\mathbf{u}$-update step: if $\mathbf{p}_{\mathrm{u}}^k$
satisfies the uniform per-antenna power constraint (`IsPerAntennaPowerFeasible`), $\lambda \ge 0$,
$P_{\mathrm{t}} \ge 0$, $\lambda_{\max}\mathbf{I} \succeq \mathbf{Q}'$, and each antenna direction
$\hat{\mathbf{k}}_j$ is nonzero, then the closed-form MM update $\mathbf{p}_{\mathrm{u}}^*$ also
satisfies the uniform per-antenna power constraint and achieves monotone descent on the quartic
objective:
$$f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^*) \le
f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}^*, \mathbf{p}_{\mathrm{u}}^k) \le
f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}^*, \mathbf{p}_{\mathrm{u}}^k) \le
f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}^k, \mathbf{p}_{\mathrm{u}}^k) =
f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^k).$$ -/
theorem uUpdateQuarticObjective_mmStep_le [NeZero N_t] {lam : ℝ} (hlam : 0 ≤ lam) (ρ ρ_eig : ℝ)
    {P_t : ℝ} (hPt : 0 ≤ P_t) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_uk : Fin (K + 2) × Fin N_t → ℂ}
    (hpk_pow : IsPerAntennaPowerFeasible P_t (precoderOfPVec p_uk))
    (hQ : (((ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) -
      firstMajorizerMatrix lam Δ θ P_d p_uk).PosSemidef)
    (hk_ne : ∀ j : Fin N_t,
      antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j ≠ 0) :
    IsPerAntennaPowerFeasible P_t
        (precoderOfPVec (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk)) ∧
      uUpdateQuarticObjective lam ρ Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) ≤
        uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) p_uk ∧
      uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) p_uk ≤
        uUpdateQuarticObjective lam ρ Δ θ P_d d_hat p_uk := by
  have hp_star_pow :
      IsPerAntennaPowerFeasible P_t
        (precoderOfPVec (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk)) := by
    intro j
    rw [← vecNormSq_antennaSubvec, antennaSubvec_mmUpdatedPVec]
    exact mmClosedFormAntennaSubvec_normSq hPt (hk_ne j)
  have hnorm_uk : vecNormSq p_uk = P_t := by
    rw [vecNormSq_pVec_eq_totalTransmitPower]
    exact totalTransmitPower_eq_of_isPerAntennaPowerFeasible hpk_pow
  have hnorm_star : vecNormSq (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) = P_t := by
    rw [vecNormSq_pVec_eq_totalTransmitPower]
    exact totalTransmitPower_eq_of_isPerAntennaPowerFeasible hp_star_pow
  refine ⟨hp_star_pow, ?_, ?_⟩
  · exact (uUpdateQuarticObjective_le_firstMajorizer hlam ρ P_t Δ θ P_d d_hat
      hnorm_star hnorm_uk).trans
      (uUpdateFirstMajorizer_le_secondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat hQ hnorm_star)
  · rw [← uUpdateFirstMajorizer_self lam ρ P_t Δ θ P_d d_hat hnorm_uk,
      ← uUpdateSecondMajorizer_self lam ρ ρ_eig P_t Δ θ P_d d_hat hnorm_uk]
    unfold uUpdateSecondMajorizer
    have hneg_inner (p : Fin (K + 2) × Fin N_t → ℂ) :
        (hermitianInner p
          ((2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
              (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ
              p_uk) - (ρ : ℂ) • d_hat)).re =
          -∑ j : Fin N_t,
            (hermitianInner (antennaSubvec p j)
              (antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j)).re := by
      rw [← Complex.re_sum, ← hermitianInner_eq_sum_antennaSubvec]
      unfold mmNegLinearDirection
      rw [hermitianInner_def, hermitianInner_def, dotProduct_neg, Complex.neg_re, neg_neg]
    rw [hneg_inner (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk), hneg_inner p_uk]
    have hsum_le :
        (∑ j : Fin N_t,
          (hermitianInner (antennaSubvec p_uk j)
            (antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j)).re) ≤
        (∑ j : Fin N_t,
          (hermitianInner
            (antennaSubvec (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) j)
            (antennaSubvec (mmNegLinearDirection lam ρ ρ_eig Δ θ P_d d_hat p_uk) j)).re) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [antennaSubvec_mmUpdatedPVec]
      exact mmClosedFormAntennaSubvec_le (hpk_pow j) (hk_ne j)
    linarith

/-- Largest eigenvalue $\lambda_{\max}(\mathbf{Q}')$ of the Hermitian first-stage MM matrix
$\mathbf{Q}'$ (`RS_Radcom.tex:892`). -/
noncomputable def firstMajorizerMaxEig [NeZero N_t] (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (p_uk : Fin (K + 2) × Fin N_t → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (firstMajorizerMatrix_isHermitian lam Δ θ P_d p_uk).eigenvalues

/-- Exact spectral dominance $\lambda_{\max}(\mathbf{Q}')\mathbf{I} - \mathbf{Q}' \succeq 0$
for the Hermitian matrix $\mathbf{Q}'$. -/
theorem posSemidef_firstMajorizerMaxEig_sub [NeZero N_t] (lam : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    (((firstMajorizerMaxEig lam Δ θ P_d p_uk : ℝ) : ℂ) •
        (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ) -
      firstMajorizerMatrix lam Δ θ P_d p_uk).PosSemidef :=
  hermitian_maxEig_sub_posSemidef (firstMajorizerMatrix_isHermitian lam Δ θ P_d p_uk)

/-- Second-stage MM majorization instantiated at $\lambda_{\max}(\mathbf{Q}')$ (Eqs. (28)–(30),
`RS_Radcom.tex:889–906`), discharging the spectral-dominance condition automatically. -/
theorem uUpdateFirstMajorizer_le_secondMajorizer_maxEig [NeZero N_t] (lam ρ P_t : ℝ) (Δ : ℝ)
    (θ : Fin M → ℝ) (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    {p_u p_uk : Fin (K + 2) × Fin N_t → ℂ} (hp : vecNormSq p_u = P_t) :
    uUpdateFirstMajorizer lam ρ P_t Δ θ P_d d_hat p_u p_uk ≤
      uUpdateSecondMajorizer lam ρ (firstMajorizerMaxEig lam Δ θ P_d p_uk) P_t Δ θ P_d d_hat
        p_u p_uk :=
  uUpdateFirstMajorizer_le_secondMajorizer lam ρ (firstMajorizerMaxEig lam Δ θ P_d p_uk) P_t
    Δ θ P_d d_hat (posSemidef_firstMajorizerMaxEig_sub lam Δ θ P_d p_uk) hp

/-- Monotone MM descent theorem instantiated at the exact largest eigenvalue
$\lambda_{\max}(\mathbf{Q}')$ (`firstMajorizerMaxEig`), requiring no external spectral-bound
assumption. -/
theorem uUpdateQuarticObjective_mmStep_le_maxEig [NeZero N_t] {lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ)
    {P_t : ℝ} (hPt : 0 ≤ P_t) (Δ : ℝ) (θ : Fin M → ℝ) (P_d : Fin M → ℝ)
    (d_hat : Fin (K + 2) × Fin N_t → ℂ) {p_uk : Fin (K + 2) × Fin N_t → ℂ}
    (hpk_pow : IsPerAntennaPowerFeasible P_t (precoderOfPVec p_uk))
    (hk_ne : ∀ j : Fin N_t,
      antennaSubvec (mmNegLinearDirection lam ρ (firstMajorizerMaxEig lam Δ θ P_d p_uk)
        Δ θ P_d d_hat p_uk) j ≠ 0) :
    let ρ_eig := firstMajorizerMaxEig lam Δ θ P_d p_uk
    IsPerAntennaPowerFeasible P_t
        (precoderOfPVec (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk)) ∧
      uUpdateQuarticObjective lam ρ Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) ≤
        uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) p_uk ∧
      uUpdateSecondMajorizer lam ρ ρ_eig P_t Δ θ P_d d_hat
          (mmUpdatedPVec lam ρ ρ_eig P_t Δ θ P_d d_hat p_uk) p_uk ≤
        uUpdateQuarticObjective lam ρ Δ θ P_d d_hat p_uk :=
  uUpdateQuarticObjective_mmStep_le hlam ρ (firstMajorizerMaxEig lam Δ θ P_d p_uk) hPt Δ θ P_d
    d_hat hpk_pow (posSemidef_firstMajorizerMaxEig_sub lam Δ θ P_d p_uk) hk_ne

/-- Non-degenerate joint-hypothesis witness for `uUpdateQuarticObjective_mmStep_le_maxEig` on an
$N_{\mathrm{t}} = 2$, $K = 2$, $M = 1$, $P_{\mathrm{t}} = 2$ system with $\lambda = 1/2 \in (0, 1)$
and $\rho = 1 > 0$. -/
theorem exists_nondegenerate_mmStep_hypotheses :
    ∃ (d_hat p_uk : Fin (2 + 2) × Fin 2 → ℂ),
      IsPerAntennaPowerFeasible 2 (precoderOfPVec p_uk) ∧
      ∀ j : Fin 2,
        antennaSubvec
          (mmNegLinearDirection (M := 1) (1 / 2) 1
            (firstMajorizerMaxEig (M := 1) (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4) p_uk)
            (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4) d_hat p_uk) j ≠ 0 := by
  let p_uk : Fin (2 + 2) × Fin 2 → ℂ := fun ij ↦ if ij.1 = 0 then 1 else 0
  let ρ_eig := firstMajorizerMaxEig (M := 1) (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4) p_uk
  let d_hat : Fin (2 + 2) × Fin 2 → ℂ :=
    (2 : ℂ) • ((firstMajorizerMatrix (M := 1) (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4) p_uk -
      (ρ_eig : ℂ) • (1 : Matrix (Fin (2 + 2) × Fin 2) (Fin (2 + 2) × Fin 2) ℂ)) *ᵥ p_uk) + p_uk
  refine ⟨d_hat, p_uk, fun n ↦ ?_, fun j hzero ↦ ?_⟩
  · rw [← vecNormSq_antennaSubvec]
    simp [vecNormSq_def, antennaSubvec, p_uk]
  · have hdir :
        mmNegLinearDirection (M := 1) (1 / 2) 1 ρ_eig (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4)
          d_hat p_uk = p_uk := by
      unfold mmNegLinearDirection
      simp [d_hat]
    have h1 := congrFun hzero 0
    rw [show firstMajorizerMaxEig (M := 1) (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 4) p_uk = ρ_eig
      from rfl, hdir] at h1
    simp [antennaSubvec, p_uk] at h1

/-- The literal direction vector $\hat{\mathbf{k}}' = -2(\mathbf{Q}' -
\lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t$ printed
in `RS_Radcom.tex:916`. -/
noncomputable def literalMmLinearDirection (lam ρ ρ_eig : ℝ) (Δ : ℝ) (θ : Fin M → ℝ)
    (P_d : Fin M → ℝ) (d_hat : Fin (K + 2) × Fin N_t → ℂ)
    (p_uk : Fin (K + 2) × Fin N_t → ℂ) :
    Fin (K + 2) × Fin N_t → ℂ :=
  -(2 : ℂ) • ((firstMajorizerMatrix lam Δ θ P_d p_uk -
      (ρ_eig : ℂ) • (1 : Matrix (Fin (K + 2) × Fin N_t) (Fin (K + 2) × Fin N_t) ℂ)) *ᵥ p_uk) -
    (ρ : ℂ) • d_hat

/-- Counterexample demonstrating the sign discrepancy in `RS_Radcom.tex:916` on a multi-antenna
multi-user system ($N_{\mathrm{t}} = 2, K = 2, P_{\mathrm{t}} = 2$): when $\lambda = 0 \in [0, 1]$,
$\rho = 1$, and $\hat{\mathbf{d}}^t = \mathbf{p}_{\mathrm{u}}^k$ with
$\lambda_{\max}(\mathbf{Q}') = 0$, the closed-form update Eq. (33) along
`literalMmLinearDirection` moves to $-\mathbf{p}_{\mathrm{u}}^k$ and strictly increases the linear
majorizer `uUpdateSecondMajorizer` instead of minimizing it. -/
theorem mmDirection_sign_discrepancy_counterexample :
    ∃ (p_uk : Fin (2 + 2) × Fin 2 → ℂ),
      let ρ_eig := firstMajorizerMaxEig (M := 1) 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk
      IsPerAntennaPowerFeasible 2 (precoderOfPVec p_uk) ∧
      (∀ j : Fin 2,
        antennaSubvec
          (literalMmLinearDirection (M := 1) 0 1 ρ_eig (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk p_uk)
          j ≠ 0) ∧
      uUpdateSecondMajorizer (M := 1) 0 1 ρ_eig 2 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
          p_uk p_uk p_uk <
        uUpdateSecondMajorizer (M := 1) 0 1 ρ_eig 2 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk
          (pVecOfAntennaSubvecs fun j ↦
            mmClosedFormAntennaSubvec (N_t := 2) 2
              (antennaSubvec
                (literalMmLinearDirection (M := 1) 0 1 ρ_eig (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
                  p_uk p_uk) j))
          p_uk := by
  let p_uk : Fin (2 + 2) × Fin 2 → ℂ := fun ij ↦ if ij.1 = 0 then 1 else 0
  have hQ0 : firstMajorizerMatrix (M := 1) 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk = 0 := by
    unfold firstMajorizerMatrix
    simp
  have hEig0 : firstMajorizerMaxEig (M := 1) 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk = 0 := by
    unfold firstMajorizerMaxEig
    have heig : (firstMajorizerMatrix_isHermitian (M := 1) 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        p_uk).eigenvalues = 0 :=
      (firstMajorizerMatrix_isHermitian (M := 1) 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        p_uk).eigenvalues_eq_zero_iff.mpr hQ0
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact (congrFun heig i).le
    · exact (congrFun heig (0, 0)).ge.trans (Finset.le_sup' _ (Finset.mem_univ (0, 0)))
  have hdir :
      literalMmLinearDirection (M := 1) 0 1 0 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) p_uk p_uk =
        -p_uk := by
    unfold literalMmLinearDirection
    rw [hQ0]
    simp
  have hpow : IsPerAntennaPowerFeasible 2 (precoderOfPVec p_uk) := by
    intro n
    rw [← vecNormSq_antennaSubvec]
    simp [vecNormSq_def, antennaSubvec, p_uk]
  have hnorm_uk : vecNormSq p_uk = 2 := by
    rw [vecNormSq_pVec_eq_totalTransmitPower]
    exact totalTransmitPower_eq_of_isPerAntennaPowerFeasible hpow
  have hnorm_ant (j : Fin 2) : vecNorm (antennaSubvec (-p_uk) j) = 1 := by
    have hsq : vecNormSq (antennaSubvec (-p_uk) j) = 1 := by
      have h1 : vecNormSq (antennaSubvec (-p_uk) j) = vecNormSq (antennaSubvec p_uk j) := by
        simp [vecNormSq_def, antennaSubvec]
      rw [h1, vecNormSq_antennaSubvec]
      have hj := hpow j
      norm_num at hj
      exact hj
    simp [vecNorm_def, hsq]
  refine ⟨p_uk, hpow, ?_, ?_⟩
  · intro j
    rw [hEig0, hdir]
    intro hzero
    have h1 := congrFun hzero 0
    simp [antennaSubvec, p_uk] at h1
  · rw [hEig0, hdir]
    have hclosed :
        (pVecOfAntennaSubvecs fun j : Fin 2 ↦
          mmClosedFormAntennaSubvec (N_t := 2) 2 (antennaSubvec (-p_uk) j)) = -p_uk := by
      ext ⟨i, j⟩
      simp [pVecOfAntennaSubvecs, mmClosedFormAntennaSubvec, hnorm_ant j, antennaSubvec]
    rw [hclosed]
    unfold uUpdateSecondMajorizer
    rw [hQ0]
    have hvec :
        (2 : ℂ) • (((0 : Matrix (Fin (2 + 2) × Fin 2) (Fin (2 + 2) × Fin 2) ℂ) -
            ((0 : ℝ) : ℂ) • 1) *ᵥ p_uk) - ((1 : ℝ) : ℂ) • p_uk = -p_uk := by simp
    have hinner_pos :
        (hermitianInner p_uk
          ((2 : ℂ) • (((0 : Matrix (Fin (2 + 2) × Fin 2) (Fin (2 + 2) × Fin 2) ℂ) -
              ((0 : ℝ) : ℂ) • 1) *ᵥ p_uk) - ((1 : ℝ) : ℂ) • p_uk)).re = -2 := by
      rw [hvec, hermitianInner_def, dotProduct_neg, ← hermitianInner_def,
        hermitianInner_self_eq_ofReal_vecNormSq, hnorm_uk]
      simp
    have hinner_neg :
        (hermitianInner (-p_uk)
          ((2 : ℂ) • (((0 : Matrix (Fin (2 + 2) × Fin 2) (Fin (2 + 2) × Fin 2) ℂ) -
              ((0 : ℝ) : ℂ) • 1) *ᵥ p_uk) - ((1 : ℝ) : ℂ) • p_uk)).re = 2 := by
      rw [hvec, hermitianInner_def, star_neg, neg_dotProduct, dotProduct_neg, neg_neg,
        ← hermitianInner_def, hermitianInner_self_eq_ofReal_vecNormSq, hnorm_uk]
      simp
    linarith

/-! ### Section V-C: Computational complexity expressions -/

/-- Dominant per-iteration cubic complexity order $((K + 2) N_{\mathrm{t}})^3$ of the WMMSE-AO
QCQP interior-point step, the MM eigenvalue computation, and each ADMM iteration with radar
sequence enabled. -/
def admmIterationComplexityOrder (N_t K : ℕ) : ℕ :=
  ((K + 2) * N_t) ^ 3

/-- Detailed WMMSE-AO interior-point operation count $[3 + (K+2)N_{\mathrm{t}}] \cdot
[(K+2)N_{\mathrm{t}}]^2$ before asymptotic reduction. -/
def wmmseQcqpComplexityOrder (N_t K : ℕ) : ℕ :=
  (3 + (K + 2) * N_t) * ((K + 2) * N_t) ^ 2

/-- Dominant per-iteration cubic complexity order $((K + 1) N_{\mathrm{t}})^3$ of RSMA-assisted
DFRC without radar sequence. -/
def admmNoRadarComplexityOrder (N_t K : ℕ) : ℕ :=
  ((K + 1) * N_t) ^ 3

theorem admmNoRadarComplexityOrder_le_admmIterationComplexityOrder (N_t K : ℕ) :
    admmNoRadarComplexityOrder N_t K ≤ admmIterationComplexityOrder N_t K := by
  unfold admmNoRadarComplexityOrder admmIterationComplexityOrder
  gcongr
  omega

theorem admmIterationComplexityOrder_le_wmmseQcqpComplexityOrder (N_t K : ℕ) :
    admmIterationComplexityOrder N_t K ≤ wmmseQcqpComplexityOrder N_t K := by
  unfold admmIterationComplexityOrder wmmseQcqpComplexityOrder
  rw [pow_succ']
  gcongr
  omega

/-- Asymptotic cubic upper bound matching Section V-C (`RS_Radcom.tex:1045`): for every
$N_{\mathrm{t}} \ge 1$, the detailed WMMSE-AO interior-point operation count satisfies
$[3 + (K+2)N_{\mathrm{t}}][(K+2)N_{\mathrm{t}}]^2 \le 3 [(K+2)N_{\mathrm{t}}]^3$. -/
theorem wmmseQcqpComplexityOrder_le_three_mul_admmIterationComplexityOrder {N_t : ℕ}
    (hNt : 1 ≤ N_t) (K : ℕ) :
    wmmseQcqpComplexityOrder N_t K ≤ 3 * admmIterationComplexityOrder N_t K := by
  unfold wmmseQcqpComplexityOrder admmIterationComplexityOrder
  have hbase : 2 ≤ (K + 2) * N_t := by nlinarith
  have hlin : 3 + (K + 2) * N_t ≤ 3 * ((K + 2) * N_t) := by omega
  calc
    (3 + (K + 2) * N_t) * ((K + 2) * N_t) ^ 2
      ≤ (3 * ((K + 2) * N_t)) * ((K + 2) * N_t) ^ 2 := Nat.mul_le_mul_right _ hlin
    _ = 3 * ((K + 2) * N_t) ^ 3 := by ring

end MajorizationMinimization

end Papers.arxiv_2103_07914
