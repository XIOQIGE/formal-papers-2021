module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11970.Defs
public import PaperLib.Optimization.Sparse.LassoScreening
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

/-!
# Structural Relationships Between ISTA, LISTA, EEG, ELISTA, Residual Blocks,
  and Photometric Stereo

Formalizes the algorithmic derivations, parameter specializations, ResNet skip-connection
equivalence, fixed-point optimality, orthogonal-dictionary exact error recurrence from
Sections 1 and 2, and the photometric stereo nullspace-projection and pseudoinverse normal
recovery equations from Section 4.2 of Kong–Sun–Shang–Liu–Liu (`arXiv:2106.11970v1`).
This module uses a non-`@[expose]` `public section` with explicit `_def` unfolding lemmas.

## Main declarations

* `Papers.arxiv_2106_11970.istaStep_eq_listaStep`: classical ISTA
  (`ELISTA_ICMLworkshop.tex:128`) as a special case of LISTA (`Eq. (3)`) with
  $W_1 = \frac{1}{L} A^\top$ and $W_2 = I - \frac{1}{L} A^\top A$.
* `Papers.arxiv_2106_11970.eegStep_eq_untiedElistaStep`,
  `Papers.arxiv_2106_11970.elistaStep_eq_untiedElistaStep`,
  `Papers.arxiv_2106_11970.elistaStep_eq_eegStep`: specialization hierarchy linking untied
  extragradient LISTA (`Eq. (5)`), ELISTA (`Eq. (6)`), and Extended Extragradient
  (`EEG`, `Eq. (4)`).
* `Papers.arxiv_2106_11970.elistaResidualBlock`,
  `Papers.arxiv_2106_11970.elistaStep_eq_residual_skip`: ResNet skip-connection form
  $x^{t+1} = \mathrm{ST}(x^t + \mathcal{R}(x^t), \theta_2)$ matching `Figure 1`
  (`ELISTA_ICMLworkshop.tex:275`).
* `Papers.arxiv_2106_11970.eegStep_fixed_of_istaStep_fixed`,
  `Papers.arxiv_2106_11970.isLassoMinimizer_of_istaStep_fixed`,
  `Papers.arxiv_2106_11970.istaStep_fixed_of_isLassoMinimizer`,
  `Papers.arxiv_2106_11970.isLassoMinimizer_iff_istaStep_fixed`: any fixed point of ISTA is a
  fixed point of EEG, and fixed points of ISTA coincide with global minimizers of the Lasso
  objective (`Eq. (2)`).
* `Papers.arxiv_2106_11970.elistaStep_orthogonal_sub_eq`,
  `Papers.arxiv_2106_11970.elistaSeq_orthogonal_sub_eq`: exact error contraction factor
  $1 - \alpha_2^t(1 - \alpha_1^t)$ when $W^t A = I$ and $\theta_1^t = \theta_2^t = 0$.
* `Papers.arxiv_2106_11970.photometricStereoObservation`,
  `Papers.arxiv_2106_11970.photometricStereoNullProj`,
  `Papers.arxiv_2106_11970.photometricStereoNullProj_mul_eq_zero`,
  `Papers.arxiv_2106_11970.photometricStereoNullProj_transpose`,
  `Papers.arxiv_2106_11970.photometricStereoNullProj_mul_self`,
  `Papers.arxiv_2106_11970.photometricStereoNullProj_mulVec_obs_eq`,
  `Papers.arxiv_2106_11970.photometricStereo_pinv_recover`,
  `Papers.arxiv_2106_11970.photometricStereo_normal_recover`: photometric stereo observation model
  $o = \rho L w + e$, orthogonal projector $I - L L^\dagger$ onto $\ker(L^\top)$, invariance
  $\mathrm{Proj}_{\mathrm{null}[L^\top]}(o) = \mathrm{Proj}_{\mathrm{null}[L^\top]}(e)$, and
  pseudoinverse normal recovery $L^\dagger(o - e) = \rho w$ (and unit-normal recovery when
  $\rho \ne 0$) from Section 4.2.

## Source correspondence

Corresponds to `ELISTA_ICMLworkshop.tex` (`arXiv:2106.11970v1`):
* Unnumbered ISTA (`ELISTA_ICMLworkshop.tex:128`) & `Eq. (3)`: `istaStep_eq_listaStep`.
* `Eq. (4)`, `Eq. (5)` & `Eq. (6)`: `eegStep_eq_untiedElistaStep`,
  `elistaStep_eq_untiedElistaStep`, `elistaStep_eq_eegStep`.
* `Figure 1` (`ELISTA_ICMLworkshop.tex:275`, `pic/res-net.pdf`, `pic/elista.pdf`):
  `elistaResidualBlock`, `elistaStep_eq_residual_skip`.
* `Eq. (2)` & `Eq. (4)`: `eegStep_fixed_of_istaStep_fixed`, `isLassoMinimizer_of_istaStep_fixed`,
  `istaStep_fixed_of_isLassoMinimizer`, `isLassoMinimizer_iff_istaStep_fixed`.
* Section 4.2 (3D geometry recovery via photometric stereo): `photometricStereoObservation`,
  `photometricStereoNullProj`, `photometricStereoNullProj_mul_eq_zero`,
  `photometricStereoNullProj_transpose`, `photometricStereoNullProj_mul_self`,
  `photometricStereoNullProj_mulVec_obs_eq`, `photometricStereo_pinv_recover`,
  `photometricStereo_normal_recover`.
-/

public section

noncomputable section

open Matrix Optimization

namespace Papers.arxiv_2106_11970

section Specializations

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Classical ISTA (`ELISTA_ICMLworkshop.tex:128`) is the special case of a LISTA layer (`Eq. (3)`)
with $W_1 = \frac{1}{L} A^\top$, $W_2 = I - \frac{1}{L} A^\top A$, and
$\theta = \frac{\lambda}{L}$. -/
theorem istaStep_eq_listaStep [DecidableEq n] (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ)
    (x : n → ℝ) :
    istaStep A y L lam x =
      listaStep ((1 / L) • Aᵀ) (1 - (1 / L) • (Aᵀ * A)) (lam / L) y x := by
  rw [istaStep_def, listaStep_def]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  ring

/-- Extended Extragradient (`EEG`, `Eq. (4)`) is the special case of untied extragradient
LISTA (`Eq. (5)`) with $W_1 = W_2 = \frac{1}{L} A^\top$ and
$\theta_1 = \theta_2 = \frac{\lambda}{L}$. -/
theorem eegStep_eq_untiedElistaStep (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) :
    eegStep A y L lam x =
      untiedElistaStep A ((1 / L) • Aᵀ) ((1 / L) • Aᵀ) (lam / L) (lam / L) y x := by
  rw [eegStep_def, untiedElistaStep_def, eegMidStep_def, untiedElistaMidStep_def]
  simp [Matrix.smul_mulVec]

/-- Tied/scaled ELISTA (`Eq. (6)`) is the special case of untied extragradient LISTA
(`Eq. (5)`) with $W_1 = \alpha_1 W$ and $W_2 = \alpha_2 W$. -/
theorem elistaStep_eq_untiedElistaStep (A : Matrix m n ℝ) (W : Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℝ) (y : m → ℝ) (x : n → ℝ) :
    elistaStep A W α₁ α₂ θ₁ θ₂ y x =
      untiedElistaStep A (α₁ • W) (α₂ • W) θ₁ θ₂ y x := by
  rw [elistaStep_def, untiedElistaStep_def, elistaMidStep_def, untiedElistaMidStep_def]

/-- ELISTA (`Eq. (6)`) reduces identically to Extended Extragradient (`EEG`, `Eq. (4)`)
when $W = A^\top$, $\alpha_1 = \alpha_2 = \frac{1}{L}$, and
$\theta_1 = \theta_2 = \frac{\lambda}{L}$. -/
theorem elistaStep_eq_eegStep (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) :
    elistaStep A Aᵀ (1 / L) (1 / L) (lam / L) (lam / L) y x =
      eegStep A y L lam x := by
  rw [elistaStep_def, eegStep_def, elistaMidStep_def, eegMidStep_def]
  simp [Matrix.smul_mulVec]

end Specializations

/-! ### 2. ResNet skip-connection structure (`Figure 1`, `ELISTA_ICMLworkshop.tex:275`) -/

section ResidualStructure

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The nonlinear residual block $\mathcal{R}(x) = -\alpha_2 W A\,
\mathrm{ST}(x - \alpha_1 W A x + \alpha_1 W y, \theta_1) + \alpha_2 W y$ of an ELISTA layer
(`Figure 1`, `pic/elista.pdf`, `ELISTA_ICMLworkshop.tex:275`). -/
@[nolint defsWithUnderscore]
def elistaResidualBlock (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ α₂ θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  -((α₂ • (W * A)).mulVec
      (scalarSoftThreshold θ₁ (x - (α₁ • (W * A)).mulVec x + (α₁ • W).mulVec y))) +
    (α₂ • W).mulVec y

/-- Definitional unfolding of `elistaResidualBlock`. -/
lemma elistaResidualBlock_def (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ α₂ θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) :
    elistaResidualBlock A W α₁ α₂ θ₁ y x =
      -((α₂ • (W * A)).mulVec
          (scalarSoftThreshold θ₁ (x - (α₁ • (W * A)).mulVec x + (α₁ • W).mulVec y))) +
        (α₂ • W).mulVec y := by rfl

/-- ResNet skip-connection identity (`Figure 1`, `ELISTA_ICMLworkshop.tex:275`):
$x^{t+1} = \mathrm{ST}(x^t + \mathcal{R}(x^t), \theta_2)$, separating the identity shortcut $x^t$
from the two-stage residual branch. -/
theorem elistaStep_eq_residual_skip (A : Matrix m n ℝ) (W : Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℝ) (y : m → ℝ) (x : n → ℝ) :
    elistaStep A W α₁ α₂ θ₁ θ₂ y x =
      scalarSoftThreshold θ₂ (x + elistaResidualBlock A W α₁ α₂ θ₁ y x) := by
  rw [elistaStep_def, elistaMidStep_def, elistaResidualBlock_def]
  congr 1
  have hmid : x - (α₁ • W).mulVec (A.mulVec x - y) =
      x - (α₁ • (W * A)).mulVec x + (α₁ • W).mulVec y := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mul,
      Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    ring
  rw [hmid]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  ring

end ResidualStructure

/-! ### 3. Fixed points and global Lasso optimality -/

section FixedPoints

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Every fixed point of `istaStep A y L lam` is also a fixed point of `eegStep A y L lam`. -/
theorem eegStep_fixed_of_istaStep_fixed {A : Matrix m n ℝ} {y : m → ℝ} {L lam : ℝ}
    {xStar : n → ℝ} (hfix : istaStep A y L lam xStar = xStar) :
    eegStep A y L lam xStar = xStar := by
  have heq : xStar - (1 / L) • Aᵀ.mulVec (A.mulVec xStar - y) =
      xStar + (1 / L) • Aᵀ.mulVec (y - A.mulVec xStar) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]
    ring
  have hmid : eegMidStep A y L lam xStar = xStar := by
    rw [eegMidStep_def, heq, ← istaStep_def]
    exact hfix
  rw [eegStep_def, hmid, heq, ← istaStep_def]
  exact hfix

/-- If `0 < L`, `0 ≤ lam`, and `xStar` is a fixed point of `istaStep A y L lam`, then `xStar` is a
global minimizer of `lassoObjective A y lam`. -/
theorem isLassoMinimizer_of_istaStep_fixed {A : Matrix m n ℝ} {y : m → ℝ} {L lam : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam) {xStar : n → ℝ} (hfix : istaStep A y L lam xStar = xStar) :
    ∀ x : n → ℝ, lassoObjective A y lam xStar ≤ lassoObjective A y lam x := by
  have hτ : 0 ≤ lam / L := div_nonneg hlam hL.le
  have hkkt : Optimization.IsWeightedLassoKKT A y (fun _ ↦ lam) xStar := by
    intro i
    have hi : Real.softThreshold (lam / L)
        (xStar i + (1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i) = xStar i := by
      simpa [istaStep_def, scalarSoftThreshold_apply] using congr_fun hfix i
    refine ⟨fun hxi ↦ ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · rw [hxi, zero_add] at hi
      have habs : |(1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i| ≤ lam / L :=
        (Real.softThreshold_eq_zero_iff hτ).mp hi
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hL), one_div, inv_mul_eq_div,
        div_le_div_iff_of_pos_right hL] at habs
      exact habs
    · have hgt : lam / L < xStar i + (1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i :=
        (Real.softThreshold_pos_iff hτ).mp (hi.symm ▸ hpos)
      rw [Real.softThreshold_of_ge hτ hgt.le] at hi
      have hdiv : (1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i = lam / L := by linarith
      rw [one_div, inv_mul_eq_div, div_eq_div_iff hL.ne' hL.ne'] at hdiv
      exact mul_right_cancel₀ hL.ne' hdiv
    · have hlt : xStar i + (1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i < -(lam / L) :=
        (Real.softThreshold_neg_iff hτ).mp (hi.symm ▸ hneg)
      rw [Real.softThreshold_of_le_neg hτ hlt.le] at hi
      have hdiv : (1 / L) * Aᵀ.mulVec (y - A.mulVec xStar) i = -(lam / L) := by linarith
      rw [one_div, inv_mul_eq_div, ← neg_div, div_eq_div_iff hL.ne' hL.ne'] at hdiv
      exact mul_right_cancel₀ hL.ne' hdiv
  have hmin := (Optimization.isWeightedLassoMin_iff_isWeightedLassoKKT
    (fun _ ↦ hlam)).mpr hkkt
  intro x
  rw [lassoObjective_eq_weightedLassoObj, lassoObjective_eq_weightedLassoObj]
  exact hmin x

/-- Conversely, if `0 < L`, `0 ≤ lam`, and `xStar` is a global minimizer of
`lassoObjective A y lam`, then `xStar` is a fixed point of `istaStep A y L lam`. -/
theorem istaStep_fixed_of_isLassoMinimizer {A : Matrix m n ℝ} {y : m → ℝ} {L lam : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam) {xStar : n → ℝ}
    (hmin : ∀ x : n → ℝ, lassoObjective A y lam xStar ≤ lassoObjective A y lam x) :
    istaStep A y L lam xStar = xStar := by
  have hτ : 0 ≤ lam / L := div_nonneg hlam hL.le
  have hkkt : Optimization.IsWeightedLassoKKT A y (fun _ ↦ lam) xStar := by
    refine (Optimization.isWeightedLassoMin_iff_isWeightedLassoKKT (fun _ ↦ hlam)).mp ?_
    intro x
    rw [← lassoObjective_eq_weightedLassoObj, ← lassoObjective_eq_weightedLassoObj]
    exact hmin x
  rw [istaStep_def]
  ext i
  rw [scalarSoftThreshold_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨h0, hpos, hneg⟩ := hkkt i
  rcases lt_trichotomy (xStar i) 0 with hlt | heq | hgt
  · rw [hneg hlt, Real.softThreshold_of_le_neg hτ (by
      have hmul : (1 / L) * (-lam) = -(lam / L) := by ring
      linarith)]
    ring
  · rw [heq, zero_add]
    refine (Real.softThreshold_eq_zero_iff hτ).mpr ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hL), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (h0 heq) hL.le
  · rw [hpos hgt, Real.softThreshold_of_ge hτ (by
      have hmul : (1 / L) * lam = lam / L := by ring
      linarith)]
    ring

/-- For `0 < L` and `0 ≤ lam`, global minimizers of `lassoObjective A y lam` are precisely the
fixed points of `istaStep A y L lam`. -/
theorem isLassoMinimizer_iff_istaStep_fixed {A : Matrix m n ℝ} {y : m → ℝ} {L lam : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam) (xStar : n → ℝ) :
    (∀ x : n → ℝ, lassoObjective A y lam xStar ≤ lassoObjective A y lam x) ↔
      istaStep A y L lam xStar = xStar :=
  ⟨istaStep_fixed_of_isLassoMinimizer hL hlam, isLassoMinimizer_of_istaStep_fixed hL hlam⟩

end FixedPoints

/-! ### 4. Orthogonal-dictionary exact error recurrence -/

section OrthogonalDictionary

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact one-step error identity for an orthogonal dictionary (`W * A = 1`, zero thresholds
`θ₁ = θ₂ = 0`, noiseless observation `y = A *ᵥ xStar`):
$x^{t+1} - x^* = \bigl(1 - \alpha_2(1 - \alpha_1)\bigr)(x^t - x^*)$. -/
theorem elistaStep_orthogonal_sub_eq [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hWA : W * A = 1) (α₁ α₂ : ℝ) (xStar x : n → ℝ) :
    elistaStep A W α₁ α₂ 0 0 (noiselessObservation A xStar) x - xStar =
      (1 - α₂ * (1 - α₁)) • (x - xStar) := by
  have hy : noiselessObservation A xStar = A.mulVec xStar := noiselessObservation_def A xStar
  have hmid : elistaMidStep A W α₁ 0 (noiselessObservation A xStar) x - xStar =
      (1 - α₁) • (x - xStar) := by
    rw [elistaMidStep_def, hy, scalarSoftThreshold_zero_left]
    ext i
    have hmul : (W * A).mulVec (x - xStar) i = x i - xStar i := by
      rw [hWA, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.smul_mulVec,
      ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hmul]
    ring
  rw [elistaStep_def, hy, scalarSoftThreshold_zero_left]
  ext i
  have hmid_i : elistaMidStep A W α₁ 0 (noiselessObservation A xStar) x i - xStar i =
      (1 - α₁) * (x i - xStar i) := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hmid i
  have hmul2 : (W * A).mulVec
      (elistaMidStep A W α₁ 0 (noiselessObservation A xStar) x - xStar) i =
      elistaMidStep A W α₁ 0 (noiselessObservation A xStar) x i - xStar i := by
    rw [hWA, Matrix.one_mulVec, Pi.sub_apply]
  rw [hy] at hmul2 hmid_i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hmul2, hmid_i]
  ring

/-- Multi-step orthogonal-dictionary error formula: when `W t * A = 1` and `θ₁ t = θ₂ t = 0` for
all `t`, $x^t - x^* = \Bigl(\prod_{i=0}^{t-1} \bigl(1 - \alpha_2^i(1 - \alpha_1^i)\bigr)\Bigr)
(x^0 - x^*)$. -/
theorem elistaSeq_orthogonal_sub_eq [DecidableEq n] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} (hWA : ∀ t : ℕ, W t * A = 1)
    (α₁ α₂ : ℕ → ℝ) (xStar x₀ : n → ℝ) (t : ℕ) :
    elistaSeq A W α₁ α₂ 0 0 (noiselessObservation A xStar) x₀ t - xStar =
      (∏ i ∈ Finset.range t, (1 - α₂ i * (1 - α₁ i))) • (x₀ - xStar) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [elistaSeq_succ, Pi.zero_apply]
    rw [elistaStep_orthogonal_sub_eq (hWA t), ih, Finset.prod_range_succ, smul_smul, mul_comm]

end OrthogonalDictionary

/-! ### 5. Photometric stereo nullspace projection and pseudoinverse recovery (Section 4.2) -/

section PhotometricStereo

variable {q d : Type*}

/-- Photometric stereo image observation model $o = \rho L w + e$ (Section 4.2):
diffuse albedo scalar $\rho \in \mathbb{R}$, lighting matrix $L \in \mathbb{R}^{q \times d}$,
true surface normal $w \in \mathbb{R}^d$, and sparse non-Lambertian error $e \in \mathbb{R}^q$. -/
@[nolint defsWithUnderscore]
def photometricStereoObservation [Fintype d] (ρ : ℝ) (L : Matrix q d ℝ)
    (w : d → ℝ) (e : q → ℝ) : q → ℝ :=
  ρ • (L.mulVec w) + e

/-- Definitional unfolding of `photometricStereoObservation`. -/
lemma photometricStereoObservation_def [Fintype d] (ρ : ℝ) (L : Matrix q d ℝ)
    (w : d → ℝ) (e : q → ℝ) :
    photometricStereoObservation ρ L w e = ρ • (L.mulVec w) + e := by rfl

/-- Orthogonal projector $I - L L^\dagger \in \mathbb{R}^{q \times q}$ onto
$\mathrm{null}[L^\top] = \ker(L^\top)$, the orthogonal complement of the column space of $L$
(Section 4.2). -/
@[nolint defsWithUnderscore]
def photometricStereoNullProj [Fintype q] [Fintype d] [DecidableEq q]
    (L : Matrix q d ℝ) : Matrix q q ℝ :=
  1 - L * L.pinv

/-- Definitional unfolding of `photometricStereoNullProj`. -/
lemma photometricStereoNullProj_def [Fintype q] [Fintype d] [DecidableEq q]
    (L : Matrix q d ℝ) :
    photometricStereoNullProj L = 1 - L * L.pinv := by rfl

/-- Left-multiplication by `photometricStereoNullProj L` annihilates the lighting matrix $L$:
$(I - L L^\dagger) L = 0$. -/
theorem photometricStereoNullProj_mul_eq_zero [Fintype q] [Fintype d]
    [DecidableEq q] (L : Matrix q d ℝ) :
    (photometricStereoNullProj L) * L = 0 := by
  rw [photometricStereoNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self,
    sub_self]

/-- Symmetry of the orthogonal nullspace projector:
$\bigl(\mathrm{Proj}_{\mathrm{null}[L^\top]}\bigr)^\top = \mathrm{Proj}_{\mathrm{null}[L^\top]}$. -/
theorem photometricStereoNullProj_transpose [Fintype q] [Fintype d]
    [DecidableEq q] (L : Matrix q d ℝ) :
    (photometricStereoNullProj L)ᵀ = photometricStereoNullProj L := by
  have hh : (L * L.pinv)ᵀ = L * L.pinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_pinv L
  rw [photometricStereoNullProj_def, Matrix.transpose_sub, Matrix.transpose_one, hh]

/-- Idempotence of the orthogonal nullspace projector:
$\mathrm{Proj}_{\mathrm{null}[L^\top]}^2 = \mathrm{Proj}_{\mathrm{null}[L^\top]}$. -/
theorem photometricStereoNullProj_mul_self [Fintype q] [Fintype d]
    [DecidableEq q] (L : Matrix q d ℝ) :
    photometricStereoNullProj L * photometricStereoNullProj L = photometricStereoNullProj L := by
  rw [photometricStereoNullProj_def, sub_mul, one_mul, mul_sub, mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self, sub_self, sub_zero]

/-- Characterization of the fixed points of `photometricStereoNullProj L` as $\ker(L^\top)$:
$(I - L L^\dagger) v = v \iff L^\top v = 0$. -/
theorem photometricStereoNullProj_mulVec_eq_self_iff_transpose_mulVec_eq_zero [Fintype q]
    [Fintype d] [DecidableEq q] (L : Matrix q d ℝ) (v : q → ℝ) :
    (photometricStereoNullProj L).mulVec v = v ↔ Lᵀ.mulVec v = 0 := by
  constructor
  · intro hv
    have hproj : (L * L.pinv).mulVec v = 0 := by
      have hsub : v - (L * L.pinv).mulVec v = v := by
        simpa [photometricStereoNullProj_def, Matrix.sub_mulVec, Matrix.one_mulVec] using hv
      exact sub_eq_self.mp hsub
    have htrans : Lᵀ * (L * L.pinv) = Lᵀ := by
      have h1 : (L * L.pinv * L)ᵀ = Lᵀ := congrArg Matrix.transpose (Matrix.mul_pinv_mul_self L)
      have hh : (L * L.pinv)ᵀ = L * L.pinv := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_mul_pinv L
      rwa [Matrix.transpose_mul, hh] at h1
    calc
      Lᵀ.mulVec v = (Lᵀ * (L * L.pinv)).mulVec v := by rw [htrans]
      _ = Lᵀ.mulVec ((L * L.pinv).mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hproj, Matrix.mulVec_zero]
  · intro hker
    have hh : (L * L.pinv)ᵀ = L * L.pinv := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_pinv L
    have hproj : (L * L.pinv).mulVec v = 0 := by
      calc
        (L * L.pinv).mulVec v = (L * L.pinv)ᵀ.mulVec v := by rw [hh]
        _ = (L.pinvᵀ * Lᵀ).mulVec v := by rw [Matrix.transpose_mul]
        _ = L.pinvᵀ.mulVec (Lᵀ.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    rw [photometricStereoNullProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, hproj, sub_zero]

/-- Orthogonality of projected residuals to the Lambertian lighting subspace $\mathrm{range}(L)$:
$\langle \mathrm{Proj}_{\mathrm{null}[L^\top]}(u),\, L w \rangle = 0$. -/
theorem photometricStereoNullProj_mulVec_dotProduct_mulVec_eq_zero [Fintype q] [Fintype d]
    [DecidableEq q] (L : Matrix q d ℝ) (u : q → ℝ) (w : d → ℝ) :
    dotProduct ((photometricStereoNullProj L).mulVec u) (L.mulVec w) = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    photometricStereoNullProj_transpose, Matrix.mulVec_mulVec,
    photometricStereoNullProj_mul_eq_zero, Matrix.zero_mulVec, dotProduct_zero]

/-- Nullspace projection invariance (Section 4.2): multiplying $o = \rho L w + e$ on the left by
$\mathrm{Proj}_{\mathrm{null}[L^\top]} = I - L L^\dagger$ eliminates the Lambertian component
$\rho L w$, yielding $\mathrm{Proj}_{\mathrm{null}[L^\top]}(o) =
\mathrm{Proj}_{\mathrm{null}[L^\top]}(e)$. -/
theorem photometricStereoNullProj_mulVec_obs_eq [Fintype q] [Fintype d]
    [DecidableEq q] {ρ : ℝ} {L : Matrix q d ℝ} {w : d → ℝ}
    {o e : q → ℝ} (ho : o = ρ • (L.mulVec w) + e) :
    (photometricStereoNullProj L).mulVec o = (photometricStereoNullProj L).mulVec e := by
  rw [ho, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    photometricStereoNullProj_mul_eq_zero, Matrix.zero_mulVec, smul_zero, zero_add]

/-- Pseudoinverse normal recovery (Section 4.2): when $L$ has full column rank
(`Function.Injective L.mulVec`) and $o = \rho L w + e$, subtracting the recovered sparse error
$e$ and applying the Moore–Penrose pseudoinverse $L^\dagger$ recovers the scaled surface normal:
$L^\dagger(o - e) = \rho w$. -/
theorem photometricStereo_pinv_recover [Fintype q] [Fintype d]
    {ρ : ℝ} {L : Matrix q d ℝ} {w : d → ℝ}
    {o e : q → ℝ} (hL : Function.Injective L.mulVec) (ho : o = ρ • (L.mulVec w) + e) :
    L.pinv.mulVec (o - e) = ρ • w := by
  classical
  have hunit : IsUnit (Lᴴ * L) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL
  have hpinv_mul : L.pinv * L = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hL, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (Lᴴ * L) ((Matrix.isUnit_iff_isUnit_det (Lᴴ * L)).mp hunit)]
  calc
    L.pinv.mulVec (o - e) = L.pinv.mulVec (ρ • (L.mulVec w)) := by
      rw [ho, add_sub_cancel_right]
    _ = ρ • (L.pinv.mulVec (L.mulVec w)) := Matrix.mulVec_smul L.pinv ρ (L.mulVec w)
    _ = ρ • ((L.pinv * L).mulVec w) := by rw [Matrix.mulVec_mulVec]
    _ = ρ • w := by rw [hpinv_mul, Matrix.one_mulVec]

/-- Exact unit-normal recovery when the diffuse albedo $\rho \ne 0$:
$\rho^{-1} L^\dagger(o - e) = w$. -/
theorem photometricStereo_normal_recover [Fintype q] [Fintype d]
    {ρ : ℝ} (hρ : ρ ≠ 0) {L : Matrix q d ℝ} {w : d → ℝ}
    {o e : q → ℝ} (hL : Function.Injective L.mulVec) (ho : o = ρ • (L.mulVec w) + e) :
    ρ⁻¹ • (L.pinv.mulVec (o - e)) = w := by
  rw [photometricStereo_pinv_recover hL ho, inv_smul_smul₀ hρ]

end PhotometricStereo

end Papers.arxiv_2106_11970
