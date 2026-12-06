module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2101_11647.DriftPlusPenalty
public import Papers.arxiv_2101_11647.GaussianProcess
public import Papers.arxiv_2101_11647.LyapunovStability

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverted-Pendulum LTI Benchmark, Canonical GPR Law, and Multi-System Non-Vacuity

Formalizes the four-dimensional linearized inverted-pendulum-on-a-cart benchmark of Section V
(Eq. (46), lines 540–562) of `arXiv:2101.11647v1` under
standard Lean axioms, together with the infinite-horizon Kolmogorov Gaussian process realization
of the composite squared-exponential plus periodic GPR kernel and end-to-end joint
intended-domain non-vacuity across multi-plant wireless networked control systems ($M = 2, 20$):

1. **Four-dimensional inverted-pendulum LTI plant and initial state** (Eq. (46),
   lines 543–557): `pendulumA`, `pendulumB`, and `pendulumInitState` with definitional theorems.
2. **Exact characteristic polynomial, four-eigenvalue localization, and open-loop instability**
   (line 559): exact factorization of $\det(\mu I_4 - A_i)$ into $(\mu - 1)$ times a cubic
   polynomial, localization of all four distinct real eigenvalues in $(3.85, 3.86)$, $\{1\}$,
   $(0.92, 0.93)$, and $(0.24, 0.25)$ (both in `spectrum ℝ pendulumA` and `spectrum ℂ`), exclusion
   of $0.42$, `isOpenLoopUnstable_pendulumA`, and `not_isSchurStable_pendulumA`.
3. **Kalman controllability, stabilizability, stabilizing DARE, and Stein Lyapunov matrix**
   (lines 545–560): `isControllable_pendulum`, `isStabilizable_pendulum`, and
   `pendulum_existsUnique_stabilizingDARE_and_stein`.
4. **Canonical infinite-horizon GPR law and multi-system joint non-vacuity**: Mercer covariance
   kernel bridge `isCovarianceKernel_gprKernel`, projective-limit Gaussian process measure
   `gprCanonicalLaw` instantiating the joint GP prior, posterior conditional distribution, error
   independence, and conditional Lyapunov identity, and `pendulum_network_joint_nonvacuity`
   (polymorphic over any nonempty finite index type `m`, including `Fin 2` and `Fin 20`) jointly
   inhabiting `IsP1Feasible`, `IsP2Feasible`, and `p43Obj_joint_global_min` on the 4D
   inverted-pendulum plant with genuine Gaussian noises and MMSE error covariances.

## Formalization notes

- On line 318 (Eqs. (18)–(21)) of `IEEE_TCOM_V2_JH.tex` (`arXiv:2101.11647v1`),
  factoring $-B_i$ out of $B_i(-\Phi_i x^c + e^d)$ flips the sign of $B_i e^d$, instantiated on
  `(pendulumA, pendulumB)` in `pendulum_regime_sign_discrepancy`.
- On line 559 (Section V, after Eq. (46)), the approximate eigenvalue list
  $\{3.85, 0.42, 0.92, 1.00\}$ of `pendulumA` transposes the digits of the fourth eigenvalue
  $0.2438\ldots \in (0.24, 0.25)$ as $0.42$ (`pendulumA_four_real_eigenvalues`,
  `notMem_spectrum_pendulumA_42_div_100`). Since the dominant eigenvalue lies in $(3.85, 3.86)$,
  open-loop spectral instability holds verbatim.
-/

public section

namespace Papers.arxiv_2101_11647

open Filter Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius Topology

/-! ### Section V: 4D Inverted-Pendulum LTI Matrices and Initial State -/

/-- Four-dimensional discrete-time state transition matrix $A_i \in \mathbb{R}^{4 \times 4}$ of
the linearized inverted-pendulum-on-a-cart system sampled at $10\,\mathrm{ms}$. -/
@[expose]
noncomputable def pendulumA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 2055 / 1000, -722 / 1000, 4828 / 1000],
    ![0, 23 / 1000, 91 / 100, 37 / 1000], ![0, 677 / 1000, -453 / 1000, 2055 / 1000]]

/-- Definitional matrix formula for `pendulumA`. -/
theorem pendulumA_def :
    pendulumA = Matrix.of ![![1, 0, 0, 0], ![0, 2055 / 1000, -722 / 1000, 4828 / 1000],
      ![0, 23 / 1000, 91 / 100, 37 / 1000], ![0, 677 / 1000, -453 / 1000, 2055 / 1000]] := rfl

/-- Four-dimensional discrete-time input matrix $B_i \in \mathbb{R}^{4 \times 1}$ mapping
horizontal cart force to state increments. -/
@[expose]
noncomputable def pendulumB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![34 / 1000], ![168 / 1000], ![19 / 1000], ![105 / 1000]]

/-- Definitional matrix formula for `pendulumB`. -/
theorem pendulumB_def :
    pendulumB = Matrix.of ![![34 / 1000], ![168 / 1000], ![19 / 1000], ![105 / 1000]] := rfl

/-- Initial state vector $x^u_{i,0} = [0, 0, 0.1, 0]^\top$ of each inverted-pendulum plant. -/
@[expose]
noncomputable def pendulumInitState : Fin 4 → ℝ := ![0, 0, 1 / 10, 0]

/-- Definitional formula for `pendulumInitState`. -/
theorem pendulumInitState_def : pendulumInitState = ![0, 0, 1 / 10, 0] := rfl

/-- Nonzero initial angle displacement of `pendulumInitState`. -/
theorem pendulumInitState_ne_zero : pendulumInitState ≠ 0 := by
  intro h; have h2 := congr_fun h 2; norm_num [pendulumInitState_def] at h2

/-! ### Section V: Exact Characteristic Polynomial, Spectrum, and Open-Loop Instability -/

/-- Exact cubic factor of the characteristic polynomial of `pendulumA` on the velocity-angle
subspace $\{1, 2, 3\}$. -/
@[expose]
noncomputable def pendulumCharCubic (μ : ℝ) : ℝ :=
  μ ^ 3 - (251 / 50) * μ ^ 2 + (73874 / 15625) * μ - 173749533 / 200000000

/-- Definitional formula for `pendulumCharCubic`. -/
theorem pendulumCharCubic_def (μ : ℝ) :
    pendulumCharCubic μ =
      μ ^ 3 - (251 / 50) * μ ^ 2 + (73874 / 15625) * μ - 173749533 / 200000000 := rfl

/-- Exact characteristic determinant factorization of $\mu I_4 - A_i$ over $\mathbb{R}$. -/
theorem det_smul_one_sub_pendulumA (μ : ℝ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - pendulumA).det =
      (μ - 1) * (μ ^ 3 - (251 / 50) * μ ^ 2 + (73874 / 15625) * μ - 173749533 / 200000000) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := μ • 1 - pendulumA
  have hsub : M.submatrix Fin.succ Fin.succ = Matrix.of
      ![![μ - 2055 / 1000, 722 / 1000, -4828 / 1000],
        ![-23 / 1000, μ - 91 / 100, -37 / 1000],
        ![-677 / 1000, 453 / 1000, μ - 2055 / 1000]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, pendulumA_def] <;> norm_num
  have h0 : M 0 0 = μ - 1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 := by simp [M, pendulumA_def]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, Fin.succAbove_zero, hsub,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma mem_spectrum_real_pendulumA_iff (μ : ℝ) :
    μ ∈ spectrum ℝ pendulumA ↔ (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - pendulumA).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Bridge between real eigenvalues of `pendulumA` and eigenvalues of its complexification. -/
theorem ofReal_mem_spectrum_complex_pendulumA_iff (μ : ℝ) :
    (μ : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom) ↔ μ ∈ spectrum ℝ pendulumA := by
  rw [mem_spectrum_real_pendulumA_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap : (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - pendulumA.map Complex.ofRealHom =
      Complex.ofRealHom.mapMatrix (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - pendulumA) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, ← RingHom.map_det Complex.ofRealHom]; exact Complex.ofReal_eq_zero

private lemma exists_root_pendulumCharCubic_Ioo {a b : ℝ} (hab : a ≤ b)
    (hsign : (pendulumCharCubic a < 0 ∧ 0 < pendulumCharCubic b) ∨
      (0 < pendulumCharCubic a ∧ pendulumCharCubic b < 0)) :
    ∃ r ∈ Set.Ioo a b, pendulumCharCubic r = 0 := by
  have hcont : ContinuousOn pendulumCharCubic (Set.Icc a b) := by
    rw [funext pendulumCharCubic_def]; fun_prop
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab hcont ⟨hb.le, ha.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩

/-- Exclusion of the digit-transposed value $0.42$ from the spectrum of `pendulumA`. -/
theorem notMem_spectrum_pendulumA_42_div_100 : (42 / 100 : ℝ) ∉ spectrum ℝ pendulumA := by
  rw [mem_spectrum_real_pendulumA_iff, det_smul_one_sub_pendulumA]; norm_num

/-- Localization of the four distinct real eigenvalues of `pendulumA` in $(3.85, 3.86)$, $\{1\}$,
$(0.92, 0.93)$, and $(0.24, 0.25)$, both over $\mathbb{R}$ and in the complexified spectrum. -/
theorem pendulumA_four_real_eigenvalues :
    (1 : ℝ) ∈ spectrum ℝ pendulumA ∧
    (1 : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom) ∧
    (∃ μ₁ ∈ Set.Ioo (385 / 100 : ℝ) (386 / 100),
      μ₁ ∈ spectrum ℝ pendulumA ∧ (μ₁ : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom)) ∧
    (∃ μ₃ ∈ Set.Ioo (92 / 100 : ℝ) (93 / 100),
      μ₃ ∈ spectrum ℝ pendulumA ∧ (μ₃ : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom)) ∧
    (∃ μ₄ ∈ Set.Ioo (24 / 100 : ℝ) (25 / 100),
      μ₄ ∈ spectrum ℝ pendulumA ∧ (μ₄ : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom)) := by
  have h1 : (1 : ℝ) ∈ spectrum ℝ pendulumA := by
    rw [mem_spectrum_real_pendulumA_iff, det_smul_one_sub_pendulumA]; norm_num
  have hc : ∀ {r : ℝ}, pendulumCharCubic r = 0 →
      r ∈ spectrum ℝ pendulumA ∧ (r : ℂ) ∈ spectrum ℂ (pendulumA.map Complex.ofRealHom) := by
    intro r hr
    have hrR : r ∈ spectrum ℝ pendulumA := by
      rw [mem_spectrum_real_pendulumA_iff, det_smul_one_sub_pendulumA, ← pendulumCharCubic_def,
        hr, mul_zero]
    exact ⟨hrR, (ofReal_mem_spectrum_complex_pendulumA_iff r).mpr hrR⟩
  obtain ⟨μ₁, hμ₁I, hμ₁0⟩ := exists_root_pendulumCharCubic_Ioo (a := 385 / 100) (b := 386 / 100)
    (by norm_num) (Or.inl ⟨by rw [pendulumCharCubic_def]; norm_num,
      by rw [pendulumCharCubic_def]; norm_num⟩)
  obtain ⟨μ₃, hμ₃I, hμ₃0⟩ := exists_root_pendulumCharCubic_Ioo (a := 92 / 100) (b := 93 / 100)
    (by norm_num) (Or.inr ⟨by rw [pendulumCharCubic_def]; norm_num,
      by rw [pendulumCharCubic_def]; norm_num⟩)
  obtain ⟨μ₄, hμ₄I, hμ₄0⟩ := exists_root_pendulumCharCubic_Ioo (a := 24 / 100) (b := 25 / 100)
    (by norm_num) (Or.inl ⟨by rw [pendulumCharCubic_def]; norm_num,
      by rw [pendulumCharCubic_def]; norm_num⟩)
  exact ⟨h1, (ofReal_mem_spectrum_complex_pendulumA_iff 1).mpr h1,
    ⟨μ₁, hμ₁I, hc hμ₁0⟩, ⟨μ₃, hμ₃I, hc hμ₃0⟩, ⟨μ₄, hμ₄I, hc hμ₄0⟩⟩

/-- Open-loop spectral instability $\rho(A_i) > 1$ of the inverted-pendulum state matrix. -/
theorem isOpenLoopUnstable_pendulumA : IsOpenLoopUnstable pendulumA := by
  obtain ⟨-, -, ⟨μ₁, hμ₁I, -, hμ₁C⟩, -⟩ := pendulumA_four_real_eigenvalues
  rw [isOpenLoopUnstable_iff, spectralRadius_eq_of_unital]
  have hgt1 : (1 : ℝ) < μ₁ := by linarith [hμ₁I.1]
  have hnorm : (1 : ℝ≥0∞) < (‖(μ₁ : ℂ)‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, Complex.nnNorm_real, ← NNReal.coe_lt_coe]
    simpa [abs_of_pos (zero_lt_one.trans hgt1)] using hgt1
  exact hnorm.trans_le (le_iSup₂_of_le (μ₁ : ℂ) hμ₁C le_rfl)

/-- Failure of discrete-time Schur stability for the open-loop matrix `pendulumA`. -/
theorem not_isSchurStable_pendulumA : ¬ pendulumA.IsSchurStable :=
  not_isSchurStable_of_isOpenLoopUnstable isOpenLoopUnstable_pendulumA

/-! ### Section V: Kalman Controllability, Stabilizability, DARE, and Stein Matrix -/

/-- Full four-step Kalman controllability of `(pendulumA, pendulumB)`. -/
theorem isControllable_pendulum : Matrix.IsControllable pendulumA pendulumB := by
  let b₀ : Fin 4 → ℝ := ![34 / 1000, 168 / 1000, 19 / 1000, 105 / 1000]
  let b₁ : Fin 4 → ℝ := ![34 / 1000, 838462 / 1000000, 25039 / 1000000, 320904 / 1000000]
  let b₂ : Fin 4 → ℝ :=
    ![34 / 1000, 813571441 / 250000000, 13485891 / 250000000, 1215753827 / 1000000000]
  let b₃ : Fin 4 → ℝ := ![34 / 1000, 1564783683571 / 125000000000,
    168920107411 / 1000000000000, 4677089142221 / 1000000000000]
  have hb₀ : (pendulumA ^ 0 * pendulumB) *ᵥ ![1] = b₀ := by
    ext i; fin_cases i <;> simp [b₀, pendulumB_def, Matrix.mulVec, dotProduct]
  have hb₁ : (pendulumA ^ 1 * pendulumB) *ᵥ ![1] = b₁ := by
    rw [show pendulumA ^ 1 * pendulumB = pendulumA * (pendulumA ^ 0 * pendulumB) by simp,
      ← Matrix.mulVec_mulVec, hb₀]
    ext i; fin_cases i <;>
      simp [b₀, b₁, pendulumA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hb₂ : (pendulumA ^ 2 * pendulumB) *ᵥ ![1] = b₂ := by
    rw [show pendulumA ^ 2 * pendulumB = pendulumA * (pendulumA ^ 1 * pendulumB) by
      rw [pow_succ', pow_one, Matrix.mul_assoc], ← Matrix.mulVec_mulVec, hb₁]
    ext i; fin_cases i <;>
      simp [b₁, b₂, pendulumA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hb₃ : (pendulumA ^ 3 * pendulumB) *ᵥ ![1] = b₃ := by
    rw [show pendulumA ^ 3 * pendulumB = pendulumA * (pendulumA ^ 2 * pendulumB) by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, hb₂]
    ext i; fin_cases i <;>
      simp [b₂, b₃, pendulumA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  let K : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.of ![b₀, b₁, b₂, b₃])ᵀ
  have hKdet : K.det ≠ 0 := by
    dsimp only [K]; rw [Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [b₀, b₁, b₂, b₃, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      Fin.succAbove, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]; norm_num
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v; let c : Fin 4 → ℝ := K⁻¹ *ᵥ v
  have hv : v = K *ᵥ c := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hKdet),
      Matrix.one_mulVec]
  have hmem : ∀ (k : ℕ) (s : ℝ),
      s • ((pendulumA ^ k * pendulumB) *ᵥ ![1]) ∈ Matrix.reachableSubmodule pendulumA pendulumB :=
    fun k s ↦ by
      rw [← Matrix.mulVec_smul, ← show (![s] : Fin 1 → ℝ) = s • ![1] by ext j; fin_cases j; simp]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule pendulumA pendulumB k ![s]
  have hKc : K *ᵥ c = c 0 • b₀ + c 1 • b₁ + c 2 • b₂ + c 3 • b₃ := by
    ext i; simp only [K, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [hv, hKc, ← hb₀, ← hb₂, ← hb₃, ← hb₁]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hmem 0 (c 0)) (hmem 1 (c 1))) (hmem 2 (c 2))) (hmem 3 (c 3))

/-- Stabilizability of the four-dimensional inverted-pendulum plant `(pendulumA, pendulumB)`. -/
theorem isStabilizable_pendulum : Matrix.IsStabilizable pendulumA pendulumB :=
  isControllable_pendulum.isStabilizable

/-- Existence and uniqueness of the positive-definite stabilizing DARE matrix $P$, Schur-stable
LQR closed-loop matrix $A^c$, and positive-definite discrete-time Stein Lyapunov matrix
$\mathcal{Z}$ for `(pendulumA, pendulumB)` under positive-definite state and action weights. -/
theorem pendulum_existsUnique_stabilizingDARE_and_stein
    {Zs : Matrix (Fin 4) (Fin 4) ℝ} {Zu : Matrix (Fin 1) (Fin 1) ℝ}
    (hZs : Zs.PosDef) (hZu : Zu.PosDef) :
    (∃! P : Matrix (Fin 4) (Fin 4) ℝ, Matrix.IsStabilizingDARE pendulumA pendulumB Zs Zu P) ∧
      ∀ P : Matrix (Fin 4) (Fin 4) ℝ, Matrix.IsStabilizingDARE pendulumA pendulumB Zs Zu P →
        P.PosDef ∧
        (closedLoopMatrix pendulumA pendulumB
          (Matrix.lqrGain pendulumA pendulumB Zu P)).IsSchurStable ∧
        ∃! Z : Matrix (Fin 4) (Fin 4) ℝ,
          ((closedLoopMatrix pendulumA pendulumB (Matrix.lqrGain pendulumA pendulumB Zu P))ᵀ * Z *
              closedLoopMatrix pendulumA pendulumB (Matrix.lqrGain pendulumA pendulumB Zu P) -
              Z = -1) ∧ Z.PosDef := by
  obtain ⟨hexu, hprop⟩ :=
    existsUnique_posDef_isStabilizingDARE_of_posDef hZs hZu isStabilizable_pendulum
  refine ⟨hexu, fun P hP ↦ ?_⟩
  obtain ⟨hPpos, hAc⟩ := hprop P hP
  exact ⟨hPpos, hAc, existsUnique_posDef_steinLyapunov hAc⟩

/-- Unit-weight ($Z^s = I_4$, $Z^u = I_1$) specialization of
`pendulum_existsUnique_stabilizingDARE_and_stein`. -/
theorem pendulum_existsUnique_unitWeight_stabilizingDARE_and_stein :
    (∃! P : Matrix (Fin 4) (Fin 4) ℝ, Matrix.IsStabilizingDARE pendulumA pendulumB 1 1 P) ∧
      ∀ P : Matrix (Fin 4) (Fin 4) ℝ, Matrix.IsStabilizingDARE pendulumA pendulumB 1 1 P →
        P.PosDef ∧
        (closedLoopMatrix pendulumA pendulumB
          (Matrix.lqrGain pendulumA pendulumB 1 P)).IsSchurStable ∧
        ∃! Z : Matrix (Fin 4) (Fin 4) ℝ,
          ((closedLoopMatrix pendulumA pendulumB (Matrix.lqrGain pendulumA pendulumB 1 P))ᵀ * Z *
              closedLoopMatrix pendulumA pendulumB (Matrix.lqrGain pendulumA pendulumB 1 P) -
              Z = -1) ∧ Z.PosDef :=
  pendulum_existsUnique_stabilizingDARE_and_stein Matrix.PosDef.one Matrix.PosDef.one

/-! ### Canonical Infinite-Horizon GPR Realization -/

/-- Kolmogorov covariance-kernel property of the composite SE + periodic `gprKernel`. -/
theorem isCovarianceKernel_gprKernel (hq hk ν : ℝ) :
    ProbabilityTheory.IsCovarianceKernel (gprKernel hq hk ν) :=
  ProbabilityTheory.isCovarianceKernel_iff.mpr fun I ↦
    posSemidef_gprKernel hq hk ν (Subtype.val : I → ℝ)

/-- Canonical infinite-index probability measure on $\mathbb{R}^{\mathbb{R}}$ with zero mean and
covariance kernel `gprKernel hq hk ν`, constructed via `ProbabilityTheory.gaussianProcessLaw`. -/
@[expose]
noncomputable def gprCanonicalLaw (hq hk ν : ℝ) : Measure (ℝ → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw 0 (gprKernel hq hk ν)
    (isCovarianceKernel_gprKernel hq hk ν)

/-- Definitional formula for `gprCanonicalLaw`. -/
theorem gprCanonicalLaw_def (hq hk ν : ℝ) :
    gprCanonicalLaw hq hk ν =
      ProbabilityTheory.gaussianProcessLaw 0 (gprKernel hq hk ν)
        (isCovarianceKernel_gprKernel hq hk ν) := rfl

scoped instance instIsProbabilityMeasureGprCanonicalLaw (hq hk ν : ℝ) :
    IsProbabilityMeasure (gprCanonicalLaw hq hk ν) := by rw [gprCanonicalLaw_def]; infer_instance

/-- Coordinate evaluation on `gprCanonicalLaw` is a zero-mean `IsGaussianProcess` with covariance
`gprKernel hq hk ν` and finite-dimensional joint Gaussian law `gprJointCov`. -/
theorem gprCanonicalLaw_isGaussianProcess_and_moments (hq hk ν : ℝ) :
    IsGaussianProcess (fun t (ω : ℝ → ℝ) ↦ ω t) (gprCanonicalLaw hq hk ν) ∧
    (∀ t : ℝ, ∫ ω, ω t ∂gprCanonicalLaw hq hk ν = 0) ∧
    (∀ s t : ℝ, cov[fun ω ↦ ω s, fun ω ↦ ω t; gprCanonicalLaw hq hk ν] =
      gprKernel hq hk ν s t) ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (kObs : n → ℝ) (kTest : ℝ),
      HasLaw (fun ω : ℝ → ℝ ↦ EuclideanSpace.sumEquivProd.symm
          (EuclideanSpace.single () (ω kTest), WithLp.toLp 2 (fun a ↦ ω (kObs a))))
        (multivariateGaussian 0 (gprJointCov (gprKernel hq hk ν kTest kTest)
          (gprCrossCov (gprKernel hq hk ν) kObs kTest)
          (gprGramMatrix (gprKernel hq hk ν) kObs)))
        (gprCanonicalLaw hq hk ν) := by
  have hg : IsGaussianProcess (fun t (ω : ℝ → ℝ) ↦ ω t) (gprCanonicalLaw hq hk ν) := by
    rw [gprCanonicalLaw_def]
    exact ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _
  have hm : ∀ t : ℝ, ∫ ω, ω t ∂gprCanonicalLaw hq hk ν = 0 := fun t ↦ by
    rw [gprCanonicalLaw_def, ProbabilityTheory.integral_eval_gaussianProcessLaw]; rfl
  have hc : ∀ s t : ℝ, cov[fun ω ↦ ω s, fun ω ↦ ω t; gprCanonicalLaw hq hk ν] =
      gprKernel hq hk ν s t := fun s t ↦ by
    rw [gprCanonicalLaw_def, ProbabilityTheory.covariance_eval_gaussianProcessLaw]
  exact ⟨hg, hm, hc, fun kObs kTest ↦
    hasLaw_isGaussianProcess_gprJoint hg (gprKernel hq hk ν) hm hc kObs kTest⟩

/-- Strict positive definiteness of the two-sample GPR Gram matrix at observation epochs `![0, 1]`
under unit hyperparameters $h_q = 1, h_k = 1, \nu = 1$. -/
theorem posDef_gprGramMatrix_two_obs :
    (gprGramMatrix (gprKernel 1 1 1) ![0, 1]).PosDef := by
  let R := gprGramMatrix (gprKernel 1 1 1) ![0, 1]
  let c := gprKernel 1 1 1 0 1
  have hc_pos : 0 < c := gprKernel_pos 1 1 1 0 1
  have hc_lt : c < 2 := by
    dsimp [c]; rw [gprKernel_def, seKernel_def, periodicKernel_def, one_pow, one_mul]
    have hse : Real.exp (-(0 - 1 : ℝ) ^ 2 / (2 * 1)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hper : Real.exp (-2 * Real.sin (1 * Real.pi * (0 - 1)) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sin (1 * Real.pi * (0 - 1)))])
    exact (add_lt_add_of_lt_of_le hse hper).trans_eq (by norm_num)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext_iff.mpr fun i j ↦
      gprKernel_comm 1 1 1 (![0, 1] j) (![0, 1] i)), fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hq : star x ⬝ᵥ (R *ᵥ x) = (2 - c) * (x 0 ^ 2 + x 1 ^ 2) + c * (x 0 + x 1) ^ 2 := by
    have hc_sym : gprKernel 1 1 1 1 0 = c := gprKernel_comm 1 1 1 1 0
    simp only [R, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, gprGramMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, gprKernel_self, hc_sym]; norm_num [c]; ring
  rw [hq]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private lemma indepFun_pi_coordwise {ι Ω₀ α β : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    [MeasurableSpace α] [MeasurableSpace β] {μ₀ : ι → Measure Ω₀}
    [∀ i, IsProbabilityMeasure (μ₀ i)] {f : ι → Ω₀ → α} {g : ι → Ω₀ → β}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hind : ∀ i, f i ⟂ᵢ[μ₀ i] g i) :
    (fun (ω : ι → Ω₀) i ↦ f i (ω i)) ⟂ᵢ[Measure.pi μ₀] (fun ω i ↦ g i (ω i)) := by
  let F : (ι → Ω₀) → ι → α := fun ω i ↦ f i (ω i)
  let G : (ι → Ω₀) → ι → β := fun ω i ↦ g i (ω i)
  let H : (ι → Ω₀) → ι → α × β := fun ω i ↦ (f i (ω i), g i (ω i))
  have hF : Measurable F := Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
  have hG : Measurable G := Measurable.of_eval fun i ↦ (hg i).comp (measurable_pi_apply i)
  have hH : Measurable H :=
    Measurable.of_eval fun i ↦ ((hf i).prodMk (hg i)).comp (measurable_pi_apply i)
  rw [indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable]
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hcomp : (fun ω ↦ (F ω, G ω)) = e ∘ H := rfl
  rw [hcomp, ← Measure.map_map e.measurable hH,
    Measure.pi_map_pi (fun i ↦ ((hf i).prodMk (hg i)).aemeasurable),
    show (fun i ↦ (μ₀ i).map (fun x ↦ (f i x, g i x))) =
      fun i ↦ ((μ₀ i).map (f i)).prod ((μ₀ i).map (g i)) from funext fun i ↦
        (indepFun_iff_map_prod_eq_prod_map_map (hf i).aemeasurable
          (hg i).aemeasurable).mp (hind i),
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β ι
      (fun i ↦ (μ₀ i).map (f i)) (fun i ↦ (μ₀ i).map (g i))).map_eq,
    Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable),
    Measure.pi_map_pi (fun i ↦ (hg i).aemeasurable)]

/-- Canonical unit-hyperparameter ($h_q = 1, h_k = 1, \nu = 1$) GPR posterior conditional
distribution, prediction-error independence, and Gaussian error law on `gprCanonicalLaw 1 1 1`. -/
theorem gprCanonicalLaw_sim_posterior :
    let R := gprKernel 1 1 1; let r := gprCrossCov R ![0, 1] 2
    let Rmat := gprGramMatrix R ![0, 1]; let σSq := gprPosteriorVar (R 2 2) r Rmat
    let μ := gprCanonicalLaw 1 1 1
    0 ≤ σSq ∧
    (∀ᵐ y ∂μ.map (fun ω : ℝ → ℝ ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ ω (![0, 1] a))),
      condDistrib (fun ω : ℝ → ℝ ↦ EuclideanSpace.single () (ω 2))
          (fun ω : ℝ → ℝ ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ ω (![0, 1] a))) μ y =
        (gaussianReal (gprPosteriorMean r Rmat y.ofLp) σSq.toNNReal).map
          (EuclideanSpace.single ())) ∧
    IndepFun (fun ω : ℝ → ℝ ↦
        gprPredError (gprPosteriorMean r Rmat (fun a ↦ ω (![0, 1] a))) (ω 2))
      (fun ω : ℝ → ℝ ↦ gprPosteriorMean r Rmat (fun a ↦ ω (![0, 1] a))) μ ∧
    HasLaw (fun ω : ℝ → ℝ ↦
        gprPredError (gprPosteriorMean r Rmat (fun a ↦ ω (![0, 1] a))) (ω 2))
      (gaussianReal 0 σSq.toNNReal) μ := by
  intro R r Rmat σSq μ
  have hJ_eq : gprJointCov (R 2 2) r Rmat =
      gprGramMatrix R (Sum.elim (fun _ : Unit ↦ (2 : ℝ)) ![0, 1]) := by
    rw [gprJointCov_def]; ext (u | a) (v | b) <;>
      simp [r, Rmat, gprCrossCov_def, gprGramMatrix_apply, R, gprKernel_comm]
  have hPSD := posSemidef_gprKernel 1 1 1 (Sum.elim (fun _ : Unit ↦ (2 : ℝ)) ![0, 1])
  have hJ : (gprJointCov (R 2 2) r Rmat).PosSemidef := hJ_eq ▸ hPSD
  have hR : Rmat.PosDef := posDef_gprGramMatrix_two_obs
  have hLaw := (gprCanonicalLaw_isGaussianProcess_and_moments 1 1 1).2.2.2 (![0, 1] : Fin 2 → ℝ) 2
  exact ⟨gprPosteriorVar_nonneg hPSD hR, condDistrib_gpr_eq hJ hR hLaw,
    indepFun_gprPredError_gprPosteriorMean hJ hR hLaw, hasLaw_gprPredError hJ hR hLaw⟩

/-- Four-coordinate infinite-horizon GPR product realization on $(\mathbb{R}^{\mathbb{R}})^4$
under unit hyperparameters $h_q = 1, h_k = 1, \nu = 1$, instantiating
`lemma1_condExp_quadLyapunov` for every positive-semidefinite matrix $\mathcal{Z}$. -/
theorem gprProductFour_condExp_quadLyapunov {Z : Matrix (Fin 4) (Fin 4) ℝ}
    (hZ : Z.PosSemidef) :
    let R := gprKernel 1 1 1; let r := gprCrossCov R ![0, 1] 2
    let Rmat := gprGramMatrix R ![0, 1]; let σSq := gprPosteriorVar (R 2 2) r Rmat
    let Ju := gprPredCovDiag (fun _ : Fin 4 ↦ σSq)
    let μ₄ : Measure (Fin 4 → ℝ → ℝ) := Measure.pi (fun _ : Fin 4 ↦ gprCanonicalLaw 1 1 1)
    let xu : (Fin 4 → ℝ → ℝ) → Fin 4 → ℝ := fun ω j ↦ ω j 2
    let xHat : (Fin 4 → ℝ → ℝ) → Fin 4 → ℝ :=
      fun ω j ↦ gprPosteriorMean r Rmat (fun a ↦ ω j (![0, 1] a))
    let eu : (Fin 4 → ℝ → ℝ) → Fin 4 → ℝ := fun ω j ↦ gprPredError (xHat ω j) (xu ω j)
    xHat ⟂ᵢ[μ₄] eu ∧ vecMean μ₄ eu = 0 ∧ vecCov μ₄ eu = Ju ∧
    (μ₄[fun ω ↦ quadLyapunov Z (xu ω) | MeasurableSpace.comap xHat inferInstance] =ᵐ[μ₄]
      fun ω ↦ sqrtWeightedNormSq Z (xHat ω) + (Z * Ju).trace) := by
  intro R r Rmat σSq Ju μ₄ xu xHat eu
  let μ₁ := gprCanonicalLaw 1 1 1
  obtain ⟨hσ0, -, hind₁, herr_law⟩ := gprCanonicalLaw_sim_posterior
  obtain ⟨hg₁, -, -, -⟩ := gprCanonicalLaw_isGaussianProcess_and_moments 1 1 1
  let hat₁ : (ℝ → ℝ) → ℝ := fun z ↦ gprPosteriorMean r Rmat (fun a ↦ z (![0, 1] a))
  let err₁ : (ℝ → ℝ) → ℝ := fun z ↦ gprPredError (hat₁ z) (z 2)
  have hobs_m : Measurable (fun (z : ℝ → ℝ) (a : Fin 2) ↦ z (![0, 1] a)) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (![0, 1] a)
  have hpm_m : Measurable (gprPosteriorMean r Rmat) := by
    rw [funext (gprPosteriorMean_def r Rmat)]
    exact (Continuous.dotProduct continuous_const
      ((Matrix.mulVecLin Rmat⁻¹).continuous_of_finiteDimensional)).measurable
  have hhat₁_m : Measurable hat₁ := hpm_m.comp hobs_m
  have herr₁_m : Measurable err₁ := by
    rw [show err₁ = fun z ↦ hat₁ z - z 2 from funext fun _ ↦ gprPredError_def _ _]
    exact hhat₁_m.sub (measurable_pi_apply 2)
  have hxHat_m : Measurable xHat :=
    Measurable.of_eval fun j ↦ hhat₁_m.comp (measurable_pi_apply j)
  have heu_m : Measurable eu := Measurable.of_eval fun j ↦ herr₁_m.comp (measurable_pi_apply j)
  have herr₁_lp : MemLp err₁ 2 μ₁ := herr_law.hasGaussianLaw.memLp_two
  have hhat₁_lp : MemLp hat₁ 2 μ₁ := by
    rw [← show (fun z : ℝ → ℝ ↦ z 2) + err₁ = hat₁ from
      funext fun z ↦ add_gprPredError_eq (hat₁ z) (z 2)]
    exact (hg₁.hasGaussianLaw_eval 2).memLp_two.add herr₁_lp
  have hmp : ∀ j : Fin 4, MeasurePreserving (Function.eval j) μ₄ μ₁ :=
    fun j ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ μ₁) j
  have hxHat_lp : ∀ j, MemLp (xHat · j) 2 μ₄ := fun j ↦ hhat₁_lp.comp_measurePreserving (hmp j)
  have heu_lp : ∀ j, MemLp (eu · j) 2 μ₄ := fun j ↦ herr₁_lp.comp_measurePreserving (hmp j)
  have hlaw_j : ∀ j : Fin 4, HasLaw (fun ω ↦ eu ω j) (gaussianReal 0 σSq.toNNReal) μ₄ :=
    fun j ↦ herr_law.comp (hmp j).hasLaw
  have heu0 : vecMean μ₄ eu = 0 := funext fun j ↦ by
    rw [vecMean_apply, (hlaw_j j).integral_eq, integral_id_gaussianReal]; rfl
  have hvar : ∀ j : Fin 4, Var[fun ω ↦ eu ω j; μ₄] = σSq := fun j ↦ by
    have hv := variance_id_gaussianReal (μ := 0) (v := σSq.toNNReal)
    rw [← (hlaw_j j).map_eq, variance_map aemeasurable_id (hlaw_j j).aemeasurable] at hv
    simpa [Real.coe_toNNReal σSq hσ0] using hv
  have hunc : ∀ i j : Fin 4, i ≠ j → cov[fun ω ↦ eu ω i, fun ω ↦ eu ω j; μ₄] = 0 := fun i j hij ↦
    ((iIndepFun_pi (μ := fun _ : Fin 4 ↦ μ₁) (fun _ ↦ herr₁_m.aemeasurable)).indepFun
      hij).covariance_eq_zero (heu_lp i) (heu_lp j)
  have hJu : vecCov μ₄ eu = Ju := vecCov_eq_gprPredCovDiag heu_lp hvar hunc
  have hind : xHat ⟂ᵢ[μ₄] eu :=
    indepFun_pi_coordwise (fun _ ↦ hhat₁_m) (fun _ ↦ herr₁_m) (fun _ ↦ hind₁.symm)
  exact ⟨hind, heu0, hJu, lemma1_condExp_quadLyapunov hZ hxHat_m heu_m hxHat_lp heu_lp heu0 hJu
    hind fun ω ↦ funext fun j ↦ by simp [eu, gprPredError_def]⟩

/-! ### Section V: End-to-End Multi-System Inverted-Pendulum Joint Non-Vacuity -/

private lemma posDef_diagonal_of_pos {ι : Type*} [Finite ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ a, 0 < d a) : (Matrix.diagonal d).PosDef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d), fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by by_contra! h; exact hx (funext h)
  rw [show star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ b : ι, d b * x b ^ 2 by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_congr rfl fun b _ ↦ by ring]
  exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (hd b).le (sq_nonneg (x b)))
    ⟨a, Finset.mem_univ a, mul_pos (hd a) (sq_pos_of_ne_zero ha)⟩

private lemma mmseErrorCov_diagonal_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P N₀ : ℝ} (hP : 0 ≤ P) (hN₀ : 0 < N₀) {d : ι → ℝ} (hd : ∀ a, 0 ≤ d a) :
    mmseErrorCov P (Matrix.diagonal d) 1 N₀ =
      Matrix.diagonal (fun a ↦ d a * N₀ / (P * d a + N₀)) := by
  have hden : ∀ a, 0 < P * d a + N₀ := fun a ↦ add_pos_of_nonneg_of_pos (mul_nonneg hP (hd a)) hN₀
  have hmat : P • ((1 : Matrix ι ι ℝ) * Matrix.diagonal d * (1 : Matrix ι ι ℝ)ᵀ) +
      N₀ • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun a ↦ P * d a + N₀) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hinv : (Matrix.diagonal (fun a ↦ P * d a + N₀))⁻¹ =
      Matrix.diagonal (fun a ↦ (P * d a + N₀)⁻¹) :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases hab : a = b
      · subst hab; simp [inv_mul_cancel₀ (hden a).ne']
      · simp [hab])
  rw [mmseErrorCov_def, mmseGain_eq_explicit hP, hmat, hinv]
  have hsq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP
  ext a b; by_cases hab : a = b
  · subst hab
    simp only [Matrix.sub_apply, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    have hne : P * d a + N₀ ≠ 0 := (hden a).ne'
    apply mul_right_cancel₀ hne
    calc
      (d a - P * (d a * (P * d a + N₀)⁻¹ * d a)) * (P * d a + N₀)
          = d a * (P * d a + N₀) - P * d a * d a * ((P * d a + N₀)⁻¹ * (P * d a + N₀)) := by ring
      _ = d a * N₀ := by rw [inv_mul_cancel₀ hne]; ring
      _ = d a * N₀ / (P * d a + N₀) * (P * d a + N₀) := (div_mul_cancel₀ _ hne).symm
  · simp [hab, Matrix.transpose_one]

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n ℝ) :
    ‖H‖ ^ 2 = ∑ i : m, ∑ j : n, H i j ^ 2 := by
  rw [show ‖H‖ = Real.sqrt (∑ i : m, ∑ j : n, H i j ^ 2) by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; simp [Real.norm_eq_abs, sq_abs]]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma exists_gaussian_five_diag {dU vU dW : Fin 4 → ℝ} {dD vD : Fin 1 → ℝ}
    (hdU : ∀ a, 0 ≤ dU a) (hvU : ∀ a, 0 ≤ vU a) (hdD : ∀ a, 0 ≤ dD a)
    (hvD : ∀ a, 0 ≤ vD a) (hdW : ∀ a, 0 ≤ dW a) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (eu vu : Ω → Fin 4 → ℝ) (ed vd : Ω → Fin 1 → ℝ) (w : Ω → Fin 4 → ℝ),
      IsStepNoiseRealization μ (Matrix.diagonal dU) (Matrix.diagonal vU) (Matrix.diagonal dD)
        (Matrix.diagonal vD) (Matrix.diagonal dW) eu vu ed vd w := by
  let diagFam : Fin 5 → Fin 4 ⊕ Fin 1 → ℝ :=
    ![Sum.elim dU 0, Sum.elim vU 0, Sum.elim 0 dD, Sum.elim 0 vD, Sum.elim dW 0]
  let covFam : Fin 5 → Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
    fun r ↦ Matrix.diagonal (diagFam r)
  have hpsd : ∀ r : Fin 5, (covFam r).PosSemidef := fun r ↦
    Matrix.PosSemidef.diagonal fun idx ↦ by
      fin_cases r <;> rcases idx with a | a <;> simp [diagFam, hdU, hvU, hdD, hvD, hdW]
  obtain ⟨Ω, mΩ, μ, X, _, hX_law, hX_ind, hμ⟩ := exists_hasLaw_indepFun
    (fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin 4 ⊕ Fin 1)) (fun r ↦ multivariateGaussian 0 (covFam r))
  let Y : Fin 5 → Ω → Fin 4 ⊕ Fin 1 → ℝ := fun r ω ↦ (X r ω).ofLp
  have hmom : ∀ r : Fin 5, (∀ idx, MemLp (Y r · idx) 2 μ) ∧
      vecMean μ (Y r) = 0 ∧ vecCov μ (Y r) = covFam r := fun r ↦ by
    have hLaw := hX_law r
    have hYi : ∀ idx : Fin 4 ⊕ Fin 1,
        HasLaw (Y r · idx) (gaussianReal 0 ((covFam r) idx idx).toNNReal) μ := fun idx ↦ by
      simpa [Y, Function.comp_def] using
        (measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 4 ⊕ Fin 1))) (hpsd r) (i := idx)).hasLaw.comp hLaw
    refine ⟨fun idx ↦ (hYi idx).hasGaussianLaw.memLp_two, funext fun idx ↦ by
      rw [vecMean_apply, (hYi idx).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
    ext i j; rw [vecCov_apply]
    simpa [Y, Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian (hpsd r)] using
      (covariance_map (μ := μ) (X := fun z : EuclideanSpace ℝ (Fin 4 ⊕ Fin 1) ↦ z i)
        (Y := fun z : EuclideanSpace ℝ (Fin 4 ⊕ Fin 1) ↦ z j) (Z := X r)
        (by fun_prop) (by fun_prop) hLaw.aemeasurable).symm
  have hunc : ∀ {r s : Fin 5}, r ≠ s → IsVecUncorrelated μ (Y r) (Y s) := fun hrs ↦
    ((hX_ind.indepFun hrs).comp (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_ofLp 2 _).measurable).isVecUncorrelated (hmom _).1 (hmom _).1
  let inl4 : (Ω → Fin 4 ⊕ Fin 1 → ℝ) → Ω → Fin 4 → ℝ := fun Z ω a ↦ Z ω (Sum.inl a)
  let inr1 : (Ω → Fin 4 ⊕ Fin 1 → ℝ) → Ω → Fin 1 → ℝ := fun Z ω a ↦ Z ω (Sum.inr a)
  have hm0 : ∀ r, vecMean μ (inl4 (Y r)) = 0 := fun r ↦ funext fun a ↦ by
    rw [vecMean_apply]; simpa [vecMean_apply] using congr_fun (hmom r).2.1 (Sum.inl a)
  have hm1 : ∀ r, vecMean μ (inr1 (Y r)) = 0 := fun r ↦ funext fun a ↦ by
    rw [vecMean_apply]; simpa [vecMean_apply] using congr_fun (hmom r).2.1 (Sum.inr a)
  have hcovL : ∀ (r : Fin 5) (c : Fin 4 → ℝ),
      (∀ a, diagFam r (Sum.inl a) = c a) → vecCov μ (inl4 (Y r)) = Matrix.diagonal c :=
    fun r c hc ↦ by
      ext a b; rw [vecCov_apply]
      have hij := congr_fun (congr_fun (hmom r).2.2 (Sum.inl a)) (Sum.inl b)
      rw [vecCov_apply] at hij
      by_cases hab : a = b
      · subst hab; simpa [inl4, covFam, hc] using hij
      · have hne : (Sum.inl a : Fin 4 ⊕ Fin 1) ≠ Sum.inl b := fun h ↦ hab (Sum.inl.inj h)
        simpa [inl4, covFam, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hne]
          using hij
  have hcovR : ∀ (r : Fin 5) (c : Fin 1 → ℝ),
      (∀ a, diagFam r (Sum.inr a) = c a) → vecCov μ (inr1 (Y r)) = Matrix.diagonal c :=
    fun r c hc ↦ by
      ext a b; rw [vecCov_apply]
      have hij := congr_fun (congr_fun (hmom r).2.2 (Sum.inr a)) (Sum.inr b)
      rw [vecCov_apply] at hij; cases Subsingleton.elim a b
      simpa [inr1, covFam, hc] using hij
  exact ⟨Ω, mΩ, μ, hμ, inl4 (Y 0), inl4 (Y 1), inr1 (Y 2), inr1 (Y 3), inl4 (Y 4),
    fun a ↦ (hmom 0).1 (Sum.inl a), fun a ↦ (hmom 1).1 (Sum.inl a),
    fun a ↦ (hmom 2).1 (Sum.inr a), fun a ↦ (hmom 3).1 (Sum.inr a),
    fun a ↦ (hmom 4).1 (Sum.inl a), hm0 0, hm0 1, hm1 2, hm1 3, hm0 4,
    hcovL 0 dU (fun _ ↦ rfl), hcovL 1 vU (fun _ ↦ rfl), hcovR 2 dD (fun _ ↦ rfl),
    hcovR 3 vD (fun _ ↦ rfl), hcovL 4 dW (fun _ ↦ rfl),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inl b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inr b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inr b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inl b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inr b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inr b),
    fun a b ↦ hunc (by decide) (Sum.inl a) (Sum.inl b),
    fun a b ↦ hunc (by decide) (Sum.inr a) (Sum.inl b),
    fun a b ↦ hunc (by decide) (Sum.inr a) (Sum.inl b)⟩

private lemma pendulumA_stein_algebra {Ac Z : Matrix (Fin 4) (Fin 4) ℝ}
    (hZ : Z.PosDef) (hStein : Acᵀ * Z * Ac - Z = -1) :
    (pendulumAᵀ * Z * pendulumA - Acᵀ * Z * Ac) 0 0 = 1 ∧ (∀ i : Fin 4, 1 ≤ Z i i) ∧
    ∀ x : Fin 4 → ℝ, (Ac *ᵥ x) ⬝ᵥ (Z *ᵥ (Ac *ᵥ x)) = x ⬝ᵥ (Z *ᵥ x) - x ⬝ᵥ x := by
  have hAc_eq : Acᵀ * Z * Ac = Z - 1 := by
    calc Acᵀ * Z * Ac = (Acᵀ * Z * Ac - Z) + Z := by abel
      _ = -1 + Z := by rw [hStein]
      _ = Z - 1 := by abel
  have hA0 : ∀ i : Fin 4, pendulumA i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [pendulumA_def]
  have hAZA00 : (pendulumAᵀ * Z * pendulumA) 0 0 = Z 0 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, hA0]
  have hAc_psd : (Acᵀ * Z * Ac).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hZ.posSemidef.mul_mul_conjTranspose_same Acᵀ
  refine ⟨by rw [Matrix.sub_apply, hAZA00, hAc_eq, Matrix.sub_apply, Matrix.one_apply_eq]; ring,
    fun i ↦ ?_, fun x ↦ ?_⟩
  · have hdiag : 0 ≤ (Acᵀ * Z * Ac) i i := hAc_psd.diag_nonneg
    have hi := congr_fun (congr_fun hAc_eq i) i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hi; linarith
  · rw [← quadLyapunov_def, quadLyapunov_mulVec, hAc_eq, quadLyapunov_def, Matrix.sub_mulVec,
      dotProduct_sub, Matrix.one_mulVec]

/-- On the four-dimensional inverted-pendulum plant `(pendulumA, pendulumB)` with its stabilizing
LQR gain, substituting $\hat{u}^d = u^d + e^d$ with nonzero downlink prediction error $e^d = [1]$
into `plantNextState` differs from `openLoopNextState` by $2 B_i e^d \ne 0$. -/
theorem pendulum_regime_sign_discrepancy :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (Φ : Matrix (Fin 1) (Fin 4) ℝ) (ed : Fin 1 → ℝ),
      Matrix.IsStabilizingDARE pendulumA pendulumB 1 1 P ∧ P.PosDef ∧
      Φ = Matrix.lqrGain pendulumA pendulumB 1 P ∧ ed ≠ 0 ∧
      plantNextState pendulumA pendulumB pendulumInitState
          (actuatorAction 0
            (lqrAction Φ (controllerState 0 pendulumInitState pendulumInitState) + 0)
            (lqrAction Φ (controllerState 0 pendulumInitState pendulumInitState) + ed)) 0 ≠
        openLoopNextState pendulumA pendulumB Φ pendulumInitState pendulumInitState ed 0 := by
  obtain ⟨⟨P, hP_dare, -⟩, hP_props⟩ := pendulum_existsUnique_unitWeight_stabilizingDARE_and_stein
  obtain ⟨hP_pos, -⟩ := hP_props P hP_dare
  let Φ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.lqrGain pendulumA pendulumB 1 P
  refine ⟨P, Φ, ![1], hP_dare, hP_pos, rfl, fun h ↦ by simpa using congr_fun h 0, fun heq ↦ ?_⟩
  have hsub := plantNextState_actuatorAction_sub_regimeNextState pendulumA pendulumB Φ 0 0
    pendulumInitState pendulumInitState pendulumInitState 0 ![1] 0
  rw [regimeNextState_zero_zero, heq, sub_self] at hsub
  have h0 := congr_fun hsub 0
  simp [pendulumB_def] at h0

/-- **End-to-end multi-system inverted-pendulum joint intended-domain non-vacuity**:
for any nonempty finite control-system index type `m` (including $M = 2$ and $M = 20$), there
exist a probability space $(\Omega, \mu)$, the stabilizing LQR and Stein matrices
$(P, \Phi, A^c, \mathcal{Z})$ of `(pendulumA, pendulumB)`, strict contraction factor
$\zeta \in (0, 1)$, full-rank channels $H^u \in \mathbb{R}^{4 \times 4}$ and
$H^d \in \mathbb{R}^{1 \times 1}$, strictly ordered diagonal GPR and MMSE error covariances
$\mathcal{J}^u \succ V^u \succ 0$ and $\mathcal{J}^d \succ V^d \succ 0$ with
$\mathcal{J}^u = \mathrm{gprPredCovDiag}(d^u)$, $\mathcal{J}^d = \mathrm{gprPredCovDiag}(d^d)$,
$V^u = \mathrm{mmseErrorCov}(100, \mathcal{J}^u, H^u, 1/100)$, and
$V^d = \mathrm{mmseErrorCov}(100, \mathcal{J}^d, H^d, 1/100)$, positive variance gains, Gaussian
$L^2(\mu)$ step noises, nonzero state predictions, and active non-idle schedules and powers
jointly satisfying `IsP1Feasible`, repaired `IsP2Feasible`, and `p43JointObj` optimality. -/
theorem pendulum_network_joint_nonvacuity (m : Type*) [Fintype m] [Nonempty m] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Matrix (Fin 4) (Fin 4) ℝ) (Φ : Matrix (Fin 1) (Fin 4) ℝ)
      (Ac Z Ju Vu W Hu : Matrix (Fin 4) (Fin 4) ℝ)
      (Jd Vd Hd : Matrix (Fin 1) (Fin 1) ℝ) (dU : Fin 4 → ℝ) (dD : Fin 1 → ℝ)
      (ζ : ℝ) (xHat : m → ℕ → Fin 4 → ℝ)
      (eu vu : Ω → Fin 4 → ℝ) (ed vd : Ω → Fin 1 → ℝ) (w : Ω → Fin 4 → ℝ)
      (αu αd Pu Pd : m → ℕ → ℝ),
      IsOpenLoopUnstable pendulumA ∧ ¬ pendulumA.IsSchurStable ∧
      Matrix.IsControllable pendulumA pendulumB ∧
      Matrix.IsStabilizingDARE pendulumA pendulumB 1 1 P ∧ P.PosDef ∧
      Φ = Matrix.lqrGain pendulumA pendulumB 1 P ∧
      Ac = closedLoopMatrix pendulumA pendulumB Φ ∧ Ac.IsSchurStable ∧
      (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef ∧
      Hu.det ≠ 0 ∧ Hd.det ≠ 0 ∧ 0 < ‖Hu‖ ^ 2 ∧ 0 < ‖Hd‖ ^ 2 ∧
      ζ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i k, xHat i (k + 1) ≠ 0) ∧
      Ju = gprPredCovDiag dU ∧ Jd = gprPredCovDiag dD ∧
      Vu = mmseErrorCov 100 Ju Hu (1 / 100) ∧ Vd = mmseErrorCov 100 Jd Hd (1 / 100) ∧
      Ju.PosDef ∧ Vu.PosDef ∧ (Ju - Vu).PosDef ∧
      Jd.PosDef ∧ Vd.PosDef ∧ (Jd - Vd).PosDef ∧ W.PosDef ∧
      0 < ulVarianceGain pendulumA pendulumB Φ Z Ju Vu ∧
      0 < dlVarianceGain pendulumB Z Jd Vd ∧
      IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w ∧
      (∀ k, ∑ i, αu i (k + 1) = 1 ∧ ∑ i, αd i (k + 1) = 1) ∧
      IsP1Feasible (fun _ ↦ pendulumA) (fun _ ↦ pendulumB) (fun _ ↦ Φ) (fun _ ↦ Z)
        (fun _ ↦ ζ) 100 100 1 1 (1 / 100) (fun _ _ ↦ Hu) (fun _ _ ↦ Hd) xHat
        (fun _ _ ↦ Ju) (fun _ _ ↦ Vu) (fun _ _ ↦ Jd) (fun _ _ ↦ Vd) (fun _ ↦ W) αu αd Pu Pd ∧
      IsP2Feasible 100 100 1 1 (1 / 100) (fun _ _ ↦ Hu) (fun _ _ ↦ Hd)
        (fun i k ↦ repairedUlThreshold pendulumA pendulumB Φ Z ζ (xHat i k) Ju Vu Jd W)
        (fun i k ↦ repairedDlThreshold pendulumA pendulumB Φ Z ζ (xHat i k) Ju Jd Vd W)
        (fun i k ↦ repairedCoupledThreshold pendulumA pendulumB Φ Z ζ (xHat i k) Ju Vu Jd Vd W)
        αu αd Pu Pd ∧
      (∀ αu' αd' Pu' Pd' : m → ℝ,
        IsBinarySchedule αu' → IsAtMostOneScheduled αu' →
        IsBinarySchedule αd' → IsAtMostOneScheduled αd' →
        (∀ i, Pu' i ≤ 100 ∧ 1 ≤ channelSNR (Pu' i) Hu (1 / 100)) →
        (∀ i, Pd' i ≤ 100 ∧ 1 ≤ channelSNR (Pd' i) Hd (1 / 100)) →
        p43JointObj (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2)
            (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun i ↦ repairedUlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd W)
            (fun i ↦ repairedDlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Jd Vd W)
            (fun i ↦ repairedCoupledThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd Vd W)
            (fun _ ↦ Hu) (fun _ ↦ Hd) (1 / 100) 1 1
            (fun i ↦ αu i 1) (fun i ↦ αd i 1) (fun i ↦ Pu i 1) (fun i ↦ Pd i 1) ≤
          p43JointObj (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2)
            (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun i ↦ repairedUlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd W)
            (fun i ↦ repairedDlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Jd Vd W)
            (fun i ↦ repairedCoupledThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd Vd W)
            (fun _ ↦ Hu) (fun _ ↦ Hd) (1 / 100) 1 1 αu' αd' Pu' Pd') := by
  classical
  obtain ⟨⟨P, hP_dare, -⟩, hP_props⟩ := pendulum_existsUnique_unitWeight_stabilizingDARE_and_stein
  obtain ⟨hP_pos, hAc_schur, ⟨Z, ⟨hStein, hZ_pos⟩, -⟩⟩ := hP_props P hP_dare
  let Φ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.lqrGain pendulumA pendulumB 1 P
  let Ac : Matrix (Fin 4) (Fin 4) ℝ := closedLoopMatrix pendulumA pendulumB Φ
  obtain ⟨hM00, hZ_ge, hAc_quad⟩ := pendulumA_stein_algebra hZ_pos hStein
  let M : Matrix (Fin 4) (Fin 4) ℝ := pendulumAᵀ * Z * pendulumA - Acᵀ * Z * Ac
  let N : Matrix (Fin 4) (Fin 4) ℝ := (pendulumB * Φ)ᵀ * Z * (pendulumB * Φ)
  have hN_psd : N.PosSemidef := by
    simpa [N, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hZ_pos.posSemidef.mul_mul_conjTranspose_same (pendulumB * Φ)ᵀ
  let j₀ : ℝ := max 2 (2 + |M 1 1 + M 2 2 + M 3 3| + N.trace)
  have hj₀_ge : 2 ≤ j₀ := le_max_left _ _
  let dU : Fin 4 → ℝ := ![j₀, 1, 1, 1]
  have hdU_pos : ∀ a : Fin 4, 0 < dU a := fun a ↦ by fin_cases a <;> simp [dU]; linarith
  let vU : Fin 4 → ℝ := fun a ↦ dU a * (1 / 100) / (100 * dU a + 1 / 100)
  have hvU_pos : ∀ a : Fin 4, 0 < vU a := fun a ↦
    div_pos (mul_pos (hdU_pos a) (by norm_num)) (by linarith [hdU_pos a])
  have hvU_le1 : ∀ a : Fin 4, vU a ≤ 1 := fun a ↦
    div_le_one_of_le₀ (by linarith [hdU_pos a]) (by linarith [hdU_pos a])
  have hdU_sub : ∀ a : Fin 4, 0 < dU a - vU a := fun a ↦ by
    have hlt : vU a < dU a :=
      (div_lt_iff₀ (by linarith [hdU_pos a])).mpr (by nlinarith [hdU_pos a])
    linarith
  let Ju : Matrix (Fin 4) (Fin 4) ℝ := gprPredCovDiag dU
  let Hu : Matrix (Fin 4) (Fin 4) ℝ := 1
  let Vu : Matrix (Fin 4) (Fin 4) ℝ := mmseErrorCov 100 Ju Hu (1 / 100)
  have hVu_eq : Vu = Matrix.diagonal vU := by
    dsimp only [Vu, Ju, Hu, vU]; rw [gprPredCovDiag_def]
    exact mmseErrorCov_diagonal_one (by norm_num) (by norm_num) (fun a ↦ (hdU_pos a).le)
  have hJu_sub : Ju - Vu = Matrix.diagonal (fun a ↦ dU a - vU a) := by
    rw [hVu_eq]; ext a b; by_cases hab : a = b <;> simp [Ju, gprPredCovDiag_def, hab]
  let dD : Fin 1 → ℝ := ![2]
  let vD : Fin 1 → ℝ := fun a ↦ dD a * (1 / 100) / (100 * dD a + 1 / 100)
  have hdD_pos : ∀ a : Fin 1, 0 < dD a := fun a ↦ by fin_cases a; simp [dD]
  have hvD_pos : ∀ a : Fin 1, 0 < vD a := fun a ↦ by fin_cases a; simp [vD, dD]; norm_num
  have hdD_sub : ∀ a : Fin 1, 0 < dD a - vD a := fun a ↦ by fin_cases a; simp [vD, dD]; norm_num
  let Jd : Matrix (Fin 1) (Fin 1) ℝ := gprPredCovDiag dD
  let Hd : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Vd : Matrix (Fin 1) (Fin 1) ℝ := mmseErrorCov 100 Jd Hd (1 / 100)
  have hVd_eq : Vd = Matrix.diagonal vD := by
    dsimp only [Vd, Jd, Hd, vD]; rw [gprPredCovDiag_def]
    exact mmseErrorCov_diagonal_one (by norm_num) (by norm_num) (fun a ↦ (hdD_pos a).le)
  have hJd_sub : Jd - Vd = Matrix.diagonal (fun a ↦ dD a - vD a) := by
    rw [hVd_eq]; ext a b; by_cases hab : a = b <;> simp [Jd, gprPredCovDiag_def, hab]
  let dW : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hdW_pos : ∀ a : Fin 4, 0 < dW a := fun a ↦ by fin_cases a <;> simp [dW]
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal dW
  obtain ⟨Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hNoise_raw⟩ := exists_gaussian_five_diag
    (fun a ↦ (hdU_pos a).le) (fun a ↦ (hvU_pos a).le) (fun a ↦ (hdD_pos a).le)
    (fun a ↦ (hvD_pos a).le) (fun a ↦ (hdW_pos a).le)
  have hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w := by
    simpa [Ju, Jd, gprPredCovDiag_def, hVu_eq, hVd_eq] using hNoise_raw
  have hgU : 0 < ulVarianceGain pendulumA pendulumB Φ Z Ju Vu := by
    have htrM : (M * Ju).trace = j₀ + (M 1 1 + M 2 2 + M 3 3) := by
      have hm0 : M 0 0 = 1 := hM00
      simp only [Ju, dU, gprPredCovDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hm0]
      ring
    have htrN : (N * Vu).trace ≤ N.trace := by
      rw [hVu_eq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right hN_psd.diag_nonneg (hvU_le1 a)
    change 0 < (M * Ju).trace - (N * Vu).trace
    linarith [le_max_right 2 (2 + |M 1 1 + M 2 2 + M 3 3| + N.trace),
      neg_abs_le (M 1 1 + M 2 2 + M 3 3)]
  have hgD : 0 < dlVarianceGain pendulumB Z Jd Vd := by
    have hB1_ne : pendulumB *ᵥ (![1] : Fin 1 → ℝ) ≠ 0 := by
      intro h; have h0 := congr_fun h 0; simp [pendulumB_def, Matrix.mulVec, dotProduct] at h0
    have hBZB : (pendulumBᵀ * Z * pendulumB) 0 0 =
        quadLyapunov Z (pendulumB *ᵥ (![1] : Fin 1 → ℝ)) := by
      rw [quadLyapunov_mulVec, quadLyapunov_def]
      simp [Matrix.mulVec, dotProduct]
    change 0 < (pendulumBᵀ * Z * pendulumB * (Jd - Vd)).trace
    rw [hJd_sub]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_one]
    exact mul_pos (hBZB ▸ quadLyapunov_pos hZ_pos hB1_ne) (hdD_sub 0)
  let ζ : ℝ := 1 - 1 / (2 * Z 0 0)
  have hZ00_ge1 : 1 ≤ Z 0 0 := hZ_ge 0
  have hζ_mem : ζ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hhalf_pos : 0 < 1 / (2 * Z 0 0) := div_pos zero_lt_one (by linarith)
    have hhalf_le : 1 / (2 * Z 0 0) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    exact ⟨by dsimp [ζ]; linarith, by dsimp [ζ]; linarith⟩
  let Cnoise : ℝ := ((pendulumAᵀ * Z * pendulumA - ζ • Z) * Ju).trace +
    (pendulumBᵀ * Z * pendulumB * Jd).trace + (Z * W).trace
  let R : ℝ := max 1 (2 * |Cnoise| + 2)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let xVec : Fin 4 → ℝ := ![R, 0, 0, 0]
  have hxVec_ne : xVec ≠ 0 := by intro h; have h0 := congr_fun h 0; simp [xVec] at h0; linarith
  have hnum_nonpos : repairedStabilityNumerator pendulumA pendulumB Φ Z ζ xVec Ju Jd W ≤ 0 := by
    have hx_dot : xVec ⬝ᵥ xVec = R ^ 2 := by simp [xVec, dotProduct, Fin.sum_univ_four]; ring
    have hx_Z : quadLyapunov Z xVec = Z 0 0 * R ^ 2 := by
      simp [quadLyapunov_def, xVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hx_drift :
        sqrtWeightedNormSq Z (Ac *ᵥ xVec) - ζ * sqrtWeightedNormSq Z xVec = -(1 / 2) * R ^ 2 := by
      rw [sqrtWeightedNormSq_eq_quadLyapunov hZ_pos.posSemidef,
        sqrtWeightedNormSq_eq_quadLyapunov hZ_pos.posSemidef, quadLyapunov_def,
        hAc_quad xVec, ← quadLyapunov_def, hx_Z, hx_dot]
      have hZ00_ne : Z 0 0 ≠ 0 := by linarith
      dsimp [ζ]; field_simp [hZ00_ne]; ring
    rw [repairedStabilityNumerator_def]
    linarith [hx_drift, show R ≤ R ^ 2 by nlinarith, le_max_right 1 (2 * |Cnoise| + 2),
      le_abs_self Cnoise]
  have hHu_norm : ‖Hu‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_eq]; simp [Hu, Matrix.one_apply]
  have hHd_norm : ‖Hd‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq]; simp [Hd]
  let xHat : m → ℕ → Fin 4 → ℝ := fun _ _ ↦ xVec
  let mu : m → ℝ := fun i ↦ repairedUlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd W
  let md : m → ℝ := fun i ↦ repairedDlThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Jd Vd W
  let mc : m → ℝ :=
    fun i ↦ repairedCoupledThreshold pendulumA pendulumB Φ Z ζ (xHat i 1) Ju Vu Jd Vd W
  let PuStar : m → ℝ := fun _ ↦ optimalTxPower 1 1 (1 / 100) Hu 100
  let PdStar : m → ℝ := fun _ ↦ optimalTxPower 1 1 (1 / 100) Hd 100
  let Q1Star : m → ℝ := fun i ↦ qWeight1 (qS1 1 1 2) 1 (PuStar i)
  let Q2Star : m → ℝ := fun i ↦ qWeight2 (qC1 1 1 2) 1 (PdStar i)
  let αStar := exactOptimalSchedule Q1Star Q2Star (fun _ : m ↦ qWeight3 1)
  have hmin := p43Obj_joint_global_min (m := m)
    (Qβu := fun _ ↦ 1) (Qβd := fun _ ↦ 1) (QPu := fun _ ↦ 1) (QPd := fun _ ↦ 1)
    (QCu := fun _ ↦ 2) (QCd := fun _ ↦ 2) (QC := fun _ ↦ 1)
    (βuPrev := fun _ ↦ 1) (βdPrev := fun _ ↦ 1) (mu := mu) (md := md) (mc := mc)
    (Hu := fun _ ↦ Hu) (Hd := fun _ ↦ Hd) (snrThU := 1) (snrThD := 1) (N₀ := 1 / 100)
    (PmaxU := 100) (PmaxD := 100) zero_le_one zero_le_one (by norm_num)
    (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    (fun _ ↦ by rw [hHu_norm]; norm_num) (fun _ ↦ by rw [hHd_norm]; norm_num)
    (fun _ ↦ zero_le_one)
  have hQ1_val : ∀ i : m, Q1Star i = -1199 / 400 := fun _ ↦ by
    change (-1 * 1 - 2) + 1 * (if (0 : ℝ) ≤ 1 then 1 * (1 / 100) / ‖Hu‖ ^ 2 else 100) =
      -1199 / 400
    rw [hHu_norm]; norm_num
  have hQ2_val : ∀ i : m, Q2Star i = -299 / 100 := fun _ ↦ by
    change (-1 * 1 - 2) + 1 * (if (0 : ℝ) ≤ 1 then 1 * (1 / 100) / ‖Hd‖ ^ 2 else 100) =
      -299 / 100
    rw [hHd_norm]; norm_num
  have hQ3_val : qWeight3 1 = -1 := by change -(1 : ℝ) = -1; norm_num
  let j₃ : m := argminIndex (fun i : m ↦ Q1Star i + Q2Star i + qWeight3 1)
  have hαStar_eq : αStar = (unitSchedule j₃, unitSchedule j₃) := by
    simp only [αStar, exactOptimalSchedule_def, paperActiveSchedule_def, j₃, hQ1_val, hQ2_val,
      hQ3_val]
    norm_num
  let αu : m → ℕ → ℝ := fun i _ ↦ αStar.1 i
  let αd : m → ℕ → ℝ := fun i _ ↦ αStar.2 i
  let Pu : m → ℕ → ℝ := fun i _ ↦ PuStar i
  let Pd : m → ℕ → ℝ := fun i _ ↦ PdStar i
  have hcoupl : ∀ i k, αd i (k + 1) = αu i (k + 1) := fun i _ ↦ by simp [αu, αd, hαStar_eq]
  have hunit_sum : ∑ i : m, unitSchedule j₃ i = 1 := by
    change ∑ i : m, (if i = j₃ then (1 : ℝ) else 0) = 1; simp
  have hsum_one : ∀ k, ∑ i, αu i (k + 1) = 1 ∧ ∑ i, αd i (k + 1) = 1 := fun _ ↦ by
    simp [αu, αd, hαStar_eq, hunit_sum]
  have hunit_nn : ∀ i : m, 0 ≤ unitSchedule j₃ i := fun i ↦ by
    change 0 ≤ (if i = j₃ then (1 : ℝ) else 0); split_ifs <;> norm_num
  have hP1 : IsP1Feasible (fun _ ↦ pendulumA) (fun _ ↦ pendulumB) (fun _ ↦ Φ) (fun _ ↦ Z)
      (fun _ ↦ ζ) 100 100 1 1 (1 / 100) (fun _ _ ↦ Hu) (fun _ _ ↦ Hd) xHat
      (fun _ _ ↦ Ju) (fun _ _ ↦ Vu) (fun _ _ ↦ Jd) (fun _ _ ↦ Vd) (fun _ ↦ W) αu αd Pu Pd := by
    refine ⟨fun i _ ↦ ⟨(hmin.2.2.2.2.1 i).1, (hmin.2.2.2.2.1 i).2.1⟩,
      fun i _ ↦ ⟨(hmin.2.2.2.2.2.1 i).1, (hmin.2.2.2.2.2.1 i).2.1⟩,
      fun i _ ↦ (hmin.2.2.2.2.1 i).2.2,
      fun i _ ↦ (hmin.2.2.2.2.2.1 i).2.2,
      fun _ ↦ hmin.1, fun _ ↦ hmin.2.1, fun _ ↦ hmin.2.2.1, fun _ ↦ hmin.2.2.2.1, fun i k ↦ ?_⟩
    have hSu : 1 ≤ channelSNR (Pu i (k + 1)) Hu (1 / 100) := (hmin.2.2.2.2.1 i).2.2
    have hSd : 1 ≤ channelSNR (Pd i (k + 1)) Hd (1 / 100) := (hmin.2.2.2.2.2.1 i).2.2
    rw [txIndicator_channelSNR_eq_of_ge _ _ _ hSu, txIndicator_channelSNR_eq_of_ge _ _ _ hSd]
    have hαu_nn : 0 ≤ αu i (k + 1) := by simpa [αu, hαStar_eq] using hunit_nn i
    have hαd_nn : 0 ≤ αd i (k + 1) := by simpa [αd, hαStar_eq] using hunit_nn i
    have hopen := openLoopLyapunovExp_sub_eq_repairedStabilityNumerator
      pendulumA pendulumB Φ Z ζ xVec Ju Jd W
    dsimp [xHat]; linarith [mul_nonneg hαu_nn hgU.le, mul_nonneg hαd_nn hgD.le]
  have hP2 := isP2Feasible_repaired_of_isP1Feasible_coupled
    (fun _ ↦ pendulumA) (fun _ ↦ pendulumB) (fun _ ↦ Φ) (fun _ ↦ Z) (fun _ ↦ ζ)
    100 100 1 1 (1 / 100) (fun _ _ ↦ Hu) (fun _ _ ↦ Hd) xHat
    (fun _ _ ↦ Ju) (fun _ _ ↦ Vu) (fun _ _ ↦ Jd) (fun _ _ ↦ Vd) (fun _ ↦ W)
    hcoupl (fun _ _ ↦ hgU) (fun _ _ ↦ hgD) hP1
  exact ⟨Ω, mΩ, μ, hμ, P, Φ, Ac, Z, Ju, Vu, W, Hu, Jd, Vd, Hd, dU, dD, ζ, xHat,
    eu, vu, ed, vd, w, αu, αd, Pu, Pd,
    isOpenLoopUnstable_pendulumA, not_isSchurStable_pendulumA, isControllable_pendulum,
    hP_dare, hP_pos, rfl, rfl, hAc_schur, hStein, hZ_pos,
    by simp [Hu], by simp [Hd], by linarith, by linarith,
    hζ_mem, fun _ _ ↦ hxVec_ne, rfl, rfl, rfl, rfl,
    by simpa [Ju, gprPredCovDiag_def] using posDef_diagonal_of_pos hdU_pos,
    hVu_eq ▸ posDef_diagonal_of_pos hvU_pos,
    hJu_sub ▸ posDef_diagonal_of_pos hdU_sub,
    by simpa [Jd, gprPredCovDiag_def] using posDef_diagonal_of_pos hdD_pos,
    hVd_eq ▸ posDef_diagonal_of_pos hvD_pos,
    hJd_sub ▸ posDef_diagonal_of_pos hdD_sub, posDef_diagonal_of_pos hdW_pos,
    hgU, hgD, hNoise, hsum_one, hP1, hP2,
    fun αu' αd' Pu' Pd' hbu hsu hbd hsd hPu' hPd' ↦
      hmin.2.2.2.2.2.2 αu' αd' Pu' Pd' hbu hsu hbd hsd hPu' hPd'⟩

end Papers.arxiv_2101_11647
