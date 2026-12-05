module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.Defs
public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Algebra.Group.AddChar

/-! # Static Martin–Siggia–Rose Field Theory for Disordered Driven Diffusion
Appendix A (`supp.tex`, Cocconi–Salbreux–Pruessner, `arXiv:2109.05288v2`, 2021):
1D master equation and local current; summation by parts, Gaussian noise
(`integral_cexp_I_sum_noise_pi_sq`), ghosts, and shifted couplings; 1D DFT, propagators, and
tree-level correlators (Errata #3, #7.1); $d$-dim lattice DFT, $d_c = 2$, correlated noise, and
spectral tensor (Errata #7.2, `erratum_zero_mode_negative_eta` / #7.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2109_05288
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Matrix NNReal RealInnerProductSpace InnerProductSpace Topology
open AddChar (dft zmodAddEquiv dft_add dft_sub dft_smul dft_translate dft_apply dftInv_dft
  dftInv_apply sum_eq_ite inv_apply_eq_conj map_neg_eq_inv map_add_eq_mul)
open Finset (sum_congr sum_add_distrib sum_sub_distrib mul_sum sum_mul sum_comm prod_eq_single)
open Complex (I I_sq ofReal ofReal_mul ofReal_sum ofReal_re re_sum re_ofReal_mul conj_ofReal)

/-! ### 1. Antisymmetric Rate Decomposition, Master Equation, and Local Current -/
/-- Right-hand side of the 1D ring master equation at site `i : ZMod N`. -/
def ringMasterRHS {N : ℕ} [NeZero N] (wFwd wBwd φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ j : ZMod N, (φ j * ringJumpRate wFwd wBwd j i - φ i * ringJumpRate wFwd wBwd i j)
/-- Definitional expansion of `ringMasterRHS`. -/
theorem ringMasterRHS_def {N : ℕ} [NeZero N] (wFwd wBwd φ : ZMod N → ℝ) (i : ZMod N) :
    ringMasterRHS wFwd wBwd φ i = ∑ j : ZMod N, (φ j * ringJumpRate wFwd wBwd j i - φ i *
      ringJumpRate wFwd wBwd i j) := by rfl
/-- Discrete continuity equation on `ZMod N`: `ringMasterRHS = -(J_{i,i+1} - J_{i-1,i})`. -/
theorem ringMasterRHS_eq_neg_bondCurrent_diff {N : ℕ} [NeZero N] (wFwd wBwd φ : ZMod N → ℝ)
    (i : ZMod N) : ringMasterRHS wFwd wBwd φ i = -(ringBondCurrent wFwd wBwd φ i -
      ringBondCurrent wFwd wBwd φ (i - 1)) := by
  rw [ringMasterRHS_def, ringBondCurrent_apply, ringBondCurrent_apply, sub_add_cancel]
  have h1 (j : ZMod N) : i = j + 1 ↔ j = i - 1 := eq_comm.trans eq_sub_iff_add_eq.symm
  have h2 (j : ZMod N) : φ j * ringJumpRate wFwd wBwd j i - φ i * ringJumpRate wFwd wBwd i j =
      (if j = i - 1 then φ j * wFwd j - φ i * wBwd j else 0) + (if j = i + 1 then φ j * wBwd i -
        φ i * wFwd i else 0) :=
    if hji : j = i then by rw [hji, sub_self]; simp [(h1 i).symm]; split_ifs <;> ring
    else by simp only [ringJumpRate_apply, hji, Ne.symm hji, ite_false, h1]; split_ifs <;> ring
  simp_rw [h2, sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
/-- Any jump-invariant finite measure on `ZMod N` satisfies `ringMasterRHS = 0`. -/
theorem IsJumpInvariant.ringMasterRHS_eq_zero {N : ℕ} [NeZero N] {μ : Measure (ZMod N)}
    [IsFiniteMeasure μ] {wFwd wBwd : ZMod N → ℝ} (hμ : IsJumpInvariant μ (ringJumpRate wFwd
      wBwd)) (i : ZMod N) : ringMasterRHS wFwd wBwd (fun j ↦ μ.real {j}) i = 0 := by
  rw [ringMasterRHS_def, sum_sub_distrib, ← mul_sum, hμ.sum_measureReal_mul_eq, sub_self]
/-- Symmetric/antisymmetric master-equation decomposition (`ss_def_int`, `supp.tex`). -/
theorem ringMasterRHS_split {N : ℕ} [NeZero N] (h : ℝ) (δ ζ φ : ZMod N → ℝ) (i : ZMod N) :
    ringMasterRHS (fun j ↦ h + (δ j + ζ j)) (fun j ↦ h + (δ (j + 1) - ζ (j + 1))) φ i = h *
      ringDiscreteLaplacian φ i + (δ (i - 1) * φ (i - 1) + δ (i + 1) * φ (i + 1) - 2 * δ i * φ i)
      + (ζ (i - 1) * φ (i - 1) - ζ (i + 1) * φ (i + 1)) := by
  rw [ringMasterRHS_eq_neg_bondCurrent_diff, ringBondCurrent_apply, ringBondCurrent_apply,
    ringDiscreteLaplacian_apply, sub_add_cancel]; ring
/-- Antisymmetric master-equation identity (`eq:antsymm_assmp`, `ss_def`). -/
theorem ringMasterRHS_antisymm {N : ℕ} [NeZero N] (h : ℝ) (ζ φ : ZMod N → ℝ) (i : ZMod N) :
    ringMasterRHS (fun j ↦ h + ζ j) (fun j ↦ h - ζ (j + 1)) φ i = h * ringDiscreteLaplacian φ i
      - 2 * ringDiscreteDeriv (fun j ↦ ζ j * φ j) i := by
  rw [ringMasterRHS_eq_neg_bondCurrent_diff, ringBondCurrent_apply, ringBondCurrent_apply,
    ringDiscreteLaplacian_apply, ringDiscreteDeriv_apply, sub_add_cancel]; ring
/-- Symmetrized local average current equals midpoint of bond currents (`eq:curr_mean_def`). -/
theorem ringSymmLocalCurrent_eq_avg_bondCurrent {N : ℕ} (h : ℝ) (ζ φ : ZMod N → ℝ) (i : ZMod N) :
    ringSymmLocalCurrent h ζ φ i = (ringBondCurrent (fun j ↦ h + ζ j) (fun j ↦ h - ζ (j + 1))
      φ i + ringBondCurrent (fun j ↦ h + ζ j) (fun j ↦ h - ζ (j + 1)) φ (i - 1)) / 2 := by
  simp only [ringSymmLocalCurrent_apply, ringBondCurrent_apply, sub_add_cancel]; ring
/-- Derivative–Laplacian form of `ringSymmLocalCurrent` (1D `eq:id2_generald`). -/
theorem ringSymmLocalCurrent_eq_deriv_laplacian {N : ℕ} (h : ℝ) (ζ φ : ZMod N → ℝ) (i : ZMod N) :
    ringSymmLocalCurrent h ζ φ i = -h * ringDiscreteDeriv φ i + (1 / 2 : ℝ) *
      ringDiscreteLaplacian (fun j ↦ ζ j * φ j) i + 2 * ζ i * φ i := by
  rw [ringSymmLocalCurrent_apply, ringDiscreteDeriv_apply, ringDiscreteLaplacian_apply]; ring
/-- In 1D steady state (`ringMasterRHS = 0`), the bond current is spatially uniform. -/
theorem ringBondCurrent_const_of_steadyState {N : ℕ} [NeZero N] {wFwd wBwd φ : ZMod N → ℝ}
    (hss : ∀ k : ZMod N, ringMasterRHS wFwd wBwd φ k = 0) (i j : ZMod N) :
    ringBondCurrent wFwd wBwd φ i = ringBondCurrent wFwd wBwd φ j := by
  have hs (k) : ringBondCurrent wFwd wBwd φ (k + 1) = ringBondCurrent wFwd wBwd φ k :=
    (sub_eq_zero.mp (by simpa [ringMasterRHS_eq_neg_bondCurrent_diff] using hss (k + 1))).symm
  have hn (m : ℕ) : ringBondCurrent wFwd wBwd φ (j + m) = ringBondCurrent wFwd wBwd φ j := by
    induction m with | zero => simp | succ m ih => rw [Nat.cast_succ, ← add_assoc, hs, ih]
  simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hn (i - j).val
/-- In 1D antisymmetric steady state, `ringSymmLocalCurrent` equals the constant bond current. -/
theorem ringSymmLocalCurrent_eq_const_of_steadyState {N : ℕ} [NeZero N] {h : ℝ} {ζ φ : ZMod N → ℝ}
    (hss : ∀ k : ZMod N, ringMasterRHS (fun j ↦ h + ζ j) (fun j ↦ h - ζ (j + 1)) φ k = 0)
    (i j : ZMod N) : ringSymmLocalCurrent h ζ φ i = ringBondCurrent (fun k ↦ h + ζ k) (fun k ↦ h
      - ζ (k + 1)) φ j := by
  rw [ringSymmLocalCurrent_eq_avg_bondCurrent, ringBondCurrent_const_of_steadyState hss i j,
    ringBondCurrent_const_of_steadyState hss (i - 1) j]; ring
/-! ### 2. Summation by Parts, Gaussian Noise Integration, Ghosts, and Shifted Action -/
open ExteriorAlgebra (ι ι_sq_zero ι_add_mul_swap)
private lemma sum_zmod_shift_sub {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ZMod N →
    ZMod N → M) : ∑ i : ZMod N, f i (i - 1) = ∑ i : ZMod N, f (i + 1) i :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ fun i ↦ by rw [Equiv.subRight_apply, sub_add_cancel]
private lemma sum_zmod_shift_add {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ZMod N →
    ZMod N → M) : ∑ i : ZMod N, f i (i + 1) = ∑ i : ZMod N, f (i - 1) i :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by dsimp; rw [add_sub_cancel_right]
/-- Summation by parts on `ZMod N` for the antisymmetric drift term (`noise_integr`). -/
theorem sum_mul_antisymm_shift {N : ℕ} [NeZero N] (a b ζ : ZMod N → ℝ) : ∑ i : ZMod N, a i *
    (ζ (i - 1) * b (i - 1) - ζ (i + 1) * b (i + 1)) = ∑ i : ZMod N, ζ i * (a (i + 1) - a (i - 1))
    * b i := by
  simp_rw [mul_sub, sum_sub_distrib, sum_zmod_shift_sub (fun i j ↦ a i * (ζ j * b j)),
    sum_zmod_shift_add (fun i j ↦ a i * (ζ j * b j)), ← sum_sub_distrib]; congr 1; ext; ring
/-- Summation by parts on `ZMod N` for the symmetrized current term (`noise_integr`). -/
theorem sum_mul_symm_shift {N : ℕ} [NeZero N] (a b ζ : ZMod N → ℝ) : ∑ i : ZMod N, a i * (2 * ζ i
    * b i + ζ (i + 1) * b (i + 1) + ζ (i - 1) * b (i - 1)) = ∑ i : ZMod N, ζ i * (2 * a i + a (i +
    1) + a (i - 1)) * b i := by
  simp_rw [mul_add, sum_add_distrib, sum_zmod_shift_add (fun i j ↦ a i * (ζ j * b j)),
    sum_zmod_shift_sub (fun i j ↦ a i * (ζ j * b j)), ← sum_add_distrib]; congr 1; ext; ring
/-- Summation by parts for the Grassmann ghost coupling in an `R`-algebra. -/
theorem sum_ghost_antisymm_shift {N : ℕ} [NeZero N] {R A : Type*} [CommRing R] [Ring A] [Algebra
    R A] (ζ : ZMod N → R) (barξ ξ : ZMod N → A) : ∑ i : ZMod N, barξ i * (ζ (i - 1) • ξ (i - 1)
    - ζ (i + 1) • ξ (i + 1)) = ∑ i : ZMod N, ζ i • ((barξ (i + 1) - barξ (i - 1)) * ξ i) := by
  simp_rw [mul_sub, mul_smul_comm, sum_sub_distrib, sum_zmod_shift_sub (fun i j ↦ ζ j • (barξ i *
    ξ j)), sum_zmod_shift_add (fun i j ↦ ζ j • (barξ i * ξ j)), ← sum_sub_distrib, ← smul_sub,
    ← sub_mul]
/-- Real Gaussian noise integration (`noise_integr`, Laplace) via `mgf_id_gaussianReal`. -/
theorem integral_exp_sum_noise_pi {N : ℕ} [NeZero N] (lam : ℝ≥0) (F : ZMod N → ℝ) :
    ∫ ζ : ZMod N → ℝ, exp (∑ i : ZMod N, ζ i * F i) ∂(Measure.pi fun _ : ZMod N ↦ gaussianReal 0
      lam) = exp ((lam : ℝ) / 2 * ∑ i : ZMod N, F i ^ 2) := by
  simp_rw [exp_sum, fun i (ζ : ZMod N → ℝ) ↦ mul_comm (ζ i) (F i)]
  rw [integral_fintype_prod_eq_prod (f := fun i x ↦ exp (F i * x))]
  simp_rw [show ∀ i, ∫ x : ℝ, exp (F i * x) ∂(gaussianReal 0 lam) = exp ((lam : ℝ) * F i ^ 2 /
    2) from fun i ↦ by change mgf id _ _ = _; rw [mgf_id_gaussianReal]; simp, ← exp_sum,
    mul_sum]; congr 2; ext; ring
/-- Complex Gaussian noise integration (`noise_integr`, `I * F i`) via `charFun_gaussianReal`. -/
theorem integral_cexp_I_sum_noise_pi {N : ℕ} [NeZero N] (lam : ℝ≥0) (F : ZMod N → ℝ) :
    ∫ ζ : ZMod N → ℝ, Complex.exp (∑ i : ZMod N, I * (ζ i : ℂ) * (F i : ℂ))
      ∂(Measure.pi fun _ : ZMod N ↦ gaussianReal 0 lam) = Complex.exp (-((lam : ℂ) / 2) * ∑ i :
      ZMod N, (F i : ℂ) ^ 2) := by
  simp_rw [Complex.exp_sum, show ∀ i (ζ : ZMod N → ℝ), I * (ζ i : ℂ) * (F i : ℂ) = (F i : ℂ) *
    (ζ i : ℂ) * I by intros; ring]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ Complex.exp ((F i : ℂ) * (x : ℂ) * I))]
  simp_rw [show ∀ i, ∫ x : ℝ, Complex.exp ((F i : ℂ) * x * I) ∂(gaussianReal 0 lam) =
    Complex.exp (-((lam : ℂ) * (F i : ℂ) ^ 2 / 2)) from fun i ↦
    (by rw [← charFun_apply_real, charFun_gaussianReal]; simp), ← Complex.exp_sum, mul_sum]
  congr 2; ext; ring
/-- Squared imaginary-source form of `integral_cexp_I_sum_noise_pi` (`supp.tex`). -/
theorem integral_cexp_I_sum_noise_pi_sq {N : ℕ} [NeZero N] (lam : ℝ≥0) (F : ZMod N → ℝ) :
    ∫ ζ : ZMod N → ℝ, Complex.exp (∑ i : ZMod N, I * (ζ i : ℂ) * (F i : ℂ)) ∂(Measure.pi fun _ :
      ZMod N ↦ gaussianReal 0 lam) = Complex.exp (((lam : ℂ) / 2) * ∑ i : ZMod N, (I * (F i : ℂ))
      ^ 2) := by rw [integral_cexp_I_sum_noise_pi]; congr 1; simp [mul_pow]
/-- Normalized Lebesgue Gaussian path integral (`noise_integr`) for complex sources `c`. -/
theorem integral_cexp_gaussian_noise_lebesgue {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (c : ZMod N → ℂ) : ((2 * Real.pi * lam : ℂ) ^ (-(N : ℂ) / 2)) * ∫ ζ : ZMod N → ℝ, Complex.exp
      (-∑ i : ZMod N, (ζ i : ℂ) ^ 2 / (2 * lam) + ∑ i : ZMod N, c i * (ζ i : ℂ)) = Complex.exp
      (((lam : ℂ) / 2) * ∑ i : ZMod N, c i ^ 2) := by
  have hb : 0 < (((2 * lam)⁻¹ : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  simp_rw [show ∀ ζ : ZMod N → ℝ, -∑ i, (ζ i : ℂ) ^ 2 / (2 * lam) + ∑ i, c i * (ζ i : ℂ) =
    -(((2 * lam)⁻¹ : ℝ) : ℂ) * ∑ i, (ζ i : ℂ) ^ 2 + ∑ i, c i * (ζ i : ℂ) from fun _ ↦ by
      push_cast; simp only [div_eq_inv_mul, mul_sum, ← Finset.sum_neg_distrib, neg_mul],
    GaussianFourier.integral_cexp_neg_mul_sum_add hb c, ZMod.card,
    show (Real.pi : ℂ) / (((2 * lam)⁻¹ : ℝ) : ℂ) = 2 * Real.pi * lam by
      push_cast; rw [div_inv_eq_mul]; ring]
  rw [← mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast (by positivity : 0 < 2 * Real.pi *
    lam).ne'), neg_div, neg_add_cancel, Complex.cpow_zero, one_mul]; congr 1; push_cast
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
/-- Grassmann ghost field $\xi_i$ on `ZMod N`. -/
def ghostXi {N : ℕ} (i : ZMod N) : ExteriorAlgebra ℝ (ZMod N × Fin 2 → ℝ) :=
  ι ℝ (Pi.single (i, 0) 1)
/-- Definitional expansion of `ghostXi`. -/
theorem ghostXi_def {N : ℕ} (i : ZMod N) : ghostXi i = ι ℝ (Pi.single (i, 0) 1) := by rfl
/-- Grassmann conjugate ghost field $\bar{\xi}_i$ on `ZMod N`. -/
def ghostXiBar {N : ℕ} (i : ZMod N) : ExteriorAlgebra ℝ (ZMod N × Fin 2 → ℝ) :=
  ι ℝ (Pi.single (i, 1) 1)
/-- Definitional expansion of `ghostXiBar`. -/
theorem ghostXiBar_def {N : ℕ} (i : ZMod N) : ghostXiBar i = ι ℝ (Pi.single (i, 1) 1) := by rfl
/-- Anticommutation $\{\xi_i, \xi_j\} = 0$. -/
theorem ghostXi_anticomm {N : ℕ} (i j : ZMod N) :
    ghostXi i * ghostXi j + ghostXi j * ghostXi i = 0 := ι_add_mul_swap _ _
/-- Anticommutation $\{\bar{\xi}_i, \bar{\xi}_j\} = 0$. -/
theorem ghostXiBar_anticomm {N : ℕ} (i j : ZMod N) :
    ghostXiBar i * ghostXiBar j + ghostXiBar j * ghostXiBar i = 0 := ι_add_mul_swap _ _
/-- Anticommutation $\{\bar{\xi}_i, \xi_j\} = 0$. -/
theorem ghostXiBar_ghostXi_anticomm {N : ℕ} (i j : ZMod N) :
    ghostXiBar i * ghostXi j + ghostXi j * ghostXiBar i = 0 := ι_add_mul_swap _ _
/-- Grassmann nilpotency $\xi_i^2 = 0$. -/
theorem ghostXi_sq_zero {N : ℕ} (i : ZMod N) : ghostXi i ^ 2 = 0 := by
  rw [sq, ghostXi_def, ι_sq_zero]
/-- Grassmann nilpotency $\bar{\xi}_i^2 = 0$. -/
theorem ghostXiBar_sq_zero {N : ℕ} (i : ZMod N) : ghostXiBar i ^ 2 = 0 := by
  rw [sq, ghostXiBar_def, ι_sq_zero]
/-- Nilpotency of the site-wise bilinear ghost coupling (`supp.tex`). -/
theorem ghostBilinear_sq_zero {N : ℕ} (i : ZMod N) :
    ((ghostXiBar (i + 1) - ghostXiBar (i - 1)) * ghostXi i) ^ 2 = 0 := by
  rw [ghostXiBar_def, ghostXiBar_def, ghostXi_def, ← map_sub, sq, mul_assoc,
    ← mul_assoc (ι ℝ (Pi.single (i, 0) 1)), eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℝ)
      (Pi.single (i, 0) 1 : ZMod N × Fin 2 → ℝ) _)]; simp [mul_assoc]
/-- Eliminating quartic ghost interaction in the squared Gaussian exponent (`supp.tex`). -/
theorem ghostCoupling_sq_elim {N : ℕ} [NeZero N] (b : ZMod N → ℝ) :
    ∑ i : ZMod N, (algebraMap ℝ (ExteriorAlgebra ℝ (ZMod N × Fin 2 → ℝ)) (b i) + (ghostXiBar (i
      + 1) - ghostXiBar (i - 1)) * ghostXi i) ^ 2 = algebraMap ℝ (ExteriorAlgebra ℝ (ZMod N ×
      Fin 2 → ℝ)) (∑ i : ZMod N, b i ^ 2) + ∑ i : ZMod N, (2 * b i) • ((ghostXiBar (i + 1) -
      ghostXiBar (i - 1)) * ghostXi i) := by
  simp_rw [fun i ↦ Commute.add_sq (Algebra.commutes (b i) ((ghostXiBar (i + 1) - ghostXiBar
    (i - 1)) * ghostXi i)), ghostBilinear_sq_zero, add_zero, ← map_pow, two_mul (algebraMap ℝ _
    (b _)), add_mul, ← Algebra.smul_def, ← add_smul, ← two_mul, sum_add_distrib, map_sum]
/-- Bosonic coupling shift under $\phi_i \mapsto N^{-1} + \phi_i$ (`eq:int_action_shift`). -/
theorem shifted_interaction_site_expand {N : ℕ} (lam : ℝ) (tildeφ tildeJ φ : ZMod N → ℝ) (i :
    ZMod N) : (lam / 2) * (2 * ringDiscreteDeriv tildeφ i + (2 * tildeJ i + (1 / 2 : ℝ) *
    ringDiscreteLaplacian tildeJ i)) ^ 2 * ((N : ℝ)⁻¹ + φ i) ^ 2 = (2 * lam) *
    (ringDiscreteDeriv tildeφ i) ^ 2 * φ i ^ 2 + (2 * lam) * (tildeJ i) ^ 2 * φ i ^ 2 + (4 *
    lam) * tildeJ i * ringDiscreteDeriv tildeφ i * φ i ^ 2 + ((2 / (N : ℝ)) * (2 * lam)) *
    (ringDiscreteDeriv tildeφ i) ^ 2 * φ i + ((2 / (N : ℝ)) * (2 * lam)) * (tildeJ i) ^ 2 *
    φ i + ((2 / (N : ℝ)) * (4 * lam)) * tildeJ i * ringDiscreteDeriv tildeφ i * φ i + ((1 / (N :
    ℝ) ^ 2) * (2 * lam)) * (ringDiscreteDeriv tildeφ i) ^ 2 + ((1 / (N : ℝ) ^ 2) * (2 * lam)) *
    (tildeJ i) ^ 2 + ((1 / (N : ℝ) ^ 2) * (4 * lam)) * tildeJ i * ringDiscreteDeriv tildeφ i + 2
    * lam * ((1 / 4 : ℝ) * ringDiscreteLaplacian tildeJ i) * (2 * ringDiscreteDeriv tildeφ i + 2 *
    tildeJ i + (1 / 4 : ℝ) * ringDiscreteLaplacian tildeJ i) * ((N : ℝ)⁻¹ + φ i) ^ 2 := by ring
/-- Ghost coupling shift under $\phi_i \mapsto N^{-1} + \phi_i$ (`eq:int_action_shift`). -/
theorem shifted_ghost_site_expand {N : ℕ} (lam : ℝ) (tildeφ tildeJ φ : ZMod N → ℝ) (i : ZMod N) :
    let dBarXi := (1 / 2 : ℝ) • (ghostXiBar (i + 1) - ghostXiBar (i - 1))
    let g := (ghostXiBar (i + 1) - ghostXiBar (i - 1)) * ghostXi i
    (lam * ((2 * ringDiscreteDeriv tildeφ i + 2 * tildeJ i) * ((N : ℝ)⁻¹ + φ i))) • g = ((4 *
      lam) * tildeJ i * φ i + (4 * lam) * ringDiscreteDeriv tildeφ i * φ i + ((1 / (N : ℝ)) *
      (4 * lam) * tildeJ i + (1 / (N : ℝ)) * (4 * lam) * ringDiscreteDeriv tildeφ i)) • (dBarXi *
      ghostXi i) := by dsimp only; simp only [smul_mul_assoc, ← mul_smul]; congr 1; ring
/-! ### 3. 1D Discrete Fourier Transform, Propagator Matrix, and Tree-Level Correlators -/
/-- Discrete 1D wavenumber $\theta_n = 2\pi n / N$ for `n : ZMod N`. -/
def ringWavenumber (N : ℕ) (n : ZMod N) : ℝ := 2 * Real.pi * (n.val : ℝ) / (N : ℝ)
/-- Definitional expansion of `ringWavenumber`. -/
theorem ringWavenumber_def (N : ℕ) (n : ZMod N) : ringWavenumber N n = 2 * Real.pi * (n.val : ℝ) /
    (N : ℝ) := by rfl
/-- Evaluation of `AddChar.zmodAddEquiv n` on integer residues. -/
theorem zmodAddEquiv_apply_int {N : ℕ} [NeZero N] (n : ZMod N) (j : ℤ) : zmodAddEquiv n
    (j : ZMod N) = Complex.exp (I * ((ringWavenumber N n * (j : ℝ) : ℝ) : ℂ)) := by
  conv_lhs => rw [← (by simp : ((n.val : ℤ) : ZMod N) = n), AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod N ((n.val : ℤ) : ZMod N) (j : ZMod N) : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp, ringWavenumber_def]; congr 1; push_cast; ring
/-- Value of `AddChar.zmodAddEquiv n` at `1 : ZMod N`. -/
theorem zmodAddEquiv_one {N : ℕ} [NeZero N] (n : ZMod N) : zmodAddEquiv n (1 : ZMod N) =
    Complex.exp (I * (ringWavenumber N n : ℂ)) := by simpa using zmodAddEquiv_apply_int n 1
/-- Value of `AddChar.zmodAddEquiv n` at `-1 : ZMod N`. -/
theorem zmodAddEquiv_neg_one {N : ℕ} [NeZero N] (n : ZMod N) : zmodAddEquiv n (-1 : ZMod N) =
    Complex.exp (-I * (ringWavenumber N n : ℂ)) := by
  simpa [neg_mul] using zmodAddEquiv_apply_int n (-1)
/-- Symmetry and antisymmetry of trigonometric multipliers under negation `n ↦ -n`. -/
theorem ringWavenumber_neg_trig {N : ℕ} [NeZero N] (n : ZMod N) : sin (ringWavenumber N (-n)) =
    -sin (ringWavenumber N n) ∧ sin (ringWavenumber N (-n) / 2) ^ 2 = sin (ringWavenumber N n / 2)
    ^ 2 ∧ cos (ringWavenumber N (-n) / 2) ^ 2 = cos (ringWavenumber N n / 2) ^ 2 := by
  by_cases hn : n = 0; · subst hn; simp [ringWavenumber_def]
  rw [show ringWavenumber N (-n) = 2 * Real.pi - ringWavenumber N n by
    simp only [ringWavenumber_def, ZMod.neg_val, hn, ite_false, Nat.cast_sub (ZMod.val_lt n).le]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)], sub_div, mul_div_cancel_left₀ _
    two_ne_zero, sin_two_pi_sub, sin_pi_sub, cos_pi_sub]; exact ⟨rfl, rfl, by ring⟩
/-- For `[NeZero N]`, $\sin(\theta_n / 2) \neq 0 \iff n \neq 0$. -/
theorem sin_half_ringWavenumber_ne_zero_iff {N : ℕ} [NeZero N] (n : ZMod N) :
    sin (ringWavenumber N n / 2) ≠ 0 ↔ n ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); rw [ne_eq, sin_eq_zero_iff_of_lt_of_lt
    ((neg_lt_zero.mpr pi_pos).trans_le (by rw [ringWavenumber_def]; positivity)) ((show
      ringWavenumber N n / 2 = Real.pi * (n.val / N) by rw [ringWavenumber_def]; ring) ▸
      mul_lt_of_lt_one_right pi_pos ((div_lt_one hN).mpr (Nat.cast_lt.mpr n.val_lt)))]
  refine ⟨fun h h0 ↦ h (by subst h0; simp [ringWavenumber_def]), fun h hn0 ↦ h ?_⟩
  rw [ringWavenumber_def] at hn0; field_simp [hN.ne'] at hn0
  have hv : n.val = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by simpa using hn0)).resolve_left
    pi_pos.ne'); rw [← ZMod.natCast_zmod_val n, hv, Nat.cast_zero]
private lemma dft_const_mul {G : Type*} [AddCommGroup G] [Fintype G] (c : ℂ) (f : G → ℂ)
    (χ : AddChar G ℂ) : dft (fun x ↦ c * f x) χ = c * dft f χ := by
  simp only [dft_apply, smul_eq_mul, mul_sum, mul_left_comm]
private lemma dft_fun_add {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℂ)
    (χ : AddChar G ℂ) : dft (fun x ↦ f x + g x) χ = dft f χ + dft g χ := by
  simp only [dft_apply, smul_eq_mul, mul_add, sum_add_distrib]
private lemma dft_shift_deriv {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (e : G)
    (χ : AddChar G ℂ) (θ : ℝ) (h1 : χ e = Complex.exp (I * θ)) (h2 : χ (-e) = Complex.exp (-I *
    θ)) : dft (fun x ↦ (f (x + e) - f (x - e)) / 2) χ = (I * sin θ) * dft f χ := by
  rw [show (fun x : G ↦ (f (x + e) - f (x - e)) / 2) = (1 / 2 : ℂ) • ((fun x ↦ f (x - (-e))) -
    (fun x ↦ f (x - e))) by ext x; simp [smul_eq_mul, sub_neg_eq_add]; ring, dft_smul,
    Pi.smul_apply, dft_sub, Pi.sub_apply, dft_translate, dft_translate, neg_neg, h1, h2,
    smul_eq_mul, Complex.ofReal_sin, Complex.sin, mul_comm I,
    show -I * (θ : ℂ) = -(θ : ℂ) * I by ring]; field_simp; ring_nf; rw [I_sq]; ring
private lemma dft_shift_laplacian {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (e : G)
    (χ : AddChar G ℂ) (θ : ℝ) (h1 : χ e = Complex.exp (I * θ)) (h2 : χ (-e) = Complex.exp (-I *
    θ)) : dft (fun x ↦ f (x + e) - 2 * f x + f (x - e)) χ = ((-4 * (sin (θ / 2)) ^ 2 : ℝ) : ℂ) *
      dft f χ := by
  rw [show (fun x : G ↦ f (x + e) - 2 * f x + f (x - e)) = ((fun x ↦ f (x - (-e))) - (2 : ℂ) •
    f) + (fun x ↦ f (x - e)) by ext x; simp [smul_eq_mul, sub_neg_eq_add], dft_add, Pi.add_apply,
    dft_sub, Pi.sub_apply, dft_smul, Pi.smul_apply, dft_translate, dft_translate, neg_neg, h1, h2]
  simp only [smul_eq_mul]; rw [← sub_mul, ← add_mul, sub_add_eq_add_sub, show Complex.exp (I * θ)
    + Complex.exp (-I * θ) = 2 * (cos θ : ℂ) by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm I, show -(θ : ℂ) * I = -I * θ by ring]; ring]
  congr 1; rw [show θ = 2 * (θ / 2) by ring, cos_two_mul', cos_sq']; push_cast; ring
/-- Discrete Fourier transform of `ringDiscreteDeriv`. -/
theorem dft_ringDiscreteDeriv {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (n : ZMod N) :
    dft (fun i ↦ ((ringDiscreteDeriv f i : ℝ) : ℂ)) (zmodAddEquiv n) = (I * sin (ringWavenumber N
      n)) * dft (fun i ↦ (f i : ℂ)) (zmodAddEquiv n) := by
  simpa [ringDiscreteDeriv_apply] using dft_shift_deriv (fun i ↦ (f i : ℂ)) 1 (zmodAddEquiv n)
    _ (zmodAddEquiv_one n) (zmodAddEquiv_neg_one n)
/-- Discrete Fourier transform of `ringDiscreteLaplacian`. -/
theorem dft_ringDiscreteLaplacian {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (n : ZMod N) :
    dft (fun i ↦ ((ringDiscreteLaplacian f i : ℝ) : ℂ)) (zmodAddEquiv n) = ((-4 * (sin
      (ringWavenumber N n / 2)) ^ 2 : ℝ) : ℂ) * dft (fun i ↦ (f i : ℂ)) (zmodAddEquiv n) := by
  simpa [ringDiscreteLaplacian_apply] using dft_shift_laplacian (fun i ↦ (f i : ℂ)) 1
    (zmodAddEquiv n) _ (zmodAddEquiv_one n) (zmodAddEquiv_neg_one n)
/-- Discrete Fourier transform of `(2 * f i + f (i+1) + f (i-1)) / 2`. -/
theorem dft_ringAvgCurrentWeight {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (n : ZMod N) : dft (fun i
    ↦ (((2 * f i + f (i + 1) + f (i - 1)) / 2 : ℝ) : ℂ)) (zmodAddEquiv n) = ((2 * (cos
    (ringWavenumber N n / 2)) ^ 2 : ℝ) : ℂ) * dft (fun i ↦ (f i : ℂ)) (zmodAddEquiv n) := by
  rw [show (fun i : ZMod N ↦ (((2 * f i + f (i + 1) + f (i - 1)) / 2 : ℝ) : ℂ)) = fun i ↦ 2 *
      (f i : ℂ) + (1 / 2 : ℂ) * ((ringDiscreteLaplacian f i : ℝ) : ℂ) by
    ext i; simp [ringDiscreteLaplacian_apply]; ring, dft_fun_add, dft_const_mul, dft_const_mul,
    dft_ringDiscreteLaplacian, ← mul_assoc, ← add_mul]; congr 1; rw [cos_sq']; push_cast; ring
private lemma zmod_dftInv {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (i : ZMod N) : f i = (N : ℂ)⁻¹ *
    ∑ n : ZMod N, zmodAddEquiv n i * dft f (zmodAddEquiv n) := by
  have h := congrFun (dftInv_dft f) i; rw [dftInv_apply, smul_eq_mul, ZMod.card] at h; rw [← h]
  exact congrArg _ (Fintype.sum_equiv (zmodAddEquiv (n := N)).symm _ _ fun _ ↦ by simp)
private lemma zmod_parseval {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) : ∑ i : ZMod N, a i * b i =
    (N : ℂ)⁻¹ * ∑ n : ZMod N, dft a (zmodAddEquiv (-n)) * dft b (zmodAddEquiv n) := by
  simp_rw [zmod_dftInv b, ← mul_assoc]; simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_; simp only [dft_apply, smul_eq_mul, map_neg, map_neg_eq_inv,
    AddChar.neg_apply, inv_inv, sum_mul]; simp_rw [mul_sum]; congr 1; ext; ring
/-- Fourier representation of the quartic interaction term (`eq:exmpl_ft_int`, `supp.tex`). -/
theorem dft_quartic_deriv_sq_mul_sq {N : ℕ} [NeZero N] (lam : ℂ) (φtilde φ : ZMod N → ℂ) :
    lam * ∑ i : ZMod N, ((φtilde (i + 1) - φtilde (i - 1)) / 2) ^ 2 * φ i ^ 2 = -(lam / (N : ℂ) ^
      4) * ∑ k₁ : ZMod N, ∑ k₂ : ZMod N, ∑ k₃ : ZMod N, ∑ k₄ : ZMod N, ((sin (ringWavenumber N k₁)
      * sin (ringWavenumber N k₂) : ℝ) : ℂ) * dft φtilde (zmodAddEquiv k₁) * dft φtilde
      (zmodAddEquiv k₂) * dft φ (zmodAddEquiv k₃) * dft φ (zmodAddEquiv k₄) *
      (if k₁ + k₂ + k₃ + k₄ = 0 then (N : ℂ) else 0) := by
  let A : ZMod N → ℂ := fun k ↦ (I * sin (ringWavenumber N k)) * dft φtilde (zmodAddEquiv k)
  let B : ZMod N → ℂ := fun k ↦ dft φ (zmodAddEquiv k)
  have hD (i) : (φtilde (i + 1) - φtilde (i - 1)) / 2 = (N : ℂ)⁻¹ * ∑ k, zmodAddEquiv k i * A k :=
    (zmod_dftInv _ i).trans <| congrArg _ (sum_congr rfl fun k _ ↦ by
      rw [dft_shift_deriv φtilde 1 _ _ (zmodAddEquiv_one k) (zmodAddEquiv_neg_one k)])
  have hsite (i) : ((φtilde (i + 1) - φtilde (i - 1)) / 2) ^ 2 * φ i ^ 2 = (N : ℂ)⁻¹ ^ 4 * ∑ k₁,
      ∑ k₂, ∑ k₃, ∑ k₄, (A k₁ * A k₂ * B k₃ * B k₄) * zmodAddEquiv (k₁ + k₂ + k₃ + k₄) i := by
    rw [hD i, zmod_dftInv φ i, sq, sq, show ∀ x y z w : ℂ, ((N : ℂ)⁻¹ * x) * ((N : ℂ)⁻¹ * y) *
      (((N : ℂ)⁻¹ * z) * ((N : ℂ)⁻¹ * w)) = (N : ℂ)⁻¹ ^ 4 * ((x * y) * (z * w)) by intros; ring,
      Fintype.sum_mul_sum, Fintype.sum_mul_sum]; congr 1; simp_rw [sum_mul]; simp_rw [mul_sum]
    (iterate 4 (refine sum_congr rfl fun _ _ ↦ ?_)); simp only [map_add, AddChar.add_apply]; ring
  simp_rw [hsite, ← mul_sum]; rw [show -(lam / (N : ℂ) ^ 4) = lam * ((N : ℂ)⁻¹ ^ 4 * (-1)) by
    simp only [div_eq_mul_inv, inv_pow]; ring, mul_assoc lam, mul_assoc ((N : ℂ)⁻¹ ^ 4)]
  congr 2
  simp_rw [mul_sum]; rw [sum_comm]; iterate 3 (refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm])
  refine sum_congr rfl fun _ _ ↦ ?_; rw [← mul_sum, sum_eq_ite, ZMod.card]
  simp only [map_eq_zero_iff _ zmodAddEquiv.injective, A, B, ofReal_mul]; ring_nf; rw [I_sq]; ring
/-- $2 \times 2$ bilinear kernel $M_r(\theta)$ (`eq:bilinear_action`, `supp.tex`). -/
def bilinearModeMatrix (h r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => ((4 * h * (sin (θ / 2)) ^ 2 + r : ℝ) : ℂ) | 0, 1 => 0
                  | 1, 0 => I * ((h * sin θ : ℝ) : ℂ) | 1, 1 => 1
/-- Definitional expansion of `bilinearModeMatrix`. -/
theorem bilinearModeMatrix_def (h r θ : ℝ) : bilinearModeMatrix h r θ = Matrix.of fun i j ↦
    match i, j with | 0, 0 => ((4 * h * (sin (θ / 2)) ^ 2 + r : ℝ) : ℂ) | 0, 1 => 0
                    | 1, 0 => I * ((h * sin θ : ℝ) : ℂ) | 1, 1 => 1 := by rfl
/-- Bare propagator matrix $N \cdot M_r(\theta)^{-1}$ (`eq:prop1`, `eq:prop3`, `eq:prop4`). -/
def propagatorModeMatrix (N : ℕ) (h r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let d : ℂ := ((4 * h * (sin (θ / 2)) ^ 2 + r : ℝ) : ℂ); Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (N : ℂ) / d | 0, 1 => 0
    | 1, 0 => (N : ℂ) * ((h : ℂ) * (-I * sin θ)) / d | 1, 1 => (N : ℂ)
/-- Definitional expansion of `propagatorModeMatrix`. -/
theorem propagatorModeMatrix_def (N : ℕ) (h r θ : ℝ) : propagatorModeMatrix N h r θ =
    let d : ℂ := ((4 * h * (sin (θ / 2)) ^ 2 + r : ℝ) : ℂ); Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (N : ℂ) / d | 0, 1 => 0
      | 1, 0 => (N : ℂ) * ((h : ℂ) * (-I * sin θ)) / d | 1, 1 => (N : ℂ) := by rfl
/-- Fourier-space bilinear action identity (`eq:bilinear_action`). -/
theorem bilinearAction1D_eq_fourier {N : ℕ} [NeZero N] (h r : ℝ) (φ tildeφ J tildeJ : ZMod N →
    ℂ) : ∑ i : ZMod N, (-(h : ℂ) * tildeφ i * (φ (i + 1) - 2 * φ i + φ (i - 1)) + (r : ℂ) *
      tildeφ i * φ i + tildeJ i * J i + (h : ℂ) * tildeJ i * ((φ (i + 1) - φ (i - 1)) / 2)) =
      (N : ℂ)⁻¹ * ∑ n : ZMod N, (![dft tildeφ (zmodAddEquiv (-n)), dft tildeJ (zmodAddEquiv
      (-n))]) ⬝ᵥ (bilinearModeMatrix h r (ringWavenumber N n)) *ᵥ (![dft φ (zmodAddEquiv n), dft J
      (zmodAddEquiv n)]) := by
  let Lf : ZMod N → ℂ := fun i ↦ φ (i + 1) - 2 * φ i + φ (i - 1)
  let Df : ZMod N → ℂ := fun i ↦ (φ (i + 1) - φ (i - 1)) / 2
  rw [show (∑ i, (-(h : ℂ) * tildeφ i * Lf i + (r : ℂ) * tildeφ i * φ i + tildeJ i * J i +
      (h : ℂ) * tildeJ i * Df i)) = (∑ i, tildeφ i * (-(h : ℂ) * Lf i + (r : ℂ) * φ i)) +
      (∑ i, tildeJ i * (J i + (h : ℂ) * Df i)) from by
        simp_rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
    zmod_parseval tildeφ _, zmod_parseval tildeJ _, ← mul_add, ← sum_add_distrib]
  congr 2; ext n; rw [dft_fun_add, dft_fun_add, dft_const_mul, dft_const_mul, dft_const_mul,
    dft_shift_laplacian φ 1 _ _ (zmodAddEquiv_one n) (zmodAddEquiv_neg_one n),
    dft_shift_deriv φ 1 _ _ (zmodAddEquiv_one n) (zmodAddEquiv_neg_one n)]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, bilinearModeMatrix_def, Matrix.of_apply]; push_cast; ring
/-- Inversion for `bilinearModeMatrix` and `propagatorModeMatrix` (`eq:prop1`–`eq:prop4`). -/
theorem bilinearModeMatrix_mul_propagator {N : ℕ} [NeZero N] {h r θ : ℝ} (hd : 4 * h * (sin (θ /
    2)) ^ 2 + r ≠ 0) : bilinearModeMatrix h r θ * ((N : ℂ)⁻¹ • propagatorModeMatrix N h r θ) = 1 ∧
    ((N : ℂ)⁻¹ • propagatorModeMatrix N h r θ) * bilinearModeMatrix h r θ = 1 ∧
    (bilinearModeMatrix h r θ)⁻¹ = (N : ℂ)⁻¹ • propagatorModeMatrix N h r θ := by
  have hdc : ((4 * h * (sin (θ / 2)) ^ 2 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv : ((N : ℂ)⁻¹ • propagatorModeMatrix N h r θ) * bilinearModeMatrix h r θ = 1 ∧
      bilinearModeMatrix h r θ * ((N : ℂ)⁻¹ • propagatorModeMatrix N h r θ) = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, bilinearModeMatrix_def,
      propagatorModeMatrix_def, Matrix.of_apply, Matrix.one_apply, Fin.mk.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, ite_true, ite_false, ofReal_mul] <;> field_simp [hdc, hN] <;> ring
  exact ⟨hinv.2, hinv.1, Matrix.inv_eq_left_inv hinv.1⟩
/-- Ghost scalar propagator matches `(0, 0)` mode propagator (`eq:prop2`, `supp.tex`). -/
theorem ghostPropagator1D_eq (N : ℕ) (h r θ : ℝ) : ((N : ℝ) / (-h * (-4 * (sin (θ / 2)) ^ 2) + r)
    : ℂ) = propagatorModeMatrix N h r θ 0 0 := by
  rw [propagatorModeMatrix_def, Matrix.of_apply]; push_cast; ring_nf
/-- Exact tree-level 1D discrete density correlator at wavenumber mode `n : ZMod N`. -/
def treeLevelDensityCorrelator1D (N : ℕ) (lam h : ℝ) (n : ZMod N) : ℝ := 4 * lam * (cos
  (ringWavenumber N n / 2)) ^ 2 / (2 * (N : ℝ) * h * sin (ringWavenumber N n / 2)) ^ 2 * (N : ℝ)
/-- Definitional expansion of `treeLevelDensityCorrelator1D`. -/
theorem treeLevelDensityCorrelator1D_def (N : ℕ) (lam h : ℝ) (n : ZMod N) :
    treeLevelDensityCorrelator1D N lam h n = 4 * lam * (cos (ringWavenumber N n / 2)) ^ 2 / (2 *
      (N : ℝ) * h * sin (ringWavenumber N n / 2)) ^ 2 * (N : ℝ) := by rfl
/-- Diagrammatic evaluation of 1D tree-level density correlator (`eq:corr_fn_den` repaired). -/
theorem treeLevelDensityCorrelator1D_eq_diagram {N : ℕ} [NeZero N] {lam h : ℝ} (hh : h ≠ 0)
    {n : ZMod N} (hn : n ≠ 0) : (4 * lam / (N : ℝ) ^ 3) * (sin (ringWavenumber N n)) ^ 2 *
      ((N : ℝ) / (4 * h * (sin (ringWavenumber N n / 2)) ^ 2)) ^ 2 = treeLevelDensityCorrelator1D
      N lam h n := by
  rw [treeLevelDensityCorrelator1D_def, show ringWavenumber N n = 2 * (ringWavenumber N n / 2) by
    ring, sin_two_mul]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), hh,
    (sin_half_ringWavenumber_ne_zero_iff n).mpr hn]; ring
private lemma theta_four_two : ringWavenumber 4 (2 : ZMod 4) / 2 = Real.pi / 2 := by
  rw [ringWavenumber_def, (by decide : (2 : ZMod 4).val = 2)]; norm_num; ring
/-- **Erratum #3** (`eq:corr_fn_den`, Eq. (S36), `supp.tex:662`): at `N = 4, n = 2`, exact
correlator is 0 vs `lam/(4h^2)`. -/
theorem erratum_density_correlator_counterexample {lam h : ℝ} (hlam : 0 < lam) (hh : h ≠ 0) :
    let n : ZMod 4 := 2; let θ := ringWavenumber 4 n; n ≠ 0 ∧ treeLevelDensityCorrelator1D 4
      lam h n = 0 ∧ 4 * lam / (2 * (4 : ℝ) * h * sin (θ / 2)) ^ 2 * (4 : ℝ) = lam / (4 * h ^ 2)
      ∧ 0 < 4 * lam / (2 * (4 : ℝ) * h * sin (θ / 2)) ^ 2 * (4 : ℝ) :=
  ⟨by decide, by rw [treeLevelDensityCorrelator1D_def, theta_four_two, cos_pi_div_two]; ring,
    by rw [theta_four_two, sin_pi_div_two]; field_simp [hh]; ring,
    by rw [theta_four_two, sin_pi_div_two]; positivity⟩
/-- Exact cancellation of tree-level 1D current diagrams for `n ≠ 0` (`supp.tex:440, 449`). -/
theorem treeLevelCurrentDiagrams1D_sum_eq_zero {N : ℕ} [NeZero N] {lam h : ℝ} (hh : h ≠ 0)
    {n : ZMod N} (hn : n ≠ 0) : let θ := ringWavenumber N n; let diag1 : ℂ := ((lam / (N : ℝ) ^ 3
    : ℝ) : ℂ) * ((2 * cos (θ / 2) ^ 2 : ℝ) : ℂ) ^ 2 * (N : ℂ) * (N : ℂ); let diag2 : ℂ := ((lam /
    (N : ℝ) ^ 3 : ℝ) : ℂ) * (2 * (-I * sin θ)) * ((2 * cos (θ / 2) ^ 2 : ℝ) : ℂ) * (N : ℂ) *
    ((N : ℂ) * h * (-I * sin θ) / (4 * h * sin (θ / 2) ^ 2)) * 2; let diag3 : ℂ := ((2 * lam /
    (N : ℝ) ^ 3 : ℝ) : ℂ) * (sin θ : ℂ) ^ 2 * ((N : ℂ) * h * (-I * sin θ) / (4 * h * sin (θ / 2)
    ^ 2)) * ((N : ℂ) * h * (I * sin θ) / (4 * h * sin (θ / 2) ^ 2)) * 2
    diag1 + diag2 + diag3 = 0 := by
  have hs := Complex.ofReal_ne_zero.mpr ((sin_half_ringWavenumber_ne_zero_iff n).mpr hn)
  dsimp only; rw [show ringWavenumber N n = 2 * (ringWavenumber N n / 2) by ring, sin_two_mul]
  simp only [Complex.ofReal_div, ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), Complex.ofReal_ne_zero.mpr hh, hs]
  ring_nf; simp only [I_sq]; ring
/-- Zero-mode (`k = 0`) tree-level current correlator and `⟨J^2⟩ = 4*lam / N^3`. -/
theorem treeLevelZeroModeCurrentSq_eq {N : ℕ} (lam : ℝ) :
    let θ := ringWavenumber N 0; let j00 := (4 * lam / (N : ℝ)) * (cos (θ / 2)) ^ 4
    j00 = 4 * lam / (N : ℝ) ∧ ((N : ℝ)⁻¹ ^ 2) * j00 = 4 * lam / (N : ℝ) ^ 3 :=
  ⟨by simp [ringWavenumber_def], by simp [ringWavenumber_def, div_eq_mul_inv]; ring⟩
/-- **Truncated 1D vertex residual** (`supp.tex:440, 449`, where `+ h.o.t.` is retained and
dropped at small `k` on RG relevance grounds `O(k^4)`): at finite `N`, dropping
$\frac{1}{2}\partial_d^2\tilde J$ leaves `(4*lam/N)*sin^4(θ/2)` (`≠ 0` at `N = 4, n = 2`). -/
theorem erratum_truncated_current_correlator_nonzero {N : ℕ} (lam : ℝ) (n : ZMod N) :
    (4 * lam / (N : ℝ)) * 1 - (8 * lam / (N : ℝ)) * (cos (ringWavenumber N n / 2)) ^ 2 + (4 * lam
      / (N : ℝ)) * (cos (ringWavenumber N n / 2)) ^ 4 = (4 * lam / (N : ℝ)) *
      (sin (ringWavenumber N n / 2)) ^ 4 ∧ (∀ (lam' : ℝ), lam' ≠ 0 → (4 * lam' / (4 : ℝ)) *
      (sin (ringWavenumber 4 (2 : ZMod 4) / 2)) ^ 4 = lam' ∧ (4 * lam' / (4 : ℝ)) *
      (sin (ringWavenumber 4 (2 : ZMod 4) / 2)) ^ 4 ≠ 0) :=
  ⟨by rw [show sin _ ^ 4 = (sin _ ^ 2) ^ 2 by ring, sin_sq]; ring,
   fun _ h ↦ by rw [theta_four_two, sin_pi_div_two]; exact ⟨by ring, by simpa using h⟩⟩
/-! ### 4. Higher Dimensions, Critical Dimension, Correlated Noise, and Spectral Tensor -/
/-- Right-hand side of the $d$-dimensional hypercubic lattice master equation at `x`. -/
def latticeMasterRHS {d N : ℕ} [NeZero N] (h : ℝ) (ζFwd ζBwd : (Fin d → ZMod N) → Fin d → ℝ)
    (φ : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) : ℝ := ∑ y : Fin d → ZMod N,
  (φ y * latticeJumpRate h ζFwd ζBwd y x - φ x * latticeJumpRate h ζFwd ζBwd x y)
/-- Definitional expansion of `latticeMasterRHS`. -/
theorem latticeMasterRHS_def {d N : ℕ} [NeZero N] (h : ℝ) (ζFwd ζBwd : (Fin d → ZMod N) → Fin d →
    ℝ) (φ : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) : latticeMasterRHS h ζFwd ζBwd φ x = ∑ y :
      Fin d → ZMod N, (φ y * latticeJumpRate h ζFwd ζBwd y x - φ x * latticeJumpRate h ζFwd ζBwd x
      y) := by rfl
/-- Antisymmetric $d$-dimensional lattice master equation (`eq:antsymm_assmp`, `supp.tex`). -/
theorem latticeMasterRHS_antisymm {d N : ℕ} [NeZero N] (h : ℝ) (ζ : (Fin d → ZMod N) → Fin d → ℝ)
    (φ : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) : latticeMasterRHS h ζ (fun y a ↦ -ζ (y +
      Pi.single a 1) a) φ x = h * latticeDiscreteLaplacian φ x - 2 * ∑ a : Fin d,
      latticeDiscreteDeriv a (fun z ↦ ζ z a * φ z) x := by
  rw [latticeMasterRHS_def, latticeDiscreteLaplacian_apply]
  let term (a : Fin d) (y : Fin d → ZMod N) : ℝ := let e := Pi.single a 1; φ y * ((if x = y + e
    then h + ζ y a else 0) + (if y = x + e then h - ζ (x + e) a else 0)) - φ x * ((if y = x + e
    then h + ζ x a else 0) + (if x = y + e then h - ζ (y + e) a else 0))
  have ha (a : Fin d) : (∑ y, term a y) = h * (φ (x + Pi.single a 1) - 2 * φ x + φ (x - Pi.single
      a 1)) - 2 * latticeDiscreteDeriv a (fun z ↦ ζ z a * φ z) x := by
    simp only [term, show ∀ y : Fin d → ZMod N, x = y + Pi.single a 1 ↔ y = x - Pi.single a 1 from
      fun _ ↦ eq_comm.trans eq_sub_iff_add_eq.symm, mul_add, mul_sub, sum_sub_distrib,
      sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_add_cancel, latticeDiscreteDeriv_apply]; ring
  refine ((sum_congr rfl fun y _ ↦ if hyx : y = x then by subst hyx; simp [term] else by
    simp only [term, latticeJumpRate_apply, hyx, Ne.symm hyx, ite_false, mul_sum,
      ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring).trans (sum_comm (f := fun y a ↦
    term a y))).trans (by simp_rw [ha, sum_sub_distrib, mul_sum])
private def latticeChar {d N : ℕ} [NeZero N] (n : Fin d → ZMod N) : AddChar (Fin d → ZMod N) ℂ :=
  ⟨fun x ↦ ∏ a, zmodAddEquiv (n a) (x a), by simp, fun _ _ ↦ by
    simp [map_add_eq_mul, Finset.prod_mul_distrib]⟩
/-- Pontryagin dual isomorphism `(Fin d → ZMod N) ≃+ AddChar (Fin d → ZMod N) ℂ`. -/
def latticeAddEquiv {d N : ℕ} [NeZero N] : (Fin d → ZMod N) ≃+ AddChar (Fin d → ZMod N) ℂ where
  toFun := latticeChar
  invFun χ a := zmodAddEquiv.symm (χ.compAddMonoidHom (AddMonoidHom.single (fun _ ↦ ZMod N) a))
  left_inv n := funext fun a ↦ by
    dsimp only; rw [show (latticeChar n).compAddMonoidHom (AddMonoidHom.single (fun _ ↦ ZMod N) a)
      = zmodAddEquiv (n a) by
        ext y
        have hp := prod_eq_single a
          (f := fun b ↦ zmodAddEquiv (n b) (Pi.single (M := fun _ : Fin d ↦ ZMod N) a y b))
          (fun b _ hba ↦ by simp [hba]) (absurd (Finset.mem_univ a))
        rw [Pi.single_eq_same] at hp
        simpa [latticeChar] using hp, AddEquiv.symm_apply_apply]
  right_inv χ := by ext x; simp [latticeChar, ← AddChar.map_sum_eq_prod, Finset.univ_sum_single]
  map_add' _ _ := by ext x; simp [latticeChar, map_add, Finset.prod_mul_distrib]
/-- Pointwise evaluation of `latticeAddEquiv`. -/
@[simp, grind =] theorem latticeAddEquiv_apply {d N : ℕ} [NeZero N] (n x : Fin d → ZMod N) :
    latticeAddEquiv n x = ∏ a : Fin d, zmodAddEquiv (n a) (x a) := by rfl
/-- Evaluation of `latticeAddEquiv n` on unit coordinate shifts `Pi.single a 1`. -/
theorem latticeAddEquiv_single_one {d N : ℕ} [NeZero N] (n : Fin d → ZMod N) (a : Fin d) :
    latticeAddEquiv n (Pi.single a 1) = Complex.exp (I * (ringWavenumber N (n a) : ℂ)) := by
  rw [latticeAddEquiv_apply, prod_eq_single a (fun b _ hba ↦ by simp [Pi.single_eq_of_ne hba])
    (absurd (Finset.mem_univ a)), Pi.single_eq_same, zmodAddEquiv_one]
/-- Evaluation of `latticeAddEquiv n` on `-Pi.single a 1`. -/
theorem latticeAddEquiv_neg_single_one {d N : ℕ} [NeZero N] (n : Fin d → ZMod N) (a : Fin d) :
    latticeAddEquiv n (-Pi.single a 1) = Complex.exp (-I * (ringWavenumber N (n a) : ℂ)) := by
  rw [latticeAddEquiv_apply, prod_eq_single a (fun b _ hba ↦ by simp [Pi.single_eq_of_ne hba])
    (absurd (Finset.mem_univ a)), Pi.neg_apply, Pi.single_eq_same, zmodAddEquiv_neg_one]
/-- Discrete Fourier transform of `latticeDiscreteDeriv`. -/
theorem dft_latticeDiscreteDeriv {d N : ℕ} [NeZero N] (a : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (n : Fin d → ZMod N) : dft (fun x ↦ ((latticeDiscreteDeriv a f x : ℝ) : ℂ)) (latticeAddEquiv
      n) = (I * sin (ringWavenumber N (n a))) * dft (fun x ↦ (f x : ℂ)) (latticeAddEquiv n) := by
  simpa [latticeDiscreteDeriv_apply] using dft_shift_deriv (fun x ↦ (f x : ℂ)) (Pi.single a 1)
    (latticeAddEquiv n) _ (latticeAddEquiv_single_one n a) (latticeAddEquiv_neg_single_one n a)
/-- Discrete Fourier transform of `latticeDiscreteLaplacian`. -/
theorem dft_latticeDiscreteLaplacian {d N : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℝ)
    (n : Fin d → ZMod N) : dft (fun x ↦ ((latticeDiscreteLaplacian f x : ℝ) : ℂ)) (latticeAddEquiv
      n) = ((-4 * ∑ a : Fin d, (sin (ringWavenumber N (n a) / 2)) ^ 2 : ℝ) : ℂ) * dft (fun x ↦
      (f x : ℂ)) (latticeAddEquiv n) := by
  simp only [dft_apply, latticeDiscreteLaplacian_apply, ofReal_sum, Complex.ofReal_sub,
    Complex.ofReal_add, ofReal_mul, Complex.ofReal_ofNat, Finset.smul_sum]
  rw [sum_comm]; simp_rw [← dft_apply, fun a ↦ dft_shift_laplacian (fun x ↦ (f x : ℂ))
    (Pi.single a 1) (latticeAddEquiv n) _ (latticeAddEquiv_single_one n a)
    (latticeAddEquiv_neg_single_one n a), ← sum_mul, ← ofReal_sum, ← mul_sum]; rw [ofReal_mul]
/-- Continuum diffusion scale $D(\ell) = h \ell^{2 - \beta}$ (`supp.tex`). -/
def continuumDiffusionScale (h ℓ β : ℝ) : ℝ := h * ℓ ^ (2 - β)
/-- Definitional expansion of `continuumDiffusionScale`. -/
theorem continuumDiffusionScale_def (h ℓ β : ℝ) :
    continuumDiffusionScale h ℓ β = h * ℓ ^ (2 - β) := by rfl
/-- Continuum noise coupling scale $\tilde{\lambda}(\ell) = \lambda \ell^{d + 2 - 2\beta}$. -/
def continuumNoiseScale (d : ℕ) (lam ℓ β : ℝ) : ℝ := lam * ℓ ^ ((d : ℝ) + 2 - 2 * β)
/-- Definitional expansion of `continuumNoiseScale`. -/
theorem continuumNoiseScale_def (d : ℕ) (lam ℓ β : ℝ) :
    continuumNoiseScale d lam ℓ β = lam * ℓ ^ ((d : ℝ) + 2 - 2 * β) := by rfl
/-- Requiring $D(\ell) = h \ell^{2 - \beta}$ to be constant over $\ell > 0$ fixes $\beta = 2$. -/
theorem continuumDiffusionScale_const_iff {h β : ℝ} (hh : h ≠ 0) :
    (∀ ℓ : ℝ, 0 < ℓ → continuumDiffusionScale h ℓ β = h) ↔ β = 2 := ⟨fun H ↦ by
  linarith [(rpow_right_inj zero_lt_two (by norm_num)).mp ((mul_left_cancel₀ hh (by
    simpa [continuumDiffusionScale_def] using H 2 zero_lt_two)).trans (rpow_zero 2).symm)],
  fun hβ ℓ _ ↦ by simp [continuumDiffusionScale_def, hβ]⟩
/-- Substituting $\beta = 2$ into `continuumNoiseScale` yields $\lambda \ell^{d - 2}$. -/
theorem continuumNoiseScale_at_beta_two (d : ℕ) (lam ℓ : ℝ) :
    continuumNoiseScale d lam ℓ 2 = lam * ℓ ^ ((d : ℝ) - 2) := by
  rw [continuumNoiseScale_def]; congr 2; ring
/-- Upper critical dimension $d_c = 2$ at $\beta = 2, \lambda > 0$. -/
theorem upperCriticalDimension_two {lam : ℝ} (hlam : 0 < lam) :
    (∀ ℓ : ℝ, 0 < ℓ → continuumNoiseScale 2 lam ℓ 2 = lam) ∧ (∀ d : ℕ, 2 < d → Tendsto (fun ℓ ↦
      continuumNoiseScale d lam ℓ 2) (𝓝[>] 0) (𝓝 0)) ∧ Tendsto (fun ℓ ↦ continuumNoiseScale 1 lam
      ℓ 2) (𝓝[>] 0) atTop := by
  simp_rw [continuumNoiseScale_at_beta_two]; refine ⟨fun ℓ _ ↦ by simp, fun d hd ↦ by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero
      (sub_pos.mpr (by exact_mod_cast hd : (2 : ℝ) < d))).const_mul lam, by
    simpa using (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (1 : ℕ) - (2 : ℝ) <
      0)).const_mul_atTop hlam⟩
/-- **Continuum action signs** (`supp.tex:845`): omitting outer parentheses reverses action signs.
-/
theorem erratum_continuum_action_signs (D a b c e : ℝ) :
    (-(D * a) + D * b - c - D * e) - (-(D * a + D * b - c - D * e)) = 2 * (D * b - c - D * e) ∧
      (-(1 * 0) + 1 * 1 - 0 - 1 * 0 : ℝ) ≠ -(1 * 0 + 1 * 1 - 0 - 1 * 0) := ⟨by ring, by norm_num⟩
/-- Characteristic-function Gaussian integral for correlated noise (`eq:noise_corr_mom`). -/
theorem integral_cexp_I_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (F : EuclideanSpace ℝ ι) :
    ∫ ζ : EuclideanSpace ℝ ι, Complex.exp (I * (⟪F, ζ⟫ : ℂ)) ∂(multivariateGaussian 0 C) =
      Complex.exp (-(((F ⬝ᵥ C *ᵥ F : ℝ) : ℂ) / 2)) := by
  simpa [inner_zero_right, charFun_apply, show ∀ ζ : EuclideanSpace ℝ ι, (⟪ζ, F⟫ : ℂ) * I =
    I * (⟪F, ζ⟫ : ℂ) from fun ζ ↦ by rw [real_inner_comm, mul_comm]] using
    charFun_multivariateGaussian (μ := 0) hC F
/-- Real-space covariance matrix induced by a nonnegative Fourier power spectrum `Q`. -/
def latticeFourierCov {d N : ℕ} [NeZero N] (Q : (Fin d → ZMod N) → ℝ) :
    Matrix ((Fin d → ZMod N) × Fin d) ((Fin d → ZMod N) × Fin d) ℝ := Matrix.of fun p q ↦
  if p.2 = q.2 then ((N : ℝ) ^ d)⁻¹ * ∑ k, Q k * (latticeAddEquiv k (p.1 - q.1)).re else 0
/-- Definitional expansion of `latticeFourierCov`. -/
theorem latticeFourierCov_def {d N : ℕ} [NeZero N] (Q : (Fin d → ZMod N) → ℝ) :
    latticeFourierCov Q = Matrix.of fun p q ↦ if p.2 = q.2 then ((N : ℝ) ^ d)⁻¹ *
      ∑ k : Fin d → ZMod N, Q k * (latticeAddEquiv k (p.1 - q.1)).re else 0 := by rfl
private lemma dotProduct_latticeFourierCov_mulVec {d N : ℕ} [NeZero N] (Q : (Fin d → ZMod N) → ℝ)
    (x : (Fin d → ZMod N) × Fin d → ℝ) : star x ⬝ᵥ (latticeFourierCov Q *ᵥ x) = ((N : ℝ) ^ d)⁻¹ *
      ∑ a : Fin d, ∑ k : Fin d → ZMod N, Q k * ‖dft (fun u ↦ (x (u, a) : ℂ))
      (latticeAddEquiv k)‖ ^ 2 := by
  let χ := latticeAddEquiv (d := d) (N := N)
  have hn (a k) : (∑ u, ∑ v, x (u, a) * (χ k (u - v)).re * x (v, a)) =
      ‖dft (fun u ↦ (x (u, a) : ℂ)) (χ k)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← ofReal_re (Complex.normSq _),
      Complex.normSq_eq_conj_mul_self, mul_comm]; simp only [dft_apply, smul_eq_mul, map_sum,
      map_mul, conj_ofReal, ← inv_apply_eq_conj, ← map_neg_eq_inv, neg_neg, sum_mul, mul_sum,
      re_sum]; refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [mul_mul_mul_comm, ← ofReal_mul, ← map_add_eq_mul, neg_add_eq_sub, mul_comm (χ k _),
      re_ofReal_mul]; ring
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type,
    latticeFourierCov_def, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
  dsimp only [χ] at hn; simp_rw [← hn a, mul_sum]; simp_rw [sum_mul]; simp_rw [mul_sum]
  exact (sum_congr rfl fun u _ ↦ (sum_congr rfl fun v _ ↦ sum_congr rfl fun k _ ↦ by ring).trans
    sum_comm).trans sum_comm
/-- `latticeFourierCov Q` is positive semidefinite whenever `Q k ≥ 0` for all `k`. -/
theorem latticeFourierCov_posSemidef {d N : ℕ} [NeZero N] {Q : (Fin d → ZMod N) → ℝ}
    (hQ : ∀ k : Fin d → ZMod N, 0 ≤ Q k) : (latticeFourierCov Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext p q
    simp only [Matrix.transpose_apply, latticeFourierCov_def, Matrix.of_apply]
    by_cases h : q.2 = p.2; swap; · simp only [h, Ne.symm h, ite_false]
    simp only [eq_true h, eq_true h.symm, ite_true]; exact congrArg (((N : ℝ) ^ d)⁻¹ * ·)
      (sum_congr rfl fun k _ ↦ by rw [← neg_sub p.1 q.1, map_neg_eq_inv, inv_apply_eq_conj,
        Complex.conj_re])
  · rw [dotProduct_latticeFourierCov_mulVec]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hQ k) (sq_nonneg _))
/-- Correlated $d$-dimensional Gaussian weight (`eq:corr_noise_weight`, `supp.tex`). -/
theorem integral_cexp_I_lattice_correlated {d N : ℕ} [NeZero N] {Q : (Fin d → ZMod N) → ℝ}
    (hQ : ∀ k, 0 ≤ Q k) (F : EuclideanSpace ℝ ((Fin d → ZMod N) × Fin d)) : ∫ ζ : EuclideanSpace ℝ
      ((Fin d → ZMod N) × Fin d), Complex.exp (I * (⟪F, ζ⟫ : ℂ)) ∂(multivariateGaussian 0
      (latticeFourierCov Q)) = Complex.exp (-(((((N : ℝ) ^ d)⁻¹ * ∑ a : Fin d, ∑ k : Fin d → ZMod
      N, Q k * ‖dft (fun u ↦ (F (u, a) : ℂ)) (latticeAddEquiv k)‖ ^ 2 : ℝ) : ℂ) / 2)) := by
  rw [integral_cexp_I_inner_multivariateGaussian (latticeFourierCov_posSemidef hQ) F]
  have hq := dotProduct_latticeFourierCov_mulVec Q F; simp only [star_trivial] at hq; rw [hq]
/-- Fourier-space covariance (`eq:noise_corr_mom`, `supp.tex`) for `Q ≥ 0` even. -/
theorem latticeFourierCov_dft_covariance {d N : ℕ} [NeZero N] {Q : (Fin d → ZMod N) → ℝ}
    (hQ : ∀ k : Fin d → ZMod N, 0 ≤ Q k) (hQ_even : ∀ k, Q (-k) = Q k) (a b : Fin d) (k p : Fin d
    → ZMod N) : ∫ ζ : EuclideanSpace ℝ ((Fin d → ZMod N) × Fin d), dft (fun x ↦ (ζ (x, a) : ℂ))
      (latticeAddEquiv k) * dft (fun y ↦ (ζ (y, b) : ℂ)) (latticeAddEquiv p)
      ∂(multivariateGaussian 0 (latticeFourierCov Q)) = if a = b ∧ k + p = 0 then (Q k : ℂ) * (N :
      ℂ) ^ d else 0 := by
  let E := EuclideanSpace ℝ ((Fin d → ZMod N) × Fin d); set χ := latticeAddEquiv (d := d) (N := N)
  set μ := multivariateGaussian 0 (latticeFourierCov Q)
  have hm (q) : MemLp (fun ζ : E ↦ ζ q) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
  have hi (u v) : Integrable (fun ζ : E ↦ (ζ (u, a) : ℂ) * (ζ (v, b) : ℂ)) μ := by
    simp_rw [← ofReal_mul]; exact ((hm (u, a)).integrable_mul (hm (v, b))).ofReal
  have h0 (q) : ∫ ζ : E, ζ q ∂μ = 0 := by simpa [μ, integral_id_multivariateGaussian] using
    (EuclideanSpace.proj (𝕜 := ℝ) q).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))
  have hc (u v) : ∫ ζ : E, (ζ (u, a) : ℂ) * (ζ (v, b) : ℂ) ∂μ = ((latticeFourierCov Q (u, a)
      (v, b) : ℝ) : ℂ) := by
    have hcv := covariance_eval_multivariateGaussian (μ := (0 : E))
      (latticeFourierCov_posSemidef hQ) (u, a) (v, b)
    rw [covariance_eq_sub (hm (u, a)) (hm (v, b)), h0, h0, mul_zero, sub_zero] at hcv
    simp_rw [← ofReal_mul]; exact (integral_ofReal (μ := μ)).trans (congrArg ofReal hcv)
  simp_rw [show ∀ ζ : E, dft (fun x ↦ (ζ (x, a) : ℂ)) (χ k) * dft (fun y ↦ (ζ (y, b) : ℂ))
    (χ p) = ∑ u, ∑ v, (χ k (-u) * χ p (-v)) * ((ζ (u, a) : ℂ) * (ζ (v, b) : ℂ)) from fun _ ↦ by
      simp only [dft_apply, smul_eq_mul]; rw [sum_mul]; simp_rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ (hi u v).const_mul _]
  simp_rw [integral_finsetSum _ fun v _ ↦ (hi _ v).const_mul _, integral_const_mul, hc]
  rcases eq_or_ne a b with rfl | hab; swap; · simp [latticeFourierCov_def, hab]
  have hr (u v) : ((latticeFourierCov Q (u, a) (v, a) : ℝ) : ℂ) =
      ((N : ℂ) ^ d)⁻¹ * ∑ q, (Q q : ℂ) * χ q (u - v) := by
    have hj : starRingEnd ℂ (∑ q, (Q q : ℂ) * χ q (u - v)) = ∑ q, (Q q : ℂ) * χ q (u - v) := by
      simp only [map_sum, map_mul, conj_ofReal, ← inv_apply_eq_conj, ← map_neg_eq_inv]
      exact (Fintype.sum_equiv (Equiv.neg _) _ _ fun q ↦ by simp [hQ_even q, map_neg]).symm
    simp only [latticeFourierCov_def, Matrix.of_apply, ite_true, ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast]; rw [← Complex.conj_eq_iff_re.mp hj, re_sum]
    simp only [ofReal_sum, ofReal_mul, re_ofReal_mul, χ]
  simp_rw [hr, mul_sum]; rw [(sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
  simp_rw [show ∀ q u v, (χ k (-u) * χ p (-v)) * (((N : ℂ) ^ d)⁻¹ * ((Q q : ℂ) * χ q (u -
    v))) = (((N : ℂ) ^ d)⁻¹ * (Q q : ℂ)) * (χ (q - k) u * χ (-q - p) v) from fun _ _ _ ↦ by
      simp only [sub_eq_add_neg, map_add, AddChar.add_apply, map_neg, AddChar.neg_apply,
        map_add_eq_mul]; ring, ← mul_sum, ← sum_mul, sum_eq_ite,
    map_eq_zero_iff _ χ.injective, sub_eq_zero, neg_eq_iff_eq_neg, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow]
  by_cases hkp : k + p = 0
  · simp only [hkp, and_self, ite_true]; rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h])
      (absurd (Finset.mem_univ k))]; simp only [ite_true, eq_neg_of_add_eq_zero_left hkp]
    field_simp [pow_ne_zero d (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne N))]
  · simp only [hkp, and_false, ite_false]; exact Finset.sum_eq_zero fun q _ ↦ by
      split_ifs <;> simp_all [neg_eq_iff_eq_neg, add_eq_zero_iff_eq_neg]
private lemma euclid_sum_sq {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) : ∑ a, k a ^ 2 = ‖k‖ ^ 2 := by
  simpa [norm_eq_abs, sq_abs] using (EuclideanSpace.real_norm_sq_eq k).symm
/-- Tree-level continuum current spectral sum (`eq:final_corr_fn_app_der`, `eq:sp_dens_j`). -/
theorem treeLevelCurrentSpectralDiagramSum {d : ℕ} (lam V η : ℝ) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) (a b : Fin d) : (4 * lam / V) * (if a = b then (1 : ℝ) else 0) * ‖k‖ ^ (-η) -
      (8 * lam / V) * (k a * k b / ‖k‖ ^ 2) * ‖k‖ ^ (-η) + (4 * lam / V) * (∑ l : Fin d, k a *
      k b * k l ^ 2 / ‖k‖ ^ 4) * ‖k‖ ^ (-η) = continuumCurrentSpectralTensor lam V η k a b := by
  have hs : (∑ l, k a * k b * k l ^ 2 / ‖k‖ ^ 4) = k a * k b / ‖k‖ ^ 2 := by
    rw [← Finset.sum_div, ← mul_sum, euclid_sum_sq]; field_simp [norm_ne_zero_iff.mpr hk]
  rw [hs, continuumCurrentSpectralTensor_apply]; simp only [hk, ite_false]; ring
/-- Transversality $\sum_a k_a \langle \mathcal{J}^{(a)} \mathcal{J}^{(b)} \rangle = 0$. -/
theorem continuumCurrentSpectralTensor_transversal {d : ℕ} (lam V η : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (b : Fin d) :
    ∑ a : Fin d, k a * continuumCurrentSpectralTensor lam V η k a b = 0 := by
  if hk : k = 0 then subst hk; simp else
  simp_rw [continuumCurrentSpectralTensor_apply, hk, ite_false, show ∀ a, k a * ((4 * lam / V) *
    ((if a = b then 1 else 0) - k a * k b / ‖k‖ ^ 2) * ‖k‖ ^ (-η)) = (4 * lam / V * ‖k‖ ^ (-η)) *
    ((if a = b then k a else 0) - k a ^ 2 * k b / ‖k‖ ^ 2) from fun _ ↦ by split_ifs <;> ring,
    ← mul_sum, sum_sub_distrib, ← Finset.sum_div, ← sum_mul, euclid_sum_sq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; field_simp [norm_ne_zero_iff.mpr hk]; ring
/-- Trace of the continuum current spectral density tensor for `k ≠ 0`. -/
theorem continuumCurrentSpectralTensor_trace {d : ℕ} (lam V η : ℝ) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) : ∑ a : Fin d, continuumCurrentSpectralTensor lam V η k a a = ((d : ℝ) - 1) *
      (4 * lam / V) * ‖k‖ ^ (-η) := by
  simp only [continuumCurrentSpectralTensor_apply, hk, ite_false, ite_true, show ∀ a : Fin d,
    (4 * lam / V) * (1 - k a * k a / ‖k‖ ^ 2) * ‖k‖ ^ (-η) = (4 * lam / V * ‖k‖ ^ (-η)) *
      (1 - k a ^ 2 / ‖k‖ ^ 2) from fun _ ↦ by ring, ← mul_sum, sum_sub_distrib, ← Finset.sum_div,
    euclid_sum_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))]; simp; ring
/-- Hyperuniformity for $\eta < 0$: the spectral tensor vanishes as $\mathbf{k} \to 0$. -/
theorem continuumCurrentSpectralTensor_tendsto_zero {d : ℕ} (lam V : ℝ) {η : ℝ} (hη : η < 0)
    (a b : Fin d) : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ continuumCurrentSpectralTensor lam
      V η k a b) (𝓝[≠] 0) (𝓝 0) := by
  have hb (k : EuclideanSpace ℝ (Fin d)) : ‖continuumCurrentSpectralTensor lam V η k a b‖ ≤
      (|4 * lam / V| * 2) * ‖k‖ ^ (-η) := by
    rw [continuumCurrentSpectralTensor_apply]
    if hk : k = 0 then simp only [hk, ite_true, norm_zero]; positivity else
    have hl (c : Fin d) : k c ^ 2 ≤ ‖k‖ ^ 2 :=
      euclid_sum_sq k ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    have hp : |k a * k b / ‖k‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_pow, abs_norm]; refine div_le_one_of_le₀ ?_ (sq_nonneg _)
      nlinarith [sq_abs (k a), sq_abs (k b), hl a, hl b, sq_nonneg (|k a| - |k b|)]
    simp only [hk, ite_false, norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg k) _)]
    gcongr; exact (abs_sub _ _).trans (by split_ifs <;> norm_num <;> linarith)
  exact squeeze_zero_norm hb <| by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (norm_zero (E := EuclideanSpace ℝ (Fin d)) ▸
      continuous_norm.tendsto 0)).rpow_const_nhds_zero (neg_pos.mpr hη)).const_mul _
/-- Non-vanishing white-noise ($\eta = 0$) limit for $d \ge 2$ and $\tilde{\lambda}, V > 0$. -/
theorem continuumCurrentSpectralTensor_whiteNoise_not_tendsto_zero {d : ℕ} (hd : 2 ≤ d)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) : (∀ k : EuclideanSpace ℝ (Fin d), k ≠ 0 → ∑ a : Fin
      d, continuumCurrentSpectralTensor lam V 0 k a a = ((d : ℝ) - 1) * (4 * lam / V)) ∧ ¬ Tendsto
      (fun k : EuclideanSpace ℝ (Fin d) ↦ ∑ a : Fin d, continuumCurrentSpectralTensor lam V 0 k a
      a) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun k hk ↦ by simpa using continuumCurrentSpectralTensor_trace lam V 0 hk,
    fun hlim ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, t • e0 ≠ 0 :=
    eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ smul_ne_zero (ne_of_gt ht) fun h ↦ by
      simpa [e0] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) h
  exact absurd (tendsto_const_nhds_iff.mp ((hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ t • e0).tendsto 0).mono_left
      nhdsWithin_le_nhds, hne⟩)).congr' (hne.mono fun _ ht ↦ by
    simpa using continuumCurrentSpectralTensor_trace lam V 0 ht)))
    (mul_pos (sub_pos.mpr ((Nat.one_lt_cast (n := d)).mpr (by omega))) (by positivity)).ne'
/-- **Negative-`η` zero mode** (`supp.tex:1003`): at `k' = 0` and $\eta < 0$,
`‖0‖ ^ (-η) = 0 ≠ 4*lam/V`. -/
theorem erratum_zero_mode_negative_eta {d : ℕ} {lam V η : ℝ} (hlam : 0 < lam) (hV : 0 < V)
    (hη : η < 0) (a b : Fin d) : (4 * lam / V ^ 2) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ (-η) *
      (if a = b then (1 : ℝ) else 0) * V = 0 ∧ (4 * lam / V ^ 2) *
      ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ (-η) * (if a = b then (1 : ℝ) else 0) * V ≠ 4 * lam / V
    := by
  have h0 : (4 * lam / V ^ 2) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ (-η) *
      (if a = b then (1 : ℝ) else 0) * V = 0 := by
    rw [norm_zero, zero_rpow (neg_ne_zero.mpr hη.ne)]; ring
  exact ⟨h0, h0.symm ▸ ne_of_lt (by positivity)⟩
end Papers.arxiv_2109_05288
end
