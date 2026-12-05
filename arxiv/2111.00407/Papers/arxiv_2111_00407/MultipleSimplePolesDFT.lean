module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.MultipleSimplePoles

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# DFT Parametrization and SNP Optimization Setup for Multiple Simple Dominant Poles

Real discrete Fourier transform / Vandermonde matrix orthogonality, constraint equivalences,
infinite-horizon and truncated regularized identification objectives, and finite-dimensional QP
equivalence bridges for Section 7.2 of M. Khosravi and R. S. Smith, *Regularized Identification
with Internal Positivity Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean
axioms (see `MultipleSimplePolesQP` for the representer and horizon-stabilization theorem).

## Main declarations

- **DFT / Vandermonde matrices and constraint equivalences**: `matVr`, `matVi`, `matD`, `matBr`,
  `matBi`, `matE`, `dft_matrix_orthogonality`, `snpDominantMode_mulVec`, `snpImagMode_mulVec`,
  `snp_dft_existsUnique`, `snpImagConstraint_zero_first`, `snp_imagConstraint_iff`,
  `snp_liminf_ge_iff_matVr_add_matVi_ge`, `mem_cyclicDomModeSet_iff_exists_dft`.
- **Infinite and finite-dimensional SNP convex quadratic program definitions and bridges**:
  `snpEmpiricalLoss`, `snpRegObjective`, `snpAllPositivitySet`, `snpTruncPositivitySet`,
  `J_F_SNP`, `J_inf_SNP`, `J_trunc_SNP`, `snpQPObjective`, `snpQPObjectiveVerbatim`,
  `IsSNPQPFeasible`, `snp_readout_expand`, `matD_mulVec_Vr_sub_Vi`,
  `snpQPObjective_eq_regObjective`, `isSNPQPFeasible_iff_trunc`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
lines 179--336):
- Empirical loss, infinite-horizon optimization `\label{eqn:opt_h_rank_SNP}`, Vandermonde/readout
  matrices `\label{eqn:mxVm}`, constraint equivalences `\label{eqn:DVrai_DViar_3rd_const}`, and
  QP formulation `\label{eqn:min_rho_x_finite_dim_SNP}`.

## Formalization notes

In Eq. (100) (`sec_007_Extentions.tex`, line 289), the QP data-fit
residual prints $y - B^{\mathrm{r}} \mathbf{a}^{\mathrm{r}} - B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}
- [O\ L] x$ with a minus sign on $B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}$ instead of the plus sign
matching `snpEmpiricalLoss` (line 203). Both `snpQPObjective` and `snpQPObjectiveVerbatim` are
formalized; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 3. DFT / Vandermonde Matrices and Constraint Equivalences -/

/-- Real part $V_m^{\mathrm{r}} \in \mathbb{R}^{m \times n}$ of the $m \times n$ Vandermonde
matrix with entries $\cos(2\pi i j / n)$. -/
noncomputable def matVr (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ))

theorem matVr_def (m n : ℕ) :
    matVr m n = Matrix.of fun i j ↦ Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
lemma matVr_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    matVr m n i j = Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) := by rfl

/-- Imaginary part $V_m^{\mathrm{i}} \in \mathbb{R}^{m \times n}$ of the $m \times n$
Vandermonde matrix with entries $\sin(2\pi i j / n)$. -/
noncomputable def matVi (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ))

theorem matVi_def (m n : ℕ) :
    matVi m n = Matrix.of fun i j ↦ Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
lemma matVi_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    matVi m n i j = Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) := by rfl

/-- Geometric scaling diagonal matrix $D_m = \mathrm{diag}(1, \rho, \dots, \rho^{m-1})$. -/
def matD (ρ : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i : Fin m ↦ ρ ^ i.1

theorem matD_def (ρ : ℝ) (m : ℕ) :
    matD ρ m = Matrix.diagonal fun i : Fin m ↦ ρ ^ i.1 := by rfl

@[simp]
lemma matD_apply (ρ : ℝ) (m : ℕ) (i j : Fin m) :
    matD ρ m i j = if i = j then ρ ^ i.1 else 0 := by
  simp [matD_def, Matrix.diagonal_apply]

/-- Causal readout matrix $B^{\mathrm{r}} \in \mathbb{R}^{n_{\mathscr{D}} \times n}$ of the
real cyclotomic modes with entries $B_{i,j}^{\mathrm{r}} = L_{t_i}^u(f_{\rho,j}^{\mathrm{r}})$. -/
noncomputable def matBr {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    Matrix (Fin n_D) (Fin n) ℝ :=
  Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeRe ρ n j.1)

theorem matBr_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    matBr D ρ n =
      Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeRe ρ n j.1) := by
  rfl

@[simp]
lemma matBr_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (i : Fin n_D) (j : Fin n) :
    matBr D ρ n i j = PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeRe ρ n j.1) := by rfl

/-- Causal readout matrix $B^{\mathrm{i}} \in \mathbb{R}^{n_{\mathscr{D}} \times n}$ of the
imaginary cyclotomic modes with entries $B_{i,j}^{\mathrm{i}} =
L_{t_i}^u(f_{\rho,j}^{\mathrm{i}})$. -/
noncomputable def matBi {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    Matrix (Fin n_D) (Fin n) ℝ :=
  Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeIm ρ n j.1)

theorem matBi_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    matBi D ρ n =
      Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeIm ρ n j.1) := by
  rfl

@[simp]
lemma matBi_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (i : Fin n_D) (j : Fin n) :
    matBi D ρ n i j = PositiveSystem.causalReadoutSeq D.u (D.t i) (snpModeIm ρ n j.1) := by rfl

/-- Regularization selector matrix $E = \mathrm{diag}(0, 1, \dots, 1) \in
\mathbb{R}^{n \times n}$. -/
def matE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j : Fin n ↦ if j.1 = 0 then 0 else 1

theorem matE_def (n : ℕ) :
    matE n = Matrix.diagonal fun j : Fin n ↦ if j.1 = 0 then 0 else 1 := by rfl

@[simp]
lemma matE_apply (n : ℕ) (i j : Fin n) :
    matE n i j = if i = j then (if i.1 = 0 then 0 else 1) else 0 := by
  simp [matE_def, Matrix.diagonal_apply]

private lemma sum_rootUnity_pow {n : ℕ} (hn : 0 < n) (d : ℤ) (hd0 : -(n : ℤ) < d)
    (hd1 : d < n) :
    (∑ i : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * (d : ℂ) / (n : ℂ))) =
      if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hd]
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hzn : z ^ n = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have heq : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hfac : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk' : 2 * ↑Real.pi * Complex.I * ((d : ℂ) / (n : ℂ)) =
          2 * ↑Real.pi * Complex.I * (k : ℂ) := by
        calc 2 * ↑Real.pi * Complex.I * ((d : ℂ) / (n : ℂ))
            = 2 * ↑Real.pi * Complex.I * (d : ℂ) / (n : ℂ) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
          _ = 2 * ↑Real.pi * Complex.I * (k : ℂ) := by ring
      have hdn : (d : ℂ) / (n : ℂ) = (k : ℂ) := mul_left_cancel₀ hfac hk'
      have hd_c : (d : ℂ) = ((k * (n : ℤ) : ℤ) : ℂ) := by
        push_cast; exact (div_eq_iff hn0).mp hdn
      have hd_int : d = k * (n : ℤ) := Int.cast_injective hd_c
      rcases lt_trichotomy k 0 with hklt | rfl | hkgt
      · exfalso; have : k ≤ -1 := by omega
        nlinarith
      · exact hd (by simpa using hd_int)
      · exfalso; have : 1 ≤ k := by omega
        nlinarith
    have hgeom := geom_sum_mul z n
    rw [hzn, sub_self, mul_eq_zero] at hgeom
    have hsum0 := hgeom.resolve_right (sub_ne_zero.mpr hz_ne1)
    rw [← Fin.sum_univ_eq_sum_range] at hsum0
    convert hsum0 using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma dft_entry_exp (n i : ℕ) (j : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) =
      (Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) +
        (Real.sin (2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) * Complex.I := by
  have heq : 2 * ↑Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Complex orthogonality of the $n \times n$ DFT matrix in real/imaginary matrix blocks:
$(V_n^{\mathrm{r}})^\top V_n^{\mathrm{r}} + (V_n^{\mathrm{i}})^\top V_n^{\mathrm{i}} = n I_n$
and $(V_n^{\mathrm{r}})^\top V_n^{\mathrm{i}} - (V_n^{\mathrm{i}})^\top V_n^{\mathrm{r}} = 0$. -/
theorem dft_matrix_orthogonality {n : ℕ} (hn : 0 < n) :
    ((matVr n n)ᵀ * matVr n n + (matVi n n)ᵀ * matVi n n = (n : ℝ) • 1) ∧
      ((matVr n n)ᵀ * matVi n n - (matVi n n)ᵀ * matVr n n = 0) := by
  have hsum : ∀ j k : Fin n,
      ∑ i : Fin n,
        ((Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) -
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I) *
        ((Real.cos (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) +
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I) =
      if j = k then (n : ℂ) else 0 := fun j k ↦ by
    have hterm : ∀ i : Fin n,
        ((Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) -
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I) *
        ((Real.cos (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) +
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * ((k.1 : ℤ) - (j.1 : ℤ) : ℤ) /
          (n : ℂ)) := fun i ↦ by
      have h1 : (Real.cos (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) -
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I =
          Complex.exp (-((2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_sub_sin_I]
      have h2 : (Real.cos (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) +
          (Real.sin (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) : ℂ) * Complex.I =
          Complex.exp (((2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      rw [h1, h2, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hterm]
    have horth := sum_rootUnity_pow hn ((k.1 : ℤ) - (j.1 : ℤ)) (by omega) (by omega)
    have heq_jk : ((k.1 : ℤ) - (j.1 : ℤ) = 0) ↔ j = k := by rw [sub_eq_zero, Fin.ext_iff]; omega
    simpa [heq_jk] using horth
  constructor
  · ext j k
    have hre := congrArg Complex.re (hsum j k)
    simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_add, sub_self] at hre
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hlhs : (∑ i : Fin n,
        ((matVr n n)ᵀ j i * matVr n n i k + (matVi n n)ᵀ j i * matVi n n i k)) =
        if j = k then (n : ℝ) else 0 := by
      convert hre using 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.transpose_apply, matVr_apply, matVi_apply]; ring
      · split_ifs <;> simp
    simpa [mul_ite, mul_one, mul_zero] using hlhs
  · ext j k
    have him := congrArg Complex.im (hsum j k)
    simp only [Complex.im_sum, Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_add, zero_sub] at him
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
      Matrix.zero_apply]
    convert him using 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, matVr_apply, matVi_apply]; ring
    · split_ifs <;> simp

private lemma trig_mod_periodic {n : ℕ} (hn : 0 < n) (k t : ℕ) :
    Real.cos (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * ((t % n : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) ∧
    Real.sin (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) =
      Real.sin (2 * Real.pi * ((t % n : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) := by
  have h1 : 2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ) =
      2 * Real.pi * ((t % n : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) +
        ((k * (t / n) : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [← Nat.mod_add_div t n]
    push_cast; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp
  rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]; exact ⟨rfl, rfl⟩

/-- Matrix-vector evaluation of `snpDominantMode ρ n aRe aIm t` modulo $n$. -/
theorem snpDominantMode_mulVec {ρ : ℝ} {n : ℕ} (hn : 0 < n) (aRe aIm : Fin n → ℝ) (t : ℕ) :
    snpDominantMode ρ n aRe aIm t =
      ρ ^ t * ((matVr n n *ᵥ aRe) ⟨t % n, Nat.mod_lt t hn⟩ -
        (matVi n n *ᵥ aIm) ⟨t % n, Nat.mod_lt t hn⟩) := by
  rw [snpDominantMode_apply, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hc, hs⟩ := trig_mod_periodic hn k.1 t
  simp only [snpModeRe_apply, snpModeIm_apply, Matrix.row_apply, matVr_apply, matVi_apply, hc, hs]
  ring

/-- Matrix-vector evaluation of `snpImagMode ρ n aRe aIm t` modulo $n$. -/
theorem snpImagMode_mulVec {ρ : ℝ} {n : ℕ} (hn : 0 < n) (aRe aIm : Fin n → ℝ) (t : ℕ) :
    snpImagMode ρ n aRe aIm t =
      ρ ^ t * ((matVr n n *ᵥ aIm) ⟨t % n, Nat.mod_lt t hn⟩ +
        (matVi n n *ᵥ aRe) ⟨t % n, Nat.mod_lt t hn⟩) := by
  rw [snpImagMode_apply, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hc, hs⟩ := trig_mod_periodic hn k.1 t
  simp only [snpModeRe_apply, snpModeIm_apply, Matrix.row_apply, matVr_apply, matVi_apply, hc, hs]
  ring

/-- **Real Discrete Fourier Transform Parametrization**: for $0 < n$ and every vector
$c : \mathrm{Fin}\;n \to \mathbb{R}$, there exists a unique pair $(a^{\mathrm{r}}, a^{\mathrm{i}})
\in \mathbb{R}^n \times \mathbb{R}^n$ such that $V_n^{\mathrm{r}} a^{\mathrm{r}} -
V_n^{\mathrm{i}} a^{\mathrm{i}} = c$ and $V_n^{\mathrm{r}} a^{\mathrm{i}} +
V_n^{\mathrm{i}} a^{\mathrm{r}} = 0$. -/
theorem snp_dft_existsUnique {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ),
      matVr n n *ᵥ p.1 - matVi n n *ᵥ p.2 = c ∧
      matVr n n *ᵥ p.2 + matVi n n *ᵥ p.1 = 0 := by
  let Vr := matVr n n; let Vi := matVi n n
  obtain ⟨horth1, horth2⟩ := dft_matrix_orthogonality hn
  have hinv_re : ∀ u v : Fin n → ℝ,
      Vrᵀ *ᵥ (Vr *ᵥ u - Vi *ᵥ v) + Viᵀ *ᵥ (Vr *ᵥ v + Vi *ᵥ u) = (n : ℝ) • u := fun u v ↦ by
    calc Vrᵀ *ᵥ (Vr *ᵥ u - Vi *ᵥ v) + Viᵀ *ᵥ (Vr *ᵥ v + Vi *ᵥ u)
        = (Vrᵀ * Vr + Viᵀ * Vi) *ᵥ u - (Vrᵀ * Vi - Viᵀ * Vr) *ᵥ v := by
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
              Matrix.add_mulVec, Matrix.sub_mulVec]; abel
      _ = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u - 0 *ᵥ v := by rw [horth1, horth2]
      _ = (n : ℝ) • u := by simp [Matrix.smul_mulVec]
  have hinv_im : ∀ u v : Fin n → ℝ,
      Vrᵀ *ᵥ (Vr *ᵥ v + Vi *ᵥ u) - Viᵀ *ᵥ (Vr *ᵥ u - Vi *ᵥ v) = (n : ℝ) • v := fun u v ↦ by
    calc Vrᵀ *ᵥ (Vr *ᵥ v + Vi *ᵥ u) - Viᵀ *ᵥ (Vr *ᵥ u - Vi *ᵥ v)
        = (Vrᵀ * Vr + Viᵀ * Vi) *ᵥ v + (Vrᵀ * Vi - Viᵀ * Vr) *ᵥ u := by
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
              Matrix.add_mulVec, Matrix.sub_mulVec]; abel
      _ = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v + 0 *ᵥ u := by rw [horth1, horth2]
      _ = (n : ℝ) • v := by simp [Matrix.smul_mulVec]
  have hVrT : Vrᵀ = Vr := by
    ext i j; simp only [Vr, Matrix.transpose_apply, matVr_apply]; congr 1; ring
  have hViT : Viᵀ = Vi := by
    ext i j; simp only [Vi, Matrix.transpose_apply, matVi_apply]; congr 1; ring
  have hsymm_re : Vr * Vrᵀ + Vi * Viᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hVrT, hViT]; simpa [Vr, Vi, hVrT, hViT] using horth1
  have hsymm_im : Vi * Vrᵀ - Vr * Viᵀ = 0 := by
    rw [hVrT, hViT]
    have h2 := congrArg Neg.neg horth2; rw [neg_zero, neg_sub] at h2
    simpa [Vr, Vi, hVrT, hViT] using h2
  let aRe : Fin n → ℝ := ((n : ℝ)⁻¹) • (Vrᵀ *ᵥ c)
  let aIm : Fin n → ℝ := (-(n : ℝ)⁻¹) • (Viᵀ *ᵥ c)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have haRe_sol : Vr *ᵥ aRe - Vi *ᵥ aIm = c := by
    dsimp [aRe, aIm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      neg_smul, sub_neg_eq_add, ← smul_add, ← Matrix.add_mulVec, hsymm_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have haIm_sol : Vr *ᵥ aIm + Vi *ᵥ aRe = 0 := by
    dsimp [aRe, aIm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub, ← Matrix.sub_mulVec, hsymm_im,
      Matrix.zero_mulVec, smul_zero]
  refine ⟨(aRe, aIm), ⟨haRe_sol, haIm_sol⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨h1, h2⟩
  have hu : (n : ℝ) • u = (n : ℝ) • aRe := by
    rw [← hinv_re u v, h1, h2, ← hinv_re aRe aIm, haRe_sol, haIm_sol]
  have hv : (n : ℝ) • v = (n : ℝ) • aIm := by
    rw [← hinv_im u v, h1, h2, ← hinv_im aRe aIm, haRe_sol, haIm_sol]
  exact Prod.ext (smul_right_injective (Fin n → ℝ) hn0 hu)
    (smul_right_injective (Fin n → ℝ) hn0 hv)

/-- **Zero-mean imaginary mode**: if $V_n^{\mathrm{r}} a^{\mathrm{i}} +
V_n^{\mathrm{i}} a^{\mathrm{r}} = 0$ with $n > 0$, then $a_0^{\mathrm{i}} = 0$. (This explains why
$\|E a^{\mathrm{i}}\|_2^2$ with $E = \mathrm{diag}(0, 1, \dots, 1)$ still strictly controls
$a^{\mathrm{i}}$.) -/
theorem snpImagConstraint_zero_first {n : ℕ} (hn : 0 < n) {aRe aIm : Fin n → ℝ}
    (h : matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0) :
    aIm ⟨0, hn⟩ = 0 := by
  have hsum_rows : ∑ i : Fin n, (matVr n n *ᵥ aIm + matVi n n *ᵥ aRe) i = 0 := by rw [h]; simp
  have hcos_sum : ∀ k : Fin n, (∑ i : Fin n, matVr n n i k) = if k.1 = 0 then (n : ℝ) else 0 :=
    fun k ↦ by
      have h0 := congrArg Complex.re (sum_rootUnity_pow hn (k.1 : ℤ) (by omega) (by omega))
      simp_rw [dft_entry_exp] at h0
      simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Int.cast_natCast] at h0
      rw [show (∑ i : Fin n, matVr n n i k) =
          ∑ i : Fin n, Real.cos (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) from rfl, h0]
      split_ifs with hk0 hk0'
      · simp
      · exfalso; exact hk0' (by omega)
      · exfalso; exact hk0 (by omega)
      · simp
  have hsin_sum : ∀ k : Fin n, (∑ i : Fin n, matVi n n i k) = 0 := fun k ↦ by
    have h0 := congrArg Complex.im (sum_rootUnity_pow hn (k.1 : ℤ) (by omega) (by omega))
    simp_rw [dft_entry_exp] at h0
    simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, add_zero, zero_add,
      Int.cast_natCast] at h0
    rw [show (∑ i : Fin n, matVi n n i k) =
        ∑ i : Fin n, Real.sin (2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) from rfl, h0]
    split_ifs <;> simp
  have hsimp : ∑ i : Fin n, (matVr n n *ᵥ aIm + matVi n n *ᵥ aRe) i = (n : ℝ) * aIm ⟨0, hn⟩ := by
    simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ k : Fin n, matVr n n i k * aIm k) = (n : ℝ) * aIm ⟨0, hn⟩ := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcos_sum]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro k _ hk; simp [show k.1 ≠ 0 from fun h0 ↦ hk (Fin.ext h0)]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    have h2 : (∑ i : Fin n, ∑ k : Fin n, matVi n n i k * aRe k) = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hsin_sum, zero_mul, Finset.sum_const_zero]
    rw [h1, h2, add_zero]
  rw [hsimp] at hsum_rows
  exact (mul_eq_zero.mp hsum_rows).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Equivalence of the infinite imaginary-vanishing constraint with the $n \times n$ linear
system $V_n^{\mathrm{r}} a^{\mathrm{i}} + V_n^{\mathrm{i}} a^{\mathrm{r}} = 0$. -/
theorem snp_imagConstraint_iff {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (aRe aIm : Fin n → ℝ) :
    (∀ t : ℕ, snpImagMode ρ n aRe aIm t = 0) ↔
      matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0 := by
  constructor
  · intro h; ext r
    have ht := h r.1
    rw [snpImagMode_mulVec hn] at ht
    have hmod : (⟨r.1 % n, Nat.mod_lt r.1 hn⟩ : Fin n) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
    rw [hmod] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero r.1 hρ.ne')
  · intro h t
    rw [snpImagMode_mulVec hn]
    have h0 := congrFun h ⟨t % n, Nat.mod_lt t hn⟩
    rw [Pi.add_apply] at h0; simp [h0]

/-- Entry-permutation identity
$(V_n^{\mathrm{r}} a^{\mathrm{r}} - V_n^{\mathrm{i}} a^{\mathrm{i}})_{(n - i) \bmod n} =
(V_n^{\mathrm{r}} a^{\mathrm{r}} + V_n^{\mathrm{i}} a^{\mathrm{i}})_i$, showing that the paper's
constraint $V_n^{\mathrm{r}} a^{\mathrm{r}} + V_n^{\mathrm{i}} a^{\mathrm{i}} \ge a_{\min}
\mathbf{1}_n$ is exact. -/
theorem snp_liminf_ge_iff_matVr_add_matVi_ge {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (aRe aIm : Fin n → ℝ) (a_min : ℝ) :
    (∀ t : ℕ, a_min ≤ snpDominantMode ρ n aRe aIm t / ρ ^ t) ↔
      ∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r := by
  have htrig_neg : ∀ (i k : Fin n),
      matVr n n ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩ k = matVr n n i k ∧
      matVi n n ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩ k = -matVi n n i k := fun i k ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
    · simp [matVr_apply, matVi_apply, hi0.symm]
    · have hmod : (n - i.1) % n = n - i.1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 2 * Real.pi * (((n - i.1) % n : ℕ) : ℝ) * (k.1 : ℝ) / (n : ℝ) =
          -(2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) + (k.1 : ℝ) * (2 * Real.pi) := by
        rw [hmod, Nat.cast_sub i.2.le]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp; ring
      exact ⟨by simp only [matVr_apply, h2, Real.cos_add_nat_mul_two_pi, Real.cos_neg],
        by simp only [matVi_apply, h2, Real.sin_add_nat_mul_two_pi, Real.sin_neg]⟩
  have hperm : ∀ i : Fin n,
      (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩ =
        (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) i := fun i ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hc, hs⟩ := htrig_neg i k; rw [hc, hs]; ring
  have hinv_perm : ∀ r : Fin n,
      (⟨(n - (⟨(n - r.1) % n, Nat.mod_lt _ hn⟩ : Fin n).1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        r := fun r ↦ Fin.ext (by
    rcases eq_or_lt_of_le (Nat.zero_le r.1) with hr0 | hrpos
    · simp [hr0.symm]
    · have h1 : (n - r.1) % n = n - r.1 := Nat.mod_eq_of_lt (by omega)
      dsimp only; rw [h1, show n - (n - r.1) = r.1 by omega, Nat.mod_eq_of_lt r.2])
  constructor
  · intro ht r
    let j : Fin n := ⟨(n - r.1) % n, Nat.mod_lt _ hn⟩
    have hj := ht j.1
    rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero j.1 hρ.ne')] at hj
    have hidx : (⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    have hperm_r : (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) j =
        (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r := hperm r
    rw [hidx] at hj; change a_min ≤ (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) j at hj
    rwa [hperm_r] at hj
  · intro hr t
    let i : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    let j : Fin n := ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩
    have hperm_j : (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) i =
        (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) j := by
      rw [← hinv_perm i]; exact hperm j
    rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero t hρ.ne')]
    change a_min ≤ (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) i
    rw [hperm_j]; exact hr j

/-- Periodicity-based equivalence between the $\mathrm{EReal}$ lower limit
$\liminf_{t \to \infty} \rho^{-t} f_t \ge a_{\min}$ in `\label{eqn:opt_h_rank_SNP}` (line 234) and
the finite system $V_n^{\mathrm{r}} a^{\mathrm{r}} + V_n^{\mathrm{i}} a^{\mathrm{i}} \ge
a_{\min} \mathbf{1}_n$ (line 267). -/
theorem snp_ereal_liminf_ge_iff_matVr_add_matVi_ge {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (aRe aIm : Fin n → ℝ) (a_min : ℝ) :
    (a_min : EReal) ≤
        Filter.liminf
          (fun t : ℕ ↦ ((snpDominantMode ρ n aRe aIm t / ρ ^ t : ℝ) : EReal))
          Filter.atTop ↔
      ∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r := by
  constructor
  · intro hlim r
    let j₀ : ℕ := (n - r.1) % n
    let c_r : ℝ := (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r
    have heq_sub : ∀ k : ℕ,
        snpDominantMode ρ n aRe aIm (n * k + j₀) / ρ ^ (n * k + j₀) = c_r := fun k ↦ by
      rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero _ hρ.ne')]
      have hmod : (n * k + j₀) % n = j₀ := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
      change (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) ⟨(n * k + j₀) % n, _⟩ = c_r
      have hidx : (⟨(n * k + j₀) % n, Nat.mod_lt (n * k + j₀) hn⟩ : Fin n) =
          ⟨j₀, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hidx]
      by_cases hj : r.1 = 0
      · have hmod0 : j₀ = 0 := by dsimp [j₀]; simp [hj]
        have hidx0 : (⟨j₀, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hmod0
        have hr0 : r = ⟨0, hn⟩ := Fin.ext hj
        rw [hidx0]
        simp only [c_r, hr0, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_apply, dotProduct,
          Matrix.row_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [matVr_apply, matVi_apply]
      · have hmod' : (n - r.1) % n = n - r.1 := Nat.mod_eq_of_lt (by omega)
        have hidxj : (⟨j₀, Nat.mod_lt _ hn⟩ : Fin n) = ⟨n - r.1, by omega⟩ :=
          Fin.ext (by dsimp [j₀]; exact hmod')
        rw [hidxj]
        simp only [c_r, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_apply, dotProduct,
          Matrix.row_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h2 : 2 * Real.pi * ((n - r.1 : ℕ) : ℝ) * (l.1 : ℝ) / (n : ℝ) =
            -(2 * Real.pi * (r.1 : ℝ) * (l.1 : ℝ) / (n : ℝ)) + (l.1 : ℝ) * (2 * Real.pi) := by
          rw [Nat.cast_sub r.2.le]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp; ring
        simp only [matVr_apply, matVi_apply, h2, Real.cos_add_nat_mul_two_pi, Real.cos_neg,
          Real.sin_add_nat_mul_two_pi, Real.sin_neg]
        ring
    have hfreq : ∃ᶠ t : ℕ in Filter.atTop,
        ((snpDominantMode ρ n aRe aIm t / ρ ^ t : ℝ) : EReal) ≤ (c_r : EReal) := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨n * N + j₀, le_trans (Nat.le_mul_of_pos_left N hn) (Nat.le_add_right _ _), ?_⟩
      rw [heq_sub N]
    exact EReal.coe_le_coe_iff.mp (hlim.trans (Filter.liminf_le_of_frequently_le hfreq))
  · intro hr
    have ht := (snp_liminf_ge_iff_matVr_add_matVi_ge hρ hn aRe aIm a_min).mpr hr
    exact Filter.le_liminf_of_le
      (h := Filter.Eventually.of_forall fun t ↦ EReal.coe_le_coe_iff.mpr (ht t))

/-- Real DFT parametrization of `cyclicDomModeSet ρ n` via `(aRe, aIm)` satisfying
`matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0` and `a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r`. -/
theorem mem_cyclicDomModeSet_iff_exists_dft {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ}
    (hn : 0 < n) {f : ℕ → ℝ} :
    f ∈ cyclicDomModeSet ρ n ↔
      ∃ aRe aIm : Fin n → ℝ,
        matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0 ∧
        (∀ r : Fin n, 0 < (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r) ∧
        f = snpDominantMode ρ n aRe aIm := by
  have _hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [mem_cyclicDomModeSet_iff_periodic hρ0 hρ1 hn]
  constructor
  · rintro ⟨c, hc_pos, hf_eq⟩
    obtain ⟨⟨aRe, aIm⟩, ⟨hre, him⟩, _⟩ := snp_dft_existsUnique hn c
    dsimp only at hre him
    refine ⟨aRe, aIm, him, fun r ↦ ?_, funext fun t ↦ ?_⟩
    · let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      have ha_min : 0 < a_min := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hc_pos s
      have ht_ge : ∀ t : ℕ, a_min ≤ snpDominantMode ρ n aRe aIm t / ρ ^ t := fun t ↦ by
        rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero t hρ0.ne')]
        change a_min ≤ (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) ⟨t % n, Nat.mod_lt t hn⟩
        rw [hre]; exact Finset.inf'_le c (Finset.mem_univ _)
      exact ha_min.trans_le ((snp_liminf_ge_iff_matVr_add_matVi_ge hρ0 hn aRe aIm a_min).mp ht_ge r)
    · rw [hf_eq t, snpDominantMode_mulVec hn]
      change c ⟨t % n, Nat.mod_lt t hn⟩ * ρ ^ t =
        ρ ^ t * (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) ⟨t % n, Nat.mod_lt t hn⟩
      rw [hre, mul_comm]
  · rintro ⟨aRe, aIm, _, hpos, rfl⟩
    let c : Fin n → ℝ := fun r ↦ (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) r
    let a_min : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty
        (fun r : Fin n ↦ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r)
    have ha_min : 0 < a_min := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hpos s
    have ht_ge := (snp_liminf_ge_iff_matVr_add_matVi_ge hρ0 hn aRe aIm a_min).mpr
      (fun s ↦ Finset.inf'_le _ (Finset.mem_univ s))
    refine ⟨c, fun r ↦ ha_min.trans_le ?_, fun t ↦ ?_⟩
    · have h := ht_ge r.1
      rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero r.1 hρ0.ne')] at h
      have hidx : (⟨r.1 % n, Nat.mod_lt r.1 hn⟩ : Fin n) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
      rwa [hidx] at h
    · rw [snpDominantMode_mulVec hn, mul_comm]; rfl

/-! ### 4. SNP Infinite and Finite-Dimensional Optimization Problems -/

/-- Empirical squared-error loss $\mathcal{E}_\rho^{(n)}(a^{\mathrm{r}}, a^{\mathrm{i}}, h)$
for multiple simple dominant pole identification. -/
noncomputable def snpEmpiricalLoss {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (aRe aIm : Fin n → ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n_D,
    (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n aRe aIm) -
      PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2

theorem snpEmpiricalLoss_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (aRe aIm : Fin n → ℝ) (h : ℕ → ℝ) :
    snpEmpiricalLoss D ρ n aRe aIm h =
      ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n aRe aIm) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

@[simp]
lemma snpEmpiricalLoss_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (aRe aIm : Fin n → ℝ) (h : ℕ → ℝ) :
    snpEmpiricalLoss D ρ n aRe aIm h =
      ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n aRe aIm) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

/-- Regularized objective $\mathcal{E}_\rho^{(n)}(a^{\mathrm{r}}, a^{\mathrm{i}}, h) +
\lambda \|h\|_H^2 + \varepsilon \|E a^{\mathrm{r}}\|_2^2 +
\varepsilon \|E a^{\mathrm{i}}\|_2^2$. -/
noncomputable def snpRegObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (aRe aIm : Fin n → ℝ) (h : H) : ℝ :=
  snpEmpiricalLoss D ρ n aRe aIm h + lam * ‖h‖ ^ 2 +
    eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
    eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2)

theorem snpRegObjective_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (aRe aIm : Fin n → ℝ) (h : H) :
    snpRegObjective D ρ n lam eps aRe aIm h =
      snpEmpiricalLoss D ρ n aRe aIm h + lam * ‖h‖ ^ 2 +
        eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) := by rfl

@[simp]
lemma snpRegObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (aRe aIm : Fin n → ℝ) (h : H) :
    snpRegObjective D ρ n lam eps aRe aIm h =
      snpEmpiricalLoss D ρ n aRe aIm h + lam * ‖h‖ ^ 2 +
        eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) := by rfl

/-- Infinite-horizon SNP positivity constraint set encoding nonnegativity of $h + f$, vanishing
of the imaginary mode, and uniform lower bound $a_{\min} \le \rho^{-t} f_t$ (equivalently
$\liminf_{t \to \infty} \rho^{-t} f_t \ge a_{\min}$). -/
def snpAllPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ) × H) :=
  {v | (∀ t : ℕ, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
    (∀ t : ℕ, snpImagMode ρ n v.1 v.2.1 t = 0) ∧
    (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r)}

theorem snpAllPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) :
    snpAllPositivitySet (H := H) ρ n a_min =
      {v | (∀ t : ℕ, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
        (∀ t : ℕ, snpImagMode ρ n v.1 v.2.1 t = 0) ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r)} := by rfl

@[simp]
lemma mem_snpAllPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ : ℝ} {n : ℕ} {a_min : ℝ} {v : (Fin n → ℝ) × (Fin n → ℝ) × H} :
    v ∈ snpAllPositivitySet ρ n a_min ↔
      (∀ t : ℕ, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
        (∀ t : ℕ, snpImagMode ρ n v.1 v.2.1 t = 0) ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r) := by rfl

/-- Truncated horizon-$m$ SNP constraint set. -/
def snpTruncPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) (m : ℕ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ) × H) :=
  {v | (∀ t ≤ m, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
    matVr n n *ᵥ v.2.1 + matVi n n *ᵥ v.1 = 0 ∧
    (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r)}

theorem snpTruncPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) (m : ℕ) :
    snpTruncPositivitySet (H := H) ρ n a_min m =
      {v | (∀ t ≤ m, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
        matVr n n *ᵥ v.2.1 + matVi n n *ᵥ v.1 = 0 ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r)} := by rfl

@[simp]
lemma mem_snpTruncPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ : ℝ} {n : ℕ} {a_min : ℝ} {m : ℕ}
    {v : (Fin n → ℝ) × (Fin n → ℝ) × H} :
    v ∈ snpTruncPositivitySet ρ n a_min m ↔
      (∀ t ≤ m, 0 ≤ v.2.2 t + snpDominantMode ρ n v.1 v.2.1 t) ∧
        matVr n n *ᵥ v.2.1 + matVi n n *ᵥ v.1 = 0 ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ v.1 + matVi n n *ᵥ v.2.1) r) := by rfl

/-- Exact extended-real finite-Hankel-rank SNP objective `\label{eqn:opt_h_rank_SNP}`. -/
noncomputable def J_F_SNP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (v : (Fin n → ℝ) × (Fin n → ℝ) × H) : WithTop ℝ :=
  (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (snpAllPositivitySet ρ n a_min) v +
    indicatorWithTop (finiteRankSubspaceSet H) v.2.2

theorem J_F_SNP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (a_min lam eps : ℝ)
    (v : (Fin n → ℝ) × (Fin n → ℝ) × H) :
    J_F_SNP D ρ n a_min lam eps v =
      (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (snpAllPositivitySet ρ n a_min) v +
        indicatorWithTop (finiteRankSubspaceSet H) v.2.2 := by rfl

/-- Relaxed infinite-horizon extended-real SNP objective. -/
noncomputable def J_inf_SNP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (v : (Fin n → ℝ) × (Fin n → ℝ) × H) : WithTop ℝ :=
  (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (snpAllPositivitySet ρ n a_min) v

theorem J_inf_SNP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (a_min lam eps : ℝ)
    (v : (Fin n → ℝ) × (Fin n → ℝ) × H) :
    J_inf_SNP D ρ n a_min lam eps v =
      (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (snpAllPositivitySet ρ n a_min) v := by rfl

/-- Truncated horizon-$m$ extended-real SNP objective. -/
noncomputable def J_trunc_SNP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (m : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ) × H) : WithTop ℝ :=
  (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (snpTruncPositivitySet ρ n a_min m) v

theorem J_trunc_SNP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (m : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ) × H) :
    J_trunc_SNP D ρ n a_min lam eps m v =
      (snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (snpTruncPositivitySet ρ n a_min m) v := by rfl

/-- Repaired SNP QP objective $\|y - B^{\mathrm{r}} a^{\mathrm{r}} + B^{\mathrm{i}}
a^{\mathrm{i}} - [O\ L] x\|_2^2 + \lambda x^\top \begin{bmatrix} O & L \\ L^\top & K
\end{bmatrix} x + \varepsilon \|E a^{\mathrm{r}}\|_2^2 +
\varepsilon \|E a^{\mathrm{i}}\|_2^2$. -/
noncomputable def snpQPObjective {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) : ℝ :=
  (∑ i : Fin n_D,
      (vecY D i - (matBr D ρ n *ᵥ aRe) i + (matBi D ρ n *ᵥ aIm) i -
        (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
    lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
    eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
    eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2)

theorem snpQPObjective_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    snpQPObjective K D ρ n lam eps m aRe aIm x =
      (∑ i : Fin n_D,
          (vecY D i - (matBr D ρ n *ᵥ aRe) i + (matBi D ρ n *ᵥ aIm) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) := by rfl

@[simp]
lemma snpQPObjective_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    snpQPObjective K D ρ n lam eps m aRe aIm x =
      (∑ i : Fin n_D,
          (vecY D i - (matBr D ρ n *ᵥ aRe) i + (matBi D ρ n *ᵥ aIm) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) := by rfl

/-- Verbatim SNP QP objective from `\label{eqn:min_rho_x_finite_dim_SNP}` (line 289), with
$- B^{\mathrm{i}} a^{\mathrm{i}}$ instead of $+ B^{\mathrm{i}} a^{\mathrm{i}}$, retained for errata
analysis. -/
noncomputable def snpQPObjectiveVerbatim {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) : ℝ :=
  (∑ i : Fin n_D,
      (vecY D i - (matBr D ρ n *ᵥ aRe) i - (matBi D ρ n *ᵥ aIm) i -
        (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
    lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
    eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
    eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2)

theorem snpQPObjectiveVerbatim_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    snpQPObjectiveVerbatim K D ρ n lam eps m aRe aIm x =
      (∑ i : Fin n_D,
          (vecY D i - (matBr D ρ n *ᵥ aRe) i - (matBi D ρ n *ᵥ aIm) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aRe) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) := by rfl

/-- Feasibility predicate of the finite-dimensional SNP convex quadratic program
`\label{eqn:min_rho_x_finite_dim_SNP}`. -/
def IsSNPQPFeasible {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (ρ : ℝ) (n : ℕ)
    (a_min : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) : Prop :=
  (∀ s : Fin (m + 1),
      0 ≤ (qpPosMatrix K u t m *ᵥ x +
        matD ρ (m + 1) *ᵥ (matVr (m + 1) n *ᵥ aRe - matVi (m + 1) n *ᵥ aIm)) s) ∧
    matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0 ∧
    (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r)

theorem isSNPQPFeasible_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (ρ : ℝ)
    (n : ℕ) (a_min : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    IsSNPQPFeasible K u t ρ n a_min m aRe aIm x =
      ((∀ s : Fin (m + 1),
          0 ≤ (qpPosMatrix K u t m *ᵥ x +
            matD ρ (m + 1) *ᵥ (matVr (m + 1) n *ᵥ aRe - matVi (m + 1) n *ᵥ aIm)) s) ∧
        matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0 ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r)) := by rfl

@[simp]
lemma isSNPQPFeasible_iff {n_D : ℕ} {K : ℕ → ℕ → ℝ} {u : ℤ → ℝ} {t : Fin n_D → ℤ} {ρ : ℝ}
    {n : ℕ} {a_min : ℝ} {m : ℕ} {aRe aIm : Fin n → ℝ} {x : Fin (n_D + (m + 1)) → ℝ} :
    IsSNPQPFeasible K u t ρ n a_min m aRe aIm x ↔
      (∀ s : Fin (m + 1),
          0 ≤ (qpPosMatrix K u t m *ᵥ x +
            matD ρ (m + 1) *ᵥ (matVr (m + 1) n *ᵥ aRe - matVi (m + 1) n *ᵥ aIm)) s) ∧
        matVr n n *ᵥ aIm + matVi n n *ᵥ aRe = 0 ∧
        (∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ aIm) r) := by rfl

/-! ### 5. Bridge Lemmas for SNP Quadratic Program Equivalence -/

/-- Matrix-vector expansion of the causal readout of `snpDominantMode ρ n aRe aIm`. -/
theorem snp_readout_expand {n_D n : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (ρ : ℝ) (aRe aIm : Fin n → ℝ) (i : Fin n_D) :
    PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n aRe aIm) =
      (matBr D ρ n *ᵥ aRe) i - (matBi D ρ n *ᵥ aIm) i := by
  have hu0 := (vanishesBefore_iff.mp hu).2
  rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t i), Matrix.mulVec_apply,
    Matrix.mulVec_apply, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n,
      Matrix.row (matBr D ρ n) i k * aRe k - Matrix.row (matBi D ρ n) i k * aIm k =
        ∑ s ∈ Finset.range (D.t i + 1 - t_min).toNat,
          (aRe k * snpModeRe ρ n k.1 s - aIm k * snpModeIm ρ n k.1 s) *
            D.u (D.t i - s) := fun k ↦ by
    simp only [Matrix.row_apply, matBr_apply, matBi_apply,
      PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t i),
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [snpDominantMode_apply, Finset.sum_mul]

/-- Entrywise expansion of $D_{m+1} (V_{m+1}^{\mathrm{r}} a^{\mathrm{r}} -
V_{m+1}^{\mathrm{i}} a^{\mathrm{i}})$ as `snpDominantMode ρ n aRe aIm`. -/
theorem matD_mulVec_Vr_sub_Vi (ρ : ℝ) (m n : ℕ) (aRe aIm : Fin n → ℝ) (s : Fin (m + 1)) :
    (matD ρ (m + 1) *ᵥ (matVr (m + 1) n *ᵥ aRe - matVi (m + 1) n *ᵥ aIm)) s =
      snpDominantMode ρ n aRe aIm s.1 := by
  rw [matD_def, Matrix.mulVec_diagonal, Pi.sub_apply, Matrix.mulVec_apply, Matrix.mulVec_apply,
    dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum, snpDominantMode_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.row_apply, matVr_apply, matVi_apply, snpModeRe_apply, snpModeIm_apply]
  rw [mul_right_comm (2 * Real.pi) (s.1 : ℝ) (k.1 : ℝ)]
  ring

/-- Exact equality between `snpQPObjective` at $(a^{\mathrm{r}}, a^{\mathrm{i}}, x)$ and
`snpRegObjective` at
$(a^{\mathrm{r}}, a^{\mathrm{i}}, \mathrm{reconstructH}\;H\;D\;t_{\min}\;m\;x)$. -/
theorem snpQPObjective_eq_regObjective {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D n : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ρ lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    snpQPObjective K D ρ n lam eps m aRe aIm x =
      snpRegObjective D ρ n lam eps aRe aIm (reconstructH H D t_min m x) := by
  rw [snpQPObjective_def, snpRegObjective_def, snpEmpiricalLoss_def,
    ← reconstructH_norm_sq hKH D hu m x]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecY_apply, reconstructH_causalReadout hKH D hu m x i, snp_readout_expand D hu ρ aRe aIm i]
  ring

/-- Equivalence between finite-dimensional SNP QP feasibility and membership of
`(aRe, aIm, reconstructH H D t_min m x)` in `snpTruncPositivitySet ρ n a_min m`. -/
theorem isSNPQPFeasible_iff_trunc {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D n : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ρ : ℝ) (a_min : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    IsSNPQPFeasible K D.u D.t ρ n a_min m aRe aIm x ↔
      (aRe, aIm, reconstructH H D t_min m x) ∈ snpTruncPositivitySet ρ n a_min m := by
  rw [isSNPQPFeasible_iff, mem_snpTruncPositivitySet_iff]
  dsimp only
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hs t htm
    have h := hs ⟨t, Nat.lt_succ_of_le htm⟩
    rw [Pi.add_apply, ← reconstructH_eval_pos hKH D hu m x ⟨t, Nat.lt_succ_of_le htm⟩,
      matD_mulVec_Vr_sub_Vi] at h
    exact h
  · intro ht s
    rw [Pi.add_apply, ← reconstructH_eval_pos hKH D hu m x s, matD_mulVec_Vr_sub_Vi]
    exact ht s.1 (Nat.le_of_lt_succ s.2)

end Papers.arxiv_2111_00407
