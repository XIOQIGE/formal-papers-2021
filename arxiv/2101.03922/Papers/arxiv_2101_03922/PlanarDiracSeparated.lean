module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03922.PlanarDirac

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Massless Dirac Electrons: Separated Wavefunctions & Partner Equations

Formalization of Section 4 (Eqs. 4.11--4.15) of Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian
in a supersymmetric framework* (`main.tex`, lines 258--280):
1. Separated plane-wave spinor ansatz `planarSeparatedSpinor`
   $\Psi(x, y) = e^{i k y}(\psi^+(x), i\psi^-(x))^{\mathsf{T}}$ and action of $H_P$ (at $S = 0$)
   on it (`planarDiracOp_planarSeparatedSpinor`).
2. Equivalence of $H_P \Psi = E\Psi$ with the coupled first-order radial system
   `planarCoupledUpperOp` / `planarCoupledLowerOp` (`planarDirac_eigenvalue_iff_coupled`),
   the repaired $2 \times 2$ radial matrix equation on $(\psi^+, \psi^-)^{\mathsf{T}}$
   (`planarRadialMatrixOp`, `planarRadialMatrixOp_eigenvalue_iff_coupled`), and disproof of the
   source's Eq. (4.12) factor-$i$ mismatch on $(\psi^+, i\psi^-)^{\mathsf{T}}$
   (`erratum_planarDirac_matrix_eq_factor_I`).
3. Disentanglement into second-order partner Schrödinger operators `planarSchrodingerPlusOp` and
   `planarSchrodingerMinusOp` with squared eigenvalue parameter $\mathcal{E}'_0 = (Ec/v_F)^2$
   (`planarSchrodingerPlusOp_eq_comp`, `planarSchrodingerMinusOp_eq_comp`,
   `planarCoupled_implies_schrodinger_sq`), explicit bridge showing $\mathcal{K}_{11}$ and
   $\mathcal{K}_{22}$ (Eqs. 4.8--4.9) restrict to $(v_F/c)^2 H_\pm$ on separated plane waves
   (`planarQuasiK11_planeWave_eq_schrodingerPlus`,
   `planarQuasiK22_planeWave_eq_schrodingerMinus`), and disproof of the source's missing-square
   formula $\mathcal{E}'_0 = Ec/v_F$ on the $n = 1$ Landau-level eigenstate
   (`erratum_planarDirac_disentangled_sq`).

## Main declarations

- `Papers.arxiv_2101_03922.planarSeparatedSpinor`,
  `Papers.arxiv_2101_03922.planarCoupledUpperOp`,
  `Papers.arxiv_2101_03922.planarCoupledLowerOp`,
  `Papers.arxiv_2101_03922.planarRadialMatrixOp`,
  `Papers.arxiv_2101_03922.planarDiracOp_planarSeparatedSpinor`,
  `Papers.arxiv_2101_03922.planarDirac_eigenvalue_iff_coupled`,
  `Papers.arxiv_2101_03922.planarRadialMatrixOp_eigenvalue_iff_coupled`: separated plane-wave
  ansatz, coupled radial operators, and eigenvalue equivalences.
- `Papers.arxiv_2101_03922.planarSchrodingerPlusOp`,
  `Papers.arxiv_2101_03922.planarSchrodingerMinusOp`,
  `Papers.arxiv_2101_03922.planarSchrodingerPlusOp_eq_comp`,
  `Papers.arxiv_2101_03922.planarSchrodingerMinusOp_eq_comp`,
  `Papers.arxiv_2101_03922.planarCoupled_implies_schrodinger_sq`,
  `Papers.arxiv_2101_03922.planarQuasiK11_planeWave_eq_schrodingerPlus`,
  `Papers.arxiv_2101_03922.planarQuasiK22_planeWave_eq_schrodingerMinus`: second-order partner
  Schrödinger operators, factorizations, disentanglement, and identification with $\mathcal{K}_{11},
  \mathcal{K}_{22}$.
- `Papers.arxiv_2101_03922.erratum_planarDirac_matrix_eq_factor_I`,
  `Papers.arxiv_2101_03922.erratum_planarDirac_disentangled_sq`: compiling counterexamples on
  the $n = 1$ Landau-level eigenstate.

## Source correspondence

- Eqs. (4.11)--(4.14) (`main.tex` lines 260--274): `planarSeparatedSpinor`,
  `planarCoupledUpperOp`, `planarCoupledLowerOp`, `planarRadialMatrixOp`,
  `planarDiracOp_planarSeparatedSpinor`, `planarDirac_eigenvalue_iff_coupled`,
  `planarRadialMatrixOp_eigenvalue_iff_coupled`.
- Eq. (4.15) and line 279 (`main.tex` lines 276--279): `planarSchrodingerPlusOp`,
  `planarSchrodingerMinusOp`, `planarSchrodingerPlusOp_eq_comp`,
  `planarSchrodingerMinusOp_eq_comp`, `planarCoupled_implies_schrodinger_sq`,
  `planarQuasiK11_planeWave_eq_schrodingerPlus`,
  `planarQuasiK22_planeWave_eq_schrodingerMinus`.

## Formalization Notes

1. **Erratum 4.1** (`main.tex` lines 266--268): in the reduced $2 \times 2$ matrix equation
   (4.12), the source keeps the factor $i$ inside the column spinor $(\psi^+, i\psi^-)^{\mathsf{T}}$
   after absorbing $i$ into the matrix operator, which yields $i(c\hbar\partial + c\hbar k +
   eA_y)\psi^- = (Ec/v_F)\psi^+$ and $(-c\hbar\partial + c\hbar k + eA_y)\psi^+ =
   i(Ec/v_F)\psi^-$, contradicting $H_P\Psi = E\Psi$ and Eqs. (4.13)--(4.14) whenever $E \ne 0$.
   Disproved in `erratum_planarDirac_matrix_eq_factor_I` and repaired on $(\psi^+, \psi^-)$ in
   `planarRadialMatrixOp_eigenvalue_iff_coupled`.
2. **Erratum 4.2** (`main.tex` line 279): in the disentangled second-order equations (4.15), the
   source writes $\mathcal{E}'_0 = \frac{E c}{v_F}$ instead of $\mathcal{E}'_0 =
   \left(\frac{E c}{v_F}\right)^2$. Disproved in `erratum_planarDirac_disentangled_sq` and
   corrected in `planarCoupled_implies_schrodinger_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03922

section PlanarSeparatedWavefunction

private lemma deriv_const_mul_uncond_sep (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    deriv (fun u ↦ c * ψ u) x = c * deriv ψ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hψ : DifferentiableAt ℝ ψ x
    · exact deriv_const_mul c hψ
    · have hcψ : ¬ DifferentiableAt ℝ (fun u ↦ c * ψ u) x := by
        intro h; apply hψ
        exact (h.const_mul c⁻¹).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [hc])
      rw [deriv_zero_of_not_differentiableAt hcψ, deriv_zero_of_not_differentiableAt hψ, mul_zero]

private lemma hasDerivAt_ofReal_comp_sep {a : ℝ → ℝ} {a' x : ℝ} (ha : HasDerivAt a a' x) :
    HasDerivAt (fun u : ℝ ↦ (a u : ℂ)) (a' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ha

/-- Separated plane-wave spinor ansatz
$\Psi(x, y) = e^{i k y} \begin{pmatrix} \psi^+(x) \\ i \psi^-(x) \end{pmatrix}$. -/
noncomputable def planarSeparatedSpinor (k : ℝ) (ψPlus ψMinus : ℝ → ℂ)
    (x y : ℝ) : Fin 2 → ℂ :=
  fun
    | 0 => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψPlus x
    | 1 => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * ψMinus x)
lemma planarSeparatedSpinor_def (k : ℝ) (ψPlus ψMinus : ℝ → ℂ) :
    planarSeparatedSpinor k ψPlus ψMinus = fun x y ↦ fun
      | 0 => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψPlus x
      | 1 => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * ψMinus x) := rfl
@[simp, grind =] lemma planarSeparatedSpinor_apply_zero (k : ℝ) (ψPlus ψMinus : ℝ → ℂ)
    (x y : ℝ) :
    planarSeparatedSpinor k ψPlus ψMinus x y 0 =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψPlus x := rfl
@[simp, grind =] lemma planarSeparatedSpinor_apply_one (k : ℝ) (ψPlus ψMinus : ℝ → ℂ)
    (x y : ℝ) :
    planarSeparatedSpinor k ψPlus ψMinus x y 1 =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * ψMinus x) := rfl

/-- First-order coupled upper radial operator $(c\hbar \partial_x + c\hbar k + e A_y(x))\psi^-$. -/
noncomputable def planarCoupledUpperOp (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψMinus : ℝ → ℂ) (x : ℝ) : ℂ :=
  (c : ℂ) * (ℏ : ℂ) * deriv ψMinus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψMinus x
lemma planarCoupledUpperOp_def (e c ℏ k : ℝ) (Ay : ℝ → ℝ) :
    planarCoupledUpperOp e c ℏ k Ay = fun ψMinus x ↦
      (c : ℂ) * (ℏ : ℂ) * deriv ψMinus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψMinus x := rfl
@[simp, grind =] lemma planarCoupledUpperOp_apply (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψMinus : ℝ → ℂ) (x : ℝ) :
    planarCoupledUpperOp e c ℏ k Ay ψMinus x =
      (c : ℂ) * (ℏ : ℂ) * deriv ψMinus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψMinus x := rfl

/-- First-order coupled lower radial operator $(-c\hbar \partial_x + c\hbar k + e A_y(x))\psi^+$. -/
noncomputable def planarCoupledLowerOp (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψPlus : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(c : ℂ) * (ℏ : ℂ) * deriv ψPlus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψPlus x
lemma planarCoupledLowerOp_def (e c ℏ k : ℝ) (Ay : ℝ → ℝ) :
    planarCoupledLowerOp e c ℏ k Ay = fun ψPlus x ↦
      -(c : ℂ) * (ℏ : ℂ) * deriv ψPlus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψPlus x := rfl
@[simp, grind =] lemma planarCoupledLowerOp_apply (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψPlus : ℝ → ℂ) (x : ℝ) :
    planarCoupledLowerOp e c ℏ k Ay ψPlus x =
      -(c : ℂ) * (ℏ : ℂ) * deriv ψPlus x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψPlus x := rfl

/-- Reduced $2 \times 2$ radial matrix differential operator
$\begin{pmatrix} 0 & c\hbar\partial_x + c\hbar k + e A_y(x) \\
-c\hbar\partial_x + c\hbar k + e A_y(x) & 0 \end{pmatrix}$ acting on a 1D spinor $\phi$. -/
noncomputable def planarRadialMatrixOp (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  fun
    | 0 => planarCoupledUpperOp e c ℏ k Ay (fun u ↦ φ u 1) x
    | 1 => planarCoupledLowerOp e c ℏ k Ay (fun u ↦ φ u 0) x
lemma planarRadialMatrixOp_def (e c ℏ k : ℝ) (Ay : ℝ → ℝ) :
    planarRadialMatrixOp e c ℏ k Ay = fun φ x ↦ fun
      | 0 => planarCoupledUpperOp e c ℏ k Ay (fun u ↦ φ u 1) x
      | 1 => planarCoupledLowerOp e c ℏ k Ay (fun u ↦ φ u 0) x := rfl
@[simp, grind =] lemma planarRadialMatrixOp_apply_zero (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    planarRadialMatrixOp e c ℏ k Ay φ x 0 =
      planarCoupledUpperOp e c ℏ k Ay (fun u ↦ φ u 1) x := rfl
@[simp, grind =] lemma planarRadialMatrixOp_apply_one (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    planarRadialMatrixOp e c ℏ k Ay φ x 1 =
      planarCoupledLowerOp e c ℏ k Ay (fun u ↦ φ u 0) x := rfl

private lemma deriv_exp_plane_wave (k y : ℝ) :
    deriv (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ))) y =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) := by
  have h1 : HasDerivAt (fun v : ℝ ↦ Complex.I * (k : ℂ) * (v : ℂ)) (Complex.I * (k : ℂ)) y := by
    convert (hasDerivAt_ofReal_comp_sep (hasDerivAt_id' y)).const_mul (Complex.I * (k : ℂ)) using 1
    simp
  have h2 : HasDerivAt (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * (k : ℂ))) y :=
    (Complex.hasDerivAt_exp _).comp y h1
  rw [h2.deriv]; ring

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, Complex.I_sq]; norm_num

/-- Action of the massless planar Dirac operator $H_P$ (with $S = 0$) on the separated
plane-wave ansatz `planarSeparatedSpinor k ψPlus ψMinus`. -/
theorem planarDiracOp_planarSeparatedSpinor {vF e c ℏ k : ℝ} (hc : c ≠ 0) (Ay : ℝ → ℝ)
    (ψPlus ψMinus : ℝ → ℂ) (x y : ℝ) (i : Fin 2) :
    planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay (planarSeparatedSpinor k ψPlus ψMinus) x y i =
      match i with
      | 0 => ((vF / c : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
          planarCoupledUpperOp e c ℏ k Ay ψMinus x
      | 1 => Complex.I * ((vF / c : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
          planarCoupledLowerOp e c ℏ k Ay ψPlus x := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rcases i with ⟨_ | _ | i, hi⟩
  · change planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay (planarSeparatedSpinor k ψPlus ψMinus) x y 0 = _
    simp only [planarDiracOp_apply_zero, planarHolomorphicDeriv_apply,
      planarMagneticSuperpot_apply, planarSeparatedSpinor_apply_one, planarCoupledUpperOp_apply,
      partialX_apply, partialY_apply, Complex.ofReal_zero, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, zero_mul, zero_add]
    have hdx : deriv (fun u ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        (Complex.I * ψMinus u)) x =
        Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * deriv ψMinus x) := by
      simp_rw [← mul_assoc]
      exact deriv_const_mul_uncond_sep (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * Complex.I)
        ψMinus x
    have hdy : deriv (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) *
        (Complex.I * ψMinus x)) y =
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
          (Complex.I * ψMinus x) := by
      have hmul : (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) *
          (Complex.I * ψMinus x)) =
          fun v : ℝ ↦ (Complex.I * ψMinus x) * Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) := by
        ext v; ring
      rw [hmul, deriv_const_mul_uncond_sep, deriv_exp_plane_wave]; ring
    rw [hdx, hdy]; field_simp [hcC]; ring_nf; simp only [I_pow_four, Complex.I_sq]; ring
  · change planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay (planarSeparatedSpinor k ψPlus ψMinus) x y 1 = _
    simp only [planarDiracOp_apply_one, planarAntiholomorphicDeriv_apply,
      planarMagneticSuperpot_apply, planarSeparatedSpinor_apply_zero, planarCoupledLowerOp_apply,
      partialX_apply, partialY_apply, Complex.ofReal_zero, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, zero_mul, sub_zero]
    have hdx : deriv (fun u ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψPlus u) x =
        Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * deriv ψPlus x :=
      deriv_const_mul_uncond_sep _ ψPlus x
    have hdy : deriv (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψPlus x) y =
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψPlus x := by
      have hmul : (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψPlus x) =
          fun v : ℝ ↦ ψPlus x * Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) := by
        ext v; ring
      rw [hmul, deriv_const_mul_uncond_sep, deriv_exp_plane_wave]; ring
    rw [hdx, hdy]; field_simp [hcC]; ring_nf; simp only [Complex.I_sq]; ring
  · omega

/-- Equivalence between the planar Dirac eigenvalue equation $H_P \Psi = E \Psi$ (at $S = 0$)
for the separated ansatz and the coupled first-order radial system. -/
theorem planarDirac_eigenvalue_iff_coupled {vF e c ℏ k : ℝ} (hvF : vF ≠ 0) (hc : c ≠ 0)
    (Ay : ℝ → ℝ) (ψPlus ψMinus : ℝ → ℂ) (E : ℂ) :
    (∀ x y i, planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay
        (planarSeparatedSpinor k ψPlus ψMinus) x y i =
      E * planarSeparatedSpinor k ψPlus ψMinus x y i) ↔
      (∀ x, planarCoupledUpperOp e c ℏ k Ay ψMinus x =
        (E * (c : ℂ) / (vF : ℂ)) * ψPlus x) ∧
      (∀ x, planarCoupledLowerOp e c ℏ k Ay ψPlus x =
        (E * (c : ℂ) / (vF : ℂ)) * ψMinus x) := by
  have hvFC : (vF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvF
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have h0 := h x 0 0
      rw [planarDiracOp_planarSeparatedSpinor hc Ay ψPlus ψMinus x 0 0] at h0
      simp only [planarSeparatedSpinor_apply_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, mul_one, Complex.ofReal_div] at h0
      calc
        planarCoupledUpperOp e c ℏ k Ay ψMinus x =
            ((c : ℂ) / (vF : ℂ)) * (((vF : ℂ) / (c : ℂ)) *
              planarCoupledUpperOp e c ℏ k Ay ψMinus x) := by field_simp [hvFC, hcC]
        _ = ((c : ℂ) / (vF : ℂ)) * (E * ψPlus x) := by rw [h0]
        _ = (E * (c : ℂ) / (vF : ℂ)) * ψPlus x := by ring
    · have h1 := h x 0 1
      rw [planarDiracOp_planarSeparatedSpinor hc Ay ψPlus ψMinus x 0 1] at h1
      simp only [planarSeparatedSpinor_apply_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, mul_one, Complex.ofReal_div] at h1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      calc
        planarCoupledLowerOp e c ℏ k Ay ψPlus x =
            (-Complex.I * ((c : ℂ) / (vF : ℂ))) * (Complex.I * ((vF : ℂ) / (c : ℂ)) *
              planarCoupledLowerOp e c ℏ k Ay ψPlus x) := by
            field_simp [hvFC, hcC, hI]
            linear_combination planarCoupledLowerOp e c ℏ k Ay ψPlus x * Complex.I_sq
        _ = (-Complex.I * ((c : ℂ) / (vF : ℂ))) * (E * (Complex.I * ψMinus x)) := by rw [h1]
        _ = (E * (c : ℂ) / (vF : ℂ)) * ψMinus x := by
            linear_combination -(E * (c : ℂ) / (vF : ℂ)) * ψMinus x * Complex.I_sq
  · rintro ⟨hup, hlo⟩ x y i
    rw [planarDiracOp_planarSeparatedSpinor hc Ay ψPlus ψMinus x y i]
    rcases i with ⟨_ | _ | i, hi⟩
    · change ((vF / c : ℝ) : ℂ) * _ * _ = E * planarSeparatedSpinor k ψPlus ψMinus x y 0
      simp only [planarSeparatedSpinor_apply_zero, Complex.ofReal_div]
      rw [hup x]; field_simp [hvFC, hcC]
    · change Complex.I * ((vF / c : ℝ) : ℂ) * _ * _ =
        E * planarSeparatedSpinor k ψPlus ψMinus x y 1
      simp only [planarSeparatedSpinor_apply_one, Complex.ofReal_div]
      rw [hlo x]; field_simp [hvFC, hcC]
    · omega

/-- Repaired radial matrix form: the reduced radial matrix operator `planarRadialMatrixOp`
acting on the real-phase spinor $(\psi^+, \psi^-)^{\mathsf{T}}$ has eigenvalue $E c / v_F$ if and
only if $(\psi^+, \psi^-)$ solves the coupled first-order radial system. -/
theorem planarRadialMatrixOp_eigenvalue_iff_coupled (vF e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψPlus ψMinus : ℝ → ℂ) (E : ℂ) :
    let φ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => ψPlus x | 1 => ψMinus x
    (∀ x i, planarRadialMatrixOp e c ℏ k Ay φ x i = (E * (c : ℂ) / (vF : ℂ)) * φ x i) ↔
      (∀ x, planarCoupledUpperOp e c ℏ k Ay ψMinus x =
        (E * (c : ℂ) / (vF : ℂ)) * ψPlus x) ∧
      (∀ x, planarCoupledLowerOp e c ℏ k Ay ψPlus x =
        (E * (c : ℂ) / (vF : ℂ)) * ψMinus x) := by
  intro φ
  constructor
  · intro h
    exact ⟨fun x ↦ h x 0, fun x ↦ h x 1⟩
  · rintro ⟨hup, hlo⟩ x i
    fin_cases i
    · exact hup x
    · exact hlo x

/-- Upper partner second-order radial Schrödinger operator
$H_+ = -c^2\hbar^2 \partial_x^2 + (c\hbar k + e A_y(x))^2 + e c\hbar A_y'(x)$. -/
noncomputable def planarSchrodingerPlusOp (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
    (((c * ℏ * k + e * Ay x) ^ 2 + e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x
lemma planarSchrodingerPlusOp_def (e c ℏ k : ℝ) (Ay : ℝ → ℝ) :
    planarSchrodingerPlusOp e c ℏ k Ay = fun ψ x ↦
      -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((c * ℏ * k + e * Ay x) ^ 2 + e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x := rfl
@[simp, grind =] lemma planarSchrodingerPlusOp_apply (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) :
    planarSchrodingerPlusOp e c ℏ k Ay ψ x =
      -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((c * ℏ * k + e * Ay x) ^ 2 + e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x := rfl

/-- Lower partner second-order radial Schrödinger operator
$H_- = -c^2\hbar^2 \partial_x^2 + (c\hbar k + e A_y(x))^2 - e c\hbar A_y'(x)$. -/
noncomputable def planarSchrodingerMinusOp (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
    (((c * ℏ * k + e * Ay x) ^ 2 - e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x
lemma planarSchrodingerMinusOp_def (e c ℏ k : ℝ) (Ay : ℝ → ℝ) :
    planarSchrodingerMinusOp e c ℏ k Ay = fun ψ x ↦
      -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((c * ℏ * k + e * Ay x) ^ 2 - e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x := rfl
@[simp, grind =] lemma planarSchrodingerMinusOp_apply (e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) :
    planarSchrodingerMinusOp e c ℏ k Ay ψ x =
      -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((c * ℏ * k + e * Ay x) ^ 2 - e * c * ℏ * deriv Ay x : ℝ) : ℂ) * ψ x := rfl

private noncomputable def planarSignedCoupledOp (s e c ℏ k : ℝ) (Ay : ℝ → ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (s : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv ψ x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ψ x

private lemma planarSignedCoupledOp_comp {s : ℝ} (hs : s ^ 2 = 1) (e c ℏ k : ℝ) {Ay : ℝ → ℝ}
    {ψ : ℝ → ℂ} (hAy : Differentiable ℝ Ay) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    planarSignedCoupledOp s e c ℏ k Ay (planarSignedCoupledOp (-s) e c ℏ k Ay ψ) x =
      -((c ^ 2 * ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((c * ℏ * k + e * Ay x) ^ 2 + s * (e * c * ℏ * deriv Ay x) : ℝ) : ℂ) * ψ x := by
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hψ2 : Differentiable ℝ (deriv ψ) := hψ.deriv'.differentiable one_ne_zero
  have hP : Differentiable ℝ (fun u : ℝ ↦ c * ℏ * k + e * Ay u) :=
    (hAy.const_mul e).const_add (c * ℏ * k)
  have hP_has : HasDerivAt (fun u : ℝ ↦ c * ℏ * k + e * Ay u) (e * deriv Ay x) x := by
    convert ((hAy x).hasDerivAt.const_mul e).const_add (c * ℏ * k) using 1
  have hd_prod : deriv (fun u : ℝ ↦ ((c * ℏ * k + e * Ay u : ℝ) : ℂ) * ψ u) x =
      ((e * deriv Ay x : ℝ) : ℂ) * ψ x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * deriv ψ x :=
    ((hasDerivAt_ofReal_comp_sep hP_has).mul (hψ1 x).hasDerivAt).deriv
  have hd_inner : deriv (planarSignedCoupledOp (-s) e c ℏ k Ay ψ) x =
      ((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv (deriv ψ) x +
        ((e * deriv Ay x : ℝ) : ℂ) * ψ x + ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * deriv ψ x := by
    have hsum : deriv (fun u ↦ ((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv ψ u +
        ((c * ℏ * k + e * Ay u : ℝ) : ℂ) * ψ u) x =
        deriv (fun u ↦ ((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv ψ u) x +
          deriv (fun u ↦ ((c * ℏ * k + e * Ay u : ℝ) : ℂ) * ψ u) x :=
      deriv_fun_add ((hψ2 x).const_mul (((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ)))
        (((Complex.ofRealCLM.differentiable.comp hP) x).mul (hψ1 x))
    rw [deriv_const_mul_uncond_sep (((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ)) (deriv ψ) x,
      hd_prod] at hsum
    change deriv (fun u ↦ ((-s : ℝ) : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv ψ u +
      ((c * ℏ * k + e * Ay u : ℝ) : ℂ) * ψ u) x = _
    rw [hsum]; ring
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  simp only [planarSignedCoupledOp]; rw [hd_inner]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  calc
    (s : ℂ) * (c : ℂ) * (ℏ : ℂ) * (-(s : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv (deriv ψ) x +
        (e : ℂ) * ((deriv Ay x : ℝ) : ℂ) * ψ x +
        ((c : ℂ) * (ℏ : ℂ) * (k : ℂ) + (e : ℂ) * (Ay x : ℂ)) * deriv ψ x) +
      ((c : ℂ) * (ℏ : ℂ) * (k : ℂ) + (e : ℂ) * (Ay x : ℂ)) *
        (-(s : ℂ) * (c : ℂ) * (ℏ : ℂ) * deriv ψ x +
          ((c : ℂ) * (ℏ : ℂ) * (k : ℂ) + (e : ℂ) * (Ay x : ℂ)) * ψ x)
    _ = -(s : ℂ) ^ 2 * (c : ℂ) ^ 2 * (ℏ : ℂ) ^ 2 * deriv (deriv ψ) x +
          (((c : ℂ) * (ℏ : ℂ) * (k : ℂ) + (e : ℂ) * (Ay x : ℂ)) ^ 2 +
            (s : ℂ) * ((e : ℂ) * (c : ℂ) * (ℏ : ℂ) * ((deriv Ay x : ℝ) : ℂ))) * ψ x := by ring
    _ = -((c : ℂ) ^ 2 * (ℏ : ℂ) ^ 2) * deriv (deriv ψ) x +
          (((c : ℂ) * (ℏ : ℂ) * (k : ℂ) + (e : ℂ) * (Ay x : ℂ)) ^ 2 +
            (s : ℂ) * ((e : ℂ) * (c : ℂ) * (ℏ : ℂ) * ((deriv Ay x : ℝ) : ℂ))) * ψ x := by
        rw [hsC]; ring

/-- Factorization $(c\hbar\partial_x + c\hbar k + e A_y)(-c\hbar\partial_x + c\hbar k + e A_y)
\psi^+ = H_+ \psi^+$. -/
theorem planarSchrodingerPlusOp_eq_comp {e c ℏ k : ℝ} {Ay : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hAy : Differentiable ℝ Ay) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    planarCoupledUpperOp e c ℏ k Ay (planarCoupledLowerOp e c ℏ k Ay ψ) x =
      planarSchrodingerPlusOp e c ℏ k Ay ψ x := by
  have h := planarSignedCoupledOp_comp (s := 1) (by norm_num) e c ℏ k hAy hψ x
  have hlo : planarCoupledLowerOp e c ℏ k Ay ψ = planarSignedCoupledOp (-1) e c ℏ k Ay ψ := by
    ext u; simp [planarCoupledLowerOp, planarSignedCoupledOp]
  rw [hlo]
  simpa [planarCoupledUpperOp, planarSignedCoupledOp, planarSchrodingerPlusOp] using h

/-- Factorization $(-c\hbar\partial_x + c\hbar k + e A_y)(c\hbar\partial_x + c\hbar k + e A_y)
\psi^- = H_- \psi^-$. -/
theorem planarSchrodingerMinusOp_eq_comp {e c ℏ k : ℝ} {Ay : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hAy : Differentiable ℝ Ay) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    planarCoupledLowerOp e c ℏ k Ay (planarCoupledUpperOp e c ℏ k Ay ψ) x =
      planarSchrodingerMinusOp e c ℏ k Ay ψ x := by
  have h := planarSignedCoupledOp_comp (s := -1) (by norm_num) e c ℏ k hAy hψ x
  simp only [neg_neg] at h
  have hup : planarCoupledUpperOp e c ℏ k Ay ψ = planarSignedCoupledOp 1 e c ℏ k Ay ψ := by
    ext u; simp [planarCoupledUpperOp, planarSignedCoupledOp]
  rw [hup]
  simpa [planarCoupledLowerOp, planarSignedCoupledOp, planarSchrodingerMinusOp,
    sub_eq_add_neg] using h

/-- Disentanglement of the coupled first-order radial Dirac equations into second-order partner
Schrödinger equations with squared eigenvalue parameter $\mathcal{E}'_0 = \left(\frac{E c}{v_F}
\right)^2$. -/
theorem planarCoupled_implies_schrodinger_sq {vF e c ℏ k : ℝ} {Ay : ℝ → ℝ}
    {ψPlus ψMinus : ℝ → ℂ} {E : ℂ}
    (hAy : Differentiable ℝ Ay) (hPlus : ContDiff ℝ 2 ψPlus) (hMinus : ContDiff ℝ 2 ψMinus)
    (hup : ∀ x, planarCoupledUpperOp e c ℏ k Ay ψMinus x =
      (E * (c : ℂ) / (vF : ℂ)) * ψPlus x)
    (hlo : ∀ x, planarCoupledLowerOp e c ℏ k Ay ψPlus x =
      (E * (c : ℂ) / (vF : ℂ)) * ψMinus x) (x : ℝ) :
    planarSchrodingerPlusOp e c ℏ k Ay ψPlus x -
        (E * (c : ℂ) / (vF : ℂ)) ^ 2 * ψPlus x = 0 ∧
      planarSchrodingerMinusOp e c ℏ k Ay ψMinus x -
        (E * (c : ℂ) / (vF : ℂ)) ^ 2 * ψMinus x = 0 := by
  have hlo_fn : planarCoupledLowerOp e c ℏ k Ay ψPlus =
      fun u ↦ (E * (c : ℂ) / (vF : ℂ)) * ψMinus u := funext hlo
  have hup_fn : planarCoupledUpperOp e c ℏ k Ay ψMinus =
      fun u ↦ (E * (c : ℂ) / (vF : ℂ)) * ψPlus u := funext hup
  refine ⟨?_, ?_⟩
  · rw [← planarSchrodingerPlusOp_eq_comp hAy hPlus x, hlo_fn]
    simp only [planarCoupledUpperOp_apply, deriv_const_mul_uncond_sep]
    have hmul : (c : ℂ) * (ℏ : ℂ) * ((E * (c : ℂ) / (vF : ℂ)) * deriv ψMinus x) +
        ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ((E * (c : ℂ) / (vF : ℂ)) * ψMinus x) =
        (E * (c : ℂ) / (vF : ℂ)) * planarCoupledUpperOp e c ℏ k Ay ψMinus x := by
      simp only [planarCoupledUpperOp_apply]; ring
    rw [hmul, hup x]; ring
  · rw [← planarSchrodingerMinusOp_eq_comp hAy hMinus x, hup_fn]
    simp only [planarCoupledLowerOp_apply, deriv_const_mul_uncond_sep]
    have hmul : -(c : ℂ) * (ℏ : ℂ) * ((E * (c : ℂ) / (vF : ℂ)) * deriv ψPlus x) +
        ((c * ℏ * k + e * Ay x : ℝ) : ℂ) * ((E * (c : ℂ) / (vF : ℂ)) * ψPlus x) =
        (E * (c : ℂ) / (vF : ℂ)) * planarCoupledLowerOp e c ℏ k Ay ψPlus x := by
      simp only [planarCoupledLowerOp_apply]; ring
    rw [hmul, hlo x]; ring

private lemma planarCovariantYOp_planeWave (e c ℏ k : ℝ) (Ay : ℝ → ℝ) (ψ : ℝ → ℂ) (x y : ℝ) :
    planarCovariantYOp e c ℏ Ay
        (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      ((e * Ay x / c + ℏ * k : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψ x) := by
  have hmul : (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ x) =
      fun v : ℝ ↦ ψ x * Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) := by
    ext v; ring
  simp only [planarCovariantYOp_apply, partialY_apply]
  rw [hmul, deriv_const_mul_uncond_sep, deriv_exp_plane_wave]
  push_cast
  linear_combination (-(ℏ : ℂ) * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψ x) *
    Complex.I_sq

private lemma partialX2_planeWave (k : ℝ) (ψ : ℝ → ℂ) (x y : ℝ) :
    partialX2 (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * deriv (deriv ψ) x := by
  have h1 : (fun u ↦ partialX (fun a b ↦ Complex.exp (Complex.I * (k : ℂ) * (b : ℂ)) * ψ a) u y) =
      fun u ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * deriv ψ u := by
    ext u
    exact deriv_const_mul_uncond_sep _ ψ u
  simp only [partialX2_apply, partialX_apply]
  rw [show (fun u ↦ deriv (fun a ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψ a) u) =
      fun u ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * deriv ψ u from h1]
  exact deriv_const_mul_uncond_sep _ (deriv ψ) x

/-- Identification of $\mathcal{K}_{11}$ on a plane wave $e^{iky}\psi(x)$ with the upper partner
Schrödinger operator $H_+$ up to the scale $(v_F / c)^2$ and offset $S_0^2 + \delta$. -/
theorem planarQuasiK11_planeWave_eq_schrodingerPlus {vF e c ℏ k S₀ δ : ℝ} (hc : c ≠ 0)
    (Ay : ℝ → ℝ) (ψ : ℝ → ℂ) (x y : ℝ) :
    planarQuasiK11 vF e c ℏ (fun _ ↦ S₀) Ay 0 δ
        (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        (((vF / c : ℝ) : ℂ) ^ 2 * planarSchrodingerPlusOp e c ℏ k Ay ψ x +
          ((S₀ ^ 2 + δ : ℝ) : ℂ) * ψ x) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hcov1 : planarCovariantYOp e c ℏ Ay
      (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) =
      fun u (v : ℝ) ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) *
        (((e * Ay u / c + ℏ * k : ℝ) : ℂ) * ψ u) := by
    ext u v
    rw [planarCovariantYOp_planeWave]
    ring
  simp only [planarQuasiK11_apply, planarSchrodingerPlusOp_apply]
  rw [partialX2_planeWave, hcov1, planarCovariantYOp_planeWave]
  push_cast
  field_simp [hcC]
  ring

/-- Identification of $\mathcal{K}_{22}$ on a plane wave $e^{iky}\psi(x)$ with the lower partner
Schrödinger operator $H_-$ up to the scale $(v_F / c)^2$ and offset $S_0^2 + \delta$. -/
theorem planarQuasiK22_planeWave_eq_schrodingerMinus {vF e c ℏ k S₀ δ : ℝ} (hc : c ≠ 0)
    (Ay : ℝ → ℝ) (ψ : ℝ → ℂ) (x y : ℝ) :
    planarQuasiK22 vF e c ℏ (fun _ ↦ S₀) Ay 0 δ
        (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        (((vF / c : ℝ) : ℂ) ^ 2 * planarSchrodingerMinusOp e c ℏ k Ay ψ x +
          ((S₀ ^ 2 + δ : ℝ) : ℂ) * ψ x) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hcov1 : planarCovariantYOp e c ℏ Ay
      (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) =
      fun u (v : ℝ) ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) *
        (((e * Ay u / c + ℏ * k : ℝ) : ℂ) * ψ u) := by
    ext u v
    rw [planarCovariantYOp_planeWave]
    ring
  simp only [planarQuasiK22_apply, planarSchrodingerMinusOp_apply]
  rw [partialX2_planeWave, hcov1, planarCovariantYOp_planeWave]
  push_cast
  field_simp [hcC]
  ring

private lemma hasDerivAt_ofReal_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (x : ℂ)) x := by
  have hu := hasDerivAt_ofReal_comp_sep (hasDerivAt_id' x)
  have hmul : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (u : ℂ)) (1 * (x : ℂ) + (x : ℂ) * 1) x :=
    hu.mul hu
  rw [show (1 : ℂ) * (x : ℂ) + (x : ℂ) * 1 = 2 * (x : ℂ) by ring] at hmul
  simpa only [sq] using hmul

private lemma hasDerivAt_gaussian_exp (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2 / 2))
      (-(x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) ^ 2 / 2) (-(x : ℂ)) x := by
    convert ((hasDerivAt_ofReal_sq x).neg.div_const (2 : ℂ)) using 1; ring
  have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2 / 2))
      (Complex.exp (-(x : ℂ) ^ 2 / 2) * (-(x : ℂ))) x :=
    (Complex.hasDerivAt_exp _).comp x h1
  convert h2 using 1; ring

private lemma deriv_gaussian (x : ℝ) :
    deriv (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2 / 2)) x =
      -(x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) := (hasDerivAt_gaussian_exp x).deriv

private lemma deriv_hermite1_gaussian (x : ℝ) :
    deriv (fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (u : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / 2)) x =
      (Real.sqrt 2 : ℂ) * (1 - (x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) ^ 2 / 2) := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (u : ℂ)) (Real.sqrt 2 : ℂ) x := by
    simpa using (hasDerivAt_ofReal_comp_sep (hasDerivAt_id' x)).const_mul (Real.sqrt 2 : ℂ)
  convert (hlin.mul (hasDerivAt_gaussian_exp x)).deriv using 1; ring

private lemma deriv2_gaussian (x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2 / 2))) x =
      ((x : ℂ) ^ 2 - 1) * Complex.exp (-(x : ℂ) ^ 2 / 2) := by
  rw [show deriv (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2 / 2)) =
      fun u : ℝ ↦ -(u : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / 2) from funext deriv_gaussian]
  have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ)) (-1 : ℂ) x :=
    (hasDerivAt_ofReal_comp_sep (hasDerivAt_id' x)).neg
  convert (hlin.mul (hasDerivAt_gaussian_exp x)).deriv using 1; ring

private lemma deriv2_hermite1_gaussian (x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (u : ℂ) *
        Complex.exp (-(u : ℂ) ^ 2 / 2))) x =
      (Real.sqrt 2 : ℂ) * ((x : ℂ) ^ 3 - 3 * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2 / 2) := by
  rw [show deriv (fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (u : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / 2)) =
      fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (1 - (u : ℂ) ^ 2) * Complex.exp (-(u : ℂ) ^ 2 / 2) from
      funext deriv_hermite1_gaussian]
  have hpoly : HasDerivAt (fun u : ℝ ↦ (Real.sqrt 2 : ℂ) * (1 - (u : ℂ) ^ 2))
      ((Real.sqrt 2 : ℂ) * (-2 * (x : ℂ))) x := by
    convert (((hasDerivAt_ofReal_sq x).const_sub (1 : ℂ)).const_mul (Real.sqrt 2 : ℂ)) using 1
    ring
  convert (hpoly.mul (hasDerivAt_gaussian_exp x)).deriv using 1; ring

/-- Counterexample to the literal radial matrix equation keeping the factor $i$ inside the
column spinor $(\psi^+, i\psi^-)^{\mathsf{T}}$: on the $n = 1$ Landau-level eigenstate
($c = \hbar = e = v_F = 1$, $k = 0$, $A_y(x) = x$, $\psi^+(x) = e^{-x^2/2}$,
$\psi^-(x) = \sqrt{2} x e^{-x^2/2}$, $E = \sqrt{2}$), the separated planar Dirac equation
$H_P \Psi = E \Psi$ and the repaired radial matrix equation on $(\psi^+, \psi^-)^{\mathsf{T}}$
both hold, whereas `planarRadialMatrixOp` applied to $(\psi^+, i\psi^-)^{\mathsf{T}}$ fails. -/
theorem erratum_planarDirac_matrix_eq_factor_I :
    let Ay : ℝ → ℝ := fun x ↦ x
    let ψPlus : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)
    let ψMinus : ℝ → ℂ := fun x ↦
      (Real.sqrt 2 : ℂ) * (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)
    let E : ℂ := (Real.sqrt 2 : ℂ)
    let φRepaired : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => ψPlus x | 1 => ψMinus x
    let φLiteral : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => ψPlus x | 1 => Complex.I * ψMinus x
    (∀ x y i, planarDiracOp 1 1 1 1 (fun _ ↦ 0) Ay (planarSeparatedSpinor 0 ψPlus ψMinus) x y i =
      E * planarSeparatedSpinor 0 ψPlus ψMinus x y i) ∧
    (∀ x i, planarRadialMatrixOp 1 1 1 0 Ay φRepaired x i = (E * 1 / 1) * φRepaired x i) ∧
    (¬ ∀ x i, planarRadialMatrixOp 1 1 1 0 Ay φLiteral x i = (E * 1 / 1) * φLiteral x i) := by
  dsimp only
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hup : ∀ x, planarCoupledUpperOp 1 1 1 0 (fun u ↦ u)
      (fun u ↦ (Real.sqrt 2 : ℂ) * (u : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / 2)) x =
      ((Real.sqrt 2 : ℂ) * 1 / 1) * Complex.exp (-(x : ℂ) ^ 2 / 2) := fun x ↦ by
    simp only [planarCoupledUpperOp_apply, deriv_hermite1_gaussian, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hlo : ∀ x, planarCoupledLowerOp 1 1 1 0 (fun u ↦ u)
      (fun u ↦ Complex.exp (-(u : ℂ) ^ 2 / 2)) x =
      ((Real.sqrt 2 : ℂ) * 1 / 1) *
        ((Real.sqrt 2 : ℂ) * (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)) := fun x ↦ by
    simp only [planarCoupledLowerOp_apply, deriv_gaussian, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) * hsq2
  refine ⟨(planarDirac_eigenvalue_iff_coupled one_ne_zero one_ne_zero _ _ _ _).mpr ⟨hup, hlo⟩,
    (planarRadialMatrixOp_eigenvalue_iff_coupled 1 1 1 1 0 _ _ _ _).mpr ⟨hup, hlo⟩, ?_⟩
  intro hlit
  have h0 := hlit 0 0
  simp only [planarRadialMatrixOp_apply_zero, planarCoupledUpperOp_apply,
    deriv_const_mul_uncond_sep, deriv_hermite1_gaussian, Complex.ofReal_one,
    Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div,
    Complex.exp_zero, mul_one, one_mul, sub_zero, div_one] at h0
  have him : Complex.im (Complex.I * (Real.sqrt 2 : ℂ)) = Complex.im (Real.sqrt 2 : ℂ) :=
    congrArg Complex.im h0
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add] at him
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample to the unsquared eigenvalue formula $\mathcal{E}'_0 = \frac{E c}{v_F}$ in
the disentangled planar Schrödinger equations: on the $n = 1$ Landau-level eigenstate
($c = \hbar = e = v_F = 1$, $k = 0$, $A_y(x) = x$, $\psi^+(x) = e^{-x^2/2}$,
$\psi^-(x) = \sqrt{2} x e^{-x^2/2}$, $E = \sqrt{2}$), the coupled first-order equations and the
second-order equations with $\left(\frac{E c}{v_F}\right)^2 = 2$ hold identically, whereas the
second-order equations with $\frac{E c}{v_F} = \sqrt{2}$ fail. -/
theorem erratum_planarDirac_disentangled_sq :
    let Ay : ℝ → ℝ := fun x ↦ x
    let ψPlus : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)
    let ψMinus : ℝ → ℂ := fun x ↦
      (Real.sqrt 2 : ℂ) * (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2)
    let E : ℂ := (Real.sqrt 2 : ℂ)
    (∀ x, planarCoupledUpperOp 1 1 1 0 Ay ψMinus x = (E * 1 / 1) * ψPlus x) ∧
    (∀ x, planarCoupledLowerOp 1 1 1 0 Ay ψPlus x = (E * 1 / 1) * ψMinus x) ∧
    (∀ x, planarSchrodingerPlusOp 1 1 1 0 Ay ψPlus x - (E * 1 / 1) ^ 2 * ψPlus x = 0) ∧
    (∀ x, planarSchrodingerMinusOp 1 1 1 0 Ay ψMinus x - (E * 1 / 1) ^ 2 * ψMinus x = 0) ∧
    (¬ ∀ x, planarSchrodingerPlusOp 1 1 1 0 Ay ψPlus x - (E * 1 / 1) * ψPlus x = 0) ∧
    (¬ ∀ x, planarSchrodingerMinusOp 1 1 1 0 Ay ψMinus x - (E * 1 / 1) * ψMinus x = 0) := by
  dsimp only
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_ne_two : (Real.sqrt 2 : ℂ) ≠ 2 := by
    intro h
    have hre : Real.sqrt 2 = 2 := by exact_mod_cast congrArg Complex.re h
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have hre : Real.sqrt 2 = 0 := by exact_mod_cast congrArg Complex.re h
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [planarCoupledUpperOp_apply, deriv_hermite1_gaussian, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul]; ring
  · intro x
    simp only [planarCoupledLowerOp_apply, deriv_gaussian, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) * hsq2
  · intro x
    simp only [planarSchrodingerPlusOp_apply, deriv2_gaussian, deriv_id'', Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -Complex.exp (-(x : ℂ) ^ 2 / 2) * hsq2
  · intro x
    simp only [planarSchrodingerMinusOp_apply, deriv2_hermite1_gaussian, deriv_id'',
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -(Real.sqrt 2 : ℂ) * (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) * hsq2
  · intro h
    have h0 := h 0
    simp only [planarSchrodingerPlusOp_apply, deriv2_gaussian, deriv_id'', Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Complex.exp_zero] at h0
    apply hsqrt2_ne_two; linear_combination -h0
  · intro h
    have h1 := h 1
    simp only [planarSchrodingerMinusOp_apply, deriv2_hermite1_gaussian, deriv_id'',
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow] at h1
    have hfac : (Real.sqrt 2 : ℂ) * (2 - (Real.sqrt 2 : ℂ)) *
        Complex.exp (-(1 : ℂ) ^ 2 / 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hfac with h12 | hexp0
    · rcases mul_eq_zero.mp h12 with hs0 | hdiff0
      · exact hsqrt2_ne_zero hs0
      · apply hsqrt2_ne_two; linear_combination -hdiff0
    · exact Complex.exp_ne_zero _ hexp0

end PlanarSeparatedWavefunction

end Papers.arxiv_2101_03922
