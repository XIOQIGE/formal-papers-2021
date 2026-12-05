module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Silva, Eitan Ben Av, and Efi Efrati,
   "Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic uniformly
   curved geometries", arXiv:2104.10908v1 (2021-04-22), https://arxiv.org/abs/2104.10908.
   Original paper copyright (c) 2021 Ana Silva, Eitan Ben Av, and Efi Efrati, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2104_10908.ThreeFoldReduction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Explicit Three-Body Analytic Solution and Global Hamiltonian Verification

Formalizes the second half of Supplementary Material Section II (`Finding an explicit solution`)
and Supplementary Material Section III (`Simulation details`) of Ana Silva, Eitan Ben Av, and
Efi Efrati, *Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic
uniformly curved geometries* (`arXiv:2104.10908v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_10908.psiEquilibrium`, `Papers.arxiv_2104_10908.psiRadicand`,
  `Papers.arxiv_2104_10908.psiAmplitude`, `Papers.arxiv_2104_10908.psiExact`,
  `Papers.arxiv_2104_10908.psiShifted`: equilibrium center, oscillation radicand and amplitude,
  unshifted analytical solution $\psi(t)$ (SM Eq. (10)), and phase-shifted trajectory matching
  general initial data.
* `Papers.arxiv_2104_10908.psiRadicand_nonneg_of_initial`,
  `Papers.arxiv_2104_10908.abs_psiEquilibrium_add_psiAmplitude_lt_one`,
  `Papers.arxiv_2104_10908.psiAmplitude_lt_psiEquilibrium_iff`,
  `Papers.arxiv_2104_10908.arccos_psiShifted_mem_Ioo`,
  `Papers.arxiv_2104_10908.psiExact_satisfies_odes`,
  `Papers.arxiv_2104_10908.integral_inv_sqrt_radicand_eq_sub`: universal radicand
  non-negativity, north and south pole avoidance, sharp sub-equatorial criterion
  $E_0 < \psi_0^2 + L^2$, northern-hemisphere colatitude confinement $\theta(t) \in (0, \pi / 2)$,
  exact ODE verification, and quadrature integral identity $\int d\psi / \sqrt{\cdots} = t$.
* `Papers.arxiv_2104_10908.threeBodyTheta`, `Papers.arxiv_2104_10908.threeBodyPhi`,
  `Papers.arxiv_2104_10908.threeBodyPTheta`, `Papers.arxiv_2104_10908.threeBodyPPhi`,
  `Papers.arxiv_2104_10908.threeBody_is_exact_hamiltonian_solution`: global 12-coordinate exact
  solution of Hamilton's equations for `benchmarkHamiltonian m R θ₀` in the northern hemisphere.
* `Papers.arxiv_2104_10908.sixFoldClosureCondition`,
  `Papers.arxiv_2104_10908.benchmark_quarter_pi_hypothesis_witness`,
  `Papers.arxiv_2104_10908.benchmark_quarter_pi_nonzero_angMom_witness`,
  `Papers.arxiv_2104_10908.exists_pPhi_sixFoldClosure_quarter_pi`: six-petaled azimuthal
  closure condition, intended-domain non-vacuity witnesses at $\theta_0 = \pi / 4$ (both planar
  and non-zero angular momentum), and intermediate-value existence of a six-fold closed orbit.

## Source correspondence

* `SBAE21_mai+SM.tex`, Supplementary Material Section II–III
  (`Finding an explicit solution` and `Simulation details`): `psiEquilibrium`, `psiRadicand`,
  `psiAmplitude`, `psiExact`, `psiShifted`, `psiRadicand_nonneg_of_initial`,
  `abs_psiEquilibrium_add_psiAmplitude_lt_one`, `psiAmplitude_lt_psiEquilibrium_iff`,
  `arccos_psiShifted_mem_Ioo`, `psiExact_satisfies_odes`, `integral_inv_sqrt_radicand_eq_sub`,
  `threeBodyTheta`, `threeBodyPhi`, `threeBodyPTheta`, `threeBodyPPhi`,
  `threeBody_is_exact_hamiltonian_solution`, `sixFoldClosureCondition`,
  `benchmark_quarter_pi_hypothesis_witness`, `benchmark_quarter_pi_nonzero_angMom_witness`,
  `exists_pPhi_sixFoldClosure_quarter_pi`.
-/

@[expose] public section

namespace Papers.arxiv_2104_10908

private lemma hasDerivAt_sq_real'' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

/-! ### 1. Exact Harmonic Solution for $\psi(t) = \cos(\theta(t))$ and Pole Avoidance -/

/-- Equilibrium center $\psi_0 / (1 + E_0)$ of the harmonic $\psi$-oscillation. -/
noncomputable def psiEquilibrium (ψ₀ E₀ : ℝ) : ℝ := ψ₀ / (1 + E₀)

theorem psiEquilibrium_def (ψ₀ E₀ : ℝ) : psiEquilibrium ψ₀ E₀ = ψ₀ / (1 + E₀) := rfl

/-- Radicand $(E_0 - L^2 - E_0 \psi_0^2 / (1 + E_0)) / (1 + E_0)$ under the square root of the
$\psi$-oscillation amplitude. -/
noncomputable def psiRadicand (ψ₀ E₀ L : ℝ) : ℝ :=
  (E₀ - L ^ 2 - E₀ * ψ₀ ^ 2 / (1 + E₀)) / (1 + E₀)

theorem psiRadicand_def (ψ₀ E₀ L : ℝ) :
    psiRadicand ψ₀ E₀ L = (E₀ - L ^ 2 - E₀ * ψ₀ ^ 2 / (1 + E₀)) / (1 + E₀) := rfl

/-- Amplitude $\sqrt{\mathrm{psiRadicand}(\psi_0, E_0, L)}$ of the $\psi$-oscillation. -/
noncomputable def psiAmplitude (ψ₀ E₀ L : ℝ) : ℝ := Real.sqrt (psiRadicand ψ₀ E₀ L)

theorem psiAmplitude_def (ψ₀ E₀ L : ℝ) :
    psiAmplitude ψ₀ E₀ L = Real.sqrt (psiRadicand ψ₀ E₀ L) := rfl

/-- Unshifted analytical solution
$\psi(t) = \frac{\psi_0}{1 + E_0} + \sqrt{\mathrm{psiRadicand}}\,\sin(\sqrt{1 + E_0}\,t)$ from
the Supplementary Material. -/
noncomputable def psiExact (ψ₀ E₀ L t : ℝ) : ℝ :=
  psiEquilibrium ψ₀ E₀ + psiAmplitude ψ₀ E₀ L * Real.sin (Real.sqrt (1 + E₀) * t)

theorem psiExact_def (ψ₀ E₀ L t : ℝ) :
    psiExact ψ₀ E₀ L t =
      psiEquilibrium ψ₀ E₀ + psiAmplitude ψ₀ E₀ L * Real.sin (Real.sqrt (1 + E₀) * t) := rfl

/-- Phase-shifted analytical solution $\psi(t) = \mathrm{psiExact}(\psi_0, E_0, L, t + t_0)$
matching general initial conditions at $t = 0$. -/
noncomputable def psiShifted (ψ₀ E₀ L t₀ t : ℝ) : ℝ := psiExact ψ₀ E₀ L (t + t₀)

theorem psiShifted_def (ψ₀ E₀ L t₀ t : ℝ) :
    psiShifted ψ₀ E₀ L t₀ t = psiExact ψ₀ E₀ L (t + t₀) := rfl

@[simp, grind =] theorem psiShifted_zero (ψ₀ E₀ L t : ℝ) :
    psiShifted ψ₀ E₀ L 0 t = psiExact ψ₀ E₀ L t := by rw [psiShifted_def, add_zero]

/-- Universal physical non-negativity of `psiRadicand` and exact phase-space sum-of-squares
identity for any initial state $\theta_{\mathrm{init}} \in (0, \pi)$ and
$(\dot{\theta}_{\mathrm{init}}, L) \in \mathbb{R}^2$. -/
theorem psiRadicand_nonneg_of_initial (θ₀ : ℝ) {θInit : ℝ} (hθ : θInit ∈ Set.Ioo 0 Real.pi)
    (θDotInit L : ℝ) :
    let E₀ := θDotInit ^ 2 + L ^ 2 / Real.sin θInit ^ 2 + reducedPotential θ₀ θInit
    0 ≤ E₀ ∧ 0 < 1 + E₀ ∧
      (1 + E₀) * psiRadicand (Real.cos θ₀) E₀ L =
        (-Real.sin θInit * θDotInit) ^ 2 +
          (1 + E₀) * (Real.cos θInit - psiEquilibrium (Real.cos θ₀) E₀) ^ 2 ∧
      0 ≤ psiRadicand (Real.cos θ₀) E₀ L := by
  dsimp only
  set E₀ : ℝ := θDotInit ^ 2 + L ^ 2 / Real.sin θInit ^ 2 + reducedPotential θ₀ θInit
  have hE₀ : 0 ≤ E₀ := add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
    (sq_nonneg _))) (reducedPotential_nonneg θ₀ θInit)
  have h1E : 0 < 1 + E₀ := by linarith
  have hsin_ne : Real.sin θInit ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h1E_ne : 1 + E₀ ≠ 0 := h1E.ne'
  have hsum_sq : (1 + E₀) * psiRadicand (Real.cos θ₀) E₀ L =
      (-Real.sin θInit * θDotInit) ^ 2 +
        (1 + E₀) * (Real.cos θInit - psiEquilibrium (Real.cos θ₀) E₀) ^ 2 := by
    have hE_sin : E₀ * (1 - Real.cos θInit ^ 2) =
        Real.sin θInit ^ 2 * θDotInit ^ 2 + L ^ 2 + (Real.cos θInit - Real.cos θ₀) ^ 2 := by
      have h1 : E₀ * Real.sin θInit ^ 2 =
          Real.sin θInit ^ 2 * θDotInit ^ 2 + L ^ 2 + (Real.cos θInit - Real.cos θ₀) ^ 2 := by
        dsimp [E₀]; rw [reducedPotential_def]; field_simp [hsin_ne]
      linear_combination h1 - E₀ * Real.sin_sq_add_cos_sq θInit
    rw [psiRadicand_def, mul_div_cancel₀ _ h1E_ne, psiEquilibrium_def]
    field_simp [h1E_ne]; linear_combination (1 + E₀) * hE_sin
  exact ⟨hE₀, h1E, hsum_sq, nonneg_of_mul_nonneg_right (by rw [hsum_sq]; positivity) h1E⟩

private lemma psiRadicand_nonneg_of_eq (θ₀ : ℝ) {θInit : ℝ} (hθ : θInit ∈ Set.Ioo 0 Real.pi)
    {θDotInit E₀ L : ℝ}
    (hE₀ : E₀ = θDotInit ^ 2 + L ^ 2 / Real.sin θInit ^ 2 + reducedPotential θ₀ θInit) :
    0 ≤ E₀ ∧ 0 < 1 + E₀ ∧
      (1 + E₀) * psiRadicand (Real.cos θ₀) E₀ L =
        (-Real.sin θInit * θDotInit) ^ 2 +
          (1 + E₀) * (Real.cos θInit - psiEquilibrium (Real.cos θ₀) E₀) ^ 2 ∧
      0 ≤ psiRadicand (Real.cos θ₀) E₀ L := by
  subst hE₀; exact psiRadicand_nonneg_of_initial θ₀ hθ θDotInit L

/-- North-pole margin factorization:
$((1 - \psi_{\mathrm{eq}})^2 - A^2)(1 + E_0) = (1 - \psi_0)^2 + L^2$. -/
theorem one_sub_psiEquilibrium_sq_sub_psiAmplitude_sq {ψ₀ E₀ L : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L) :
    ((1 - psiEquilibrium ψ₀ E₀) ^ 2 - psiAmplitude ψ₀ E₀ L ^ 2) * (1 + E₀) =
      (1 - ψ₀) ^ 2 + L ^ 2 := by
  have h1E : 1 + E₀ ≠ 0 := by linarith
  rw [psiAmplitude_def, Real.sq_sqrt hrad, psiEquilibrium_def, psiRadicand_def]
  field_simp [h1E]; ring

/-- South-pole margin factorization:
$((1 + \psi_{\mathrm{eq}})^2 - A^2)(1 + E_0) = (1 + \psi_0)^2 + L^2$. -/
theorem one_add_psiEquilibrium_sq_sub_psiAmplitude_sq {ψ₀ E₀ L : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L) :
    ((1 + psiEquilibrium ψ₀ E₀) ^ 2 - psiAmplitude ψ₀ E₀ L ^ 2) * (1 + E₀) =
      (1 + ψ₀) ^ 2 + L ^ 2 := by
  have h1E : 1 + E₀ ≠ 0 := by linarith
  rw [psiAmplitude_def, Real.sq_sqrt hrad, psiEquilibrium_def, psiRadicand_def]
  field_simp [h1E]; ring

/-- Strict pole-avoidance bound $|\psi_{\mathrm{eq}}| + A < 1$ whenever $-1 < E_0$,
$0 \le \mathrm{psiRadicand}$, $|\psi_0| \le 1 + E_0$ (automatic when $0 \le E_0$ and
$|\psi_0| \le 1$), and either $|\psi_0| < 1$ or $L \neq 0$. -/
theorem abs_psiEquilibrium_add_psiAmplitude_lt_one {ψ₀ E₀ L : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L) (hbound : |ψ₀| ≤ 1 + E₀)
    (hpole : |ψ₀| < 1 ∨ L ≠ 0) :
    |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L < 1 := by
  have h1E : 0 < 1 + E₀ := by linarith
  have heq_bounds := abs_le.mp (show |psiEquilibrium ψ₀ E₀| ≤ 1 by
    rw [psiEquilibrium_def, abs_div, abs_of_pos h1E]; exact (div_le_one h1E).mpr hbound)
  have hpos_minus : 0 < (1 - ψ₀) ^ 2 + L ^ 2 :=
    hpole.elim (fun hψ ↦ by nlinarith [(abs_lt.mp hψ).2, sq_nonneg L])
      (fun hL ↦ by nlinarith [sq_pos_of_ne_zero hL, sq_nonneg (1 - ψ₀)])
  have hpos_plus : 0 < (1 + ψ₀) ^ 2 + L ^ 2 :=
    hpole.elim (fun hψ ↦ by nlinarith [(abs_lt.mp hψ).1, sq_nonneg L])
      (fun hL ↦ by nlinarith [sq_pos_of_ne_zero hL, sq_nonneg (1 + ψ₀)])
  have hlt_minus : psiAmplitude ψ₀ E₀ L < 1 - psiEquilibrium ψ₀ E₀ :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by
      have hf := one_sub_psiEquilibrium_sq_sub_psiAmplitude_sq hE hrad
      linarith [pos_of_mul_pos_left (hf.symm ▸ hpos_minus) h1E.le])
  have hlt_plus : psiAmplitude ψ₀ E₀ L < 1 + psiEquilibrium ψ₀ E₀ :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by
      have hf := one_add_psiEquilibrium_sq_sub_psiAmplitude_sq hE hrad
      linarith [pos_of_mul_pos_left (hf.symm ▸ hpos_plus) h1E.le])
  rcases le_or_gt 0 (psiEquilibrium ψ₀ E₀) with hge | hlt
  · rw [abs_of_nonneg hge]; linarith
  · rw [abs_of_neg hlt]; linarith

/-- Global pole avoidance: whenever $|\psi_{\mathrm{eq}}| + A < 1$, the shifted trajectory
`psiShifted ψ₀ E₀ L t₀` stays strictly inside $(-1, 1)$ for all $t \in \mathbb{R}$. -/
theorem psiShifted_mem_Ioo_neg_one_one {ψ₀ E₀ L : ℝ}
    (hlt : |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L < 1) (t₀ t : ℝ) :
    -1 < psiShifted ψ₀ E₀ L t₀ t ∧ psiShifted ψ₀ E₀ L t₀ t < 1 := by
  have hamp_nonneg : 0 ≤ psiAmplitude ψ₀ E₀ L := Real.sqrt_nonneg _
  refine abs_lt.mp ?_
  rw [psiShifted_def, psiExact_def]
  calc
    |psiEquilibrium ψ₀ E₀ + psiAmplitude ψ₀ E₀ L * Real.sin (Real.sqrt (1 + E₀) * (t + t₀))|
      ≤ |psiEquilibrium ψ₀ E₀| +
          psiAmplitude ψ₀ E₀ L * |Real.sin (Real.sqrt (1 + E₀) * (t + t₀))| := by
        simpa [abs_mul, abs_of_nonneg hamp_nonneg] using abs_add_le (psiEquilibrium ψ₀ E₀)
          (psiAmplitude ψ₀ E₀ L * Real.sin (Real.sqrt (1 + E₀) * (t + t₀)))
    _ ≤ |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ < 1 := by linarith

/-- Equatorial margin identity:
$\psi_{\mathrm{eq}}^2 - A^2 = (\psi_0^2 + L^2 - E_0) / (1 + E_0)$. -/
theorem psiEquilibrium_sq_sub_psiAmplitude_sq {ψ₀ E₀ L : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L) :
    psiEquilibrium ψ₀ E₀ ^ 2 - psiAmplitude ψ₀ E₀ L ^ 2 = (ψ₀ ^ 2 + L ^ 2 - E₀) / (1 + E₀) := by
  have h1E : 1 + E₀ ≠ 0 := by linarith
  rw [psiAmplitude_def, Real.sq_sqrt hrad, psiEquilibrium_def, psiRadicand_def]
  field_simp [h1E]; ring

/-- Sharp sub-equatorial criterion: for $-1 < E_0$ and $0 < \psi_0$, the oscillation amplitude is
strictly below the equilibrium center ($A < \psi_{\mathrm{eq}}$) if and only if
$E_0 < \psi_0^2 + L^2$. -/
theorem psiAmplitude_lt_psiEquilibrium_iff {ψ₀ E₀ L : ℝ} (hE : -1 < E₀) (hψ₀ : 0 < ψ₀) :
    psiAmplitude ψ₀ E₀ L < psiEquilibrium ψ₀ E₀ ↔ E₀ < ψ₀ ^ 2 + L ^ 2 := by
  have h1E : 0 < 1 + E₀ := by linarith
  have heq_pos : 0 < psiEquilibrium ψ₀ E₀ := div_pos hψ₀ h1E
  have hrad_mul : (psiEquilibrium ψ₀ E₀ ^ 2 - psiRadicand ψ₀ E₀ L) * (1 + E₀) =
      ψ₀ ^ 2 + L ^ 2 - E₀ := by
    rw [psiEquilibrium_def, psiRadicand_def]; field_simp [h1E.ne']; ring
  rcases le_or_gt 0 (psiRadicand ψ₀ E₀ L) with hrad | hrad_neg
  · refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_of_pow_lt_pow_left₀ 2 heq_pos.le ?_⟩
    · have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rw [psiAmplitude_def, Real.sq_sqrt hrad] at hsq
      nlinarith [hrad_mul, hsq, h1E]
    · rw [psiAmplitude_def, Real.sq_sqrt hrad]
      have hpos : 0 < (psiEquilibrium ψ₀ E₀ ^ 2 - psiRadicand ψ₀ E₀ L) * (1 + E₀) := by
        linarith [hrad_mul]
      linarith [pos_of_mul_pos_left hpos h1E.le]
  · rw [psiAmplitude_def, Real.sqrt_eq_zero_of_nonpos hrad_neg.le]
    exact ⟨fun _ ↦ by nlinarith [hrad_mul, sq_pos_of_pos heq_pos, h1E], fun _ ↦ heq_pos⟩

/-- Whenever `psiAmplitude ψ₀ E₀ L < psiEquilibrium ψ₀ E₀`, `psiShifted ψ₀ E₀ L t₀ t` is strictly
positive for all $t \in \mathbb{R}$. -/
theorem psiShifted_pos {ψ₀ E₀ L : ℝ}
    (hlt : psiAmplitude ψ₀ E₀ L < psiEquilibrium ψ₀ E₀) (t₀ t : ℝ) :
    0 < psiShifted ψ₀ E₀ L t₀ t := by
  have hamp_nonneg : 0 ≤ psiAmplitude ψ₀ E₀ L := Real.sqrt_nonneg _
  have hsin_ge : -1 ≤ Real.sin (Real.sqrt (1 + E₀) * (t + t₀)) := Real.neg_one_le_sin _
  rw [psiShifted_def, psiExact_def]; nlinarith

/-- Northern-hemisphere colatitude confinement: when `psiAmplitude < psiEquilibrium` and
`psiEquilibrium + psiAmplitude < 1`, the colatitude $\theta(t) := \arccos(\psi(t))$ lies strictly
in $(0, \pi / 2)$ for all $t \in \mathbb{R}$. -/
theorem arccos_psiShifted_mem_Ioo {ψ₀ E₀ L : ℝ}
    (hlow : psiAmplitude ψ₀ E₀ L < psiEquilibrium ψ₀ E₀)
    (hhigh : |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L < 1) (t₀ t : ℝ) :
    Real.arccos (psiShifted ψ₀ E₀ L t₀ t) ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hpos : 0 < psiShifted ψ₀ E₀ L t₀ t := psiShifted_pos hlow t₀ t
  have hlt1 : psiShifted ψ₀ E₀ L t₀ t < 1 := (psiShifted_mem_Ioo_neg_one_one hhigh t₀ t).2
  exact ⟨Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) hlt1 le_rfl,
    Real.arccos_zero ▸ Real.arccos_lt_arccos (by norm_num) hpos hlt1.le⟩

/-- Explicit first derivative of `psiShifted ψ₀ E₀ L t₀` at any time $t \in \mathbb{R}$. -/
theorem hasDerivAt_psiShifted (ψ₀ E₀ L t₀ t : ℝ) :
    HasDerivAt (psiShifted ψ₀ E₀ L t₀)
      (psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀) *
        Real.cos (Real.sqrt (1 + E₀) * (t + t₀))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + E₀) * (s + t₀)) (Real.sqrt (1 + E₀)) t := by
    simpa using (((hasDerivAt_id' t).add_const t₀).const_mul (Real.sqrt (1 + E₀))).congr_deriv
      (by ring)
  exact ((hlin.sin.const_mul (psiAmplitude ψ₀ E₀ L)).const_add (psiEquilibrium ψ₀ E₀)).congr_deriv
    (by ring)

/-- Explicit second derivative of `psiShifted ψ₀ E₀ L t₀` for $-1 < E_0$:
$\ddot{\psi}(t) = -(1 + E_0)\psi(t) + \psi_0$. -/
theorem hasDerivAt_deriv_psiShifted {ψ₀ E₀ : ℝ} (hE : -1 < E₀) (L t₀ t : ℝ) :
    HasDerivAt (deriv (psiShifted ψ₀ E₀ L t₀)) (-(1 + E₀) * psiShifted ψ₀ E₀ L t₀ t + ψ₀) t := by
  have h1E_pos : 0 < 1 + E₀ := by linarith
  rw [show deriv (psiShifted ψ₀ E₀ L t₀) = fun s ↦
      psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀) * Real.cos (Real.sqrt (1 + E₀) * (s + t₀)) from
    funext fun s ↦ (hasDerivAt_psiShifted ψ₀ E₀ L t₀ s).deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + E₀) * (s + t₀)) (Real.sqrt (1 + E₀)) t := by
    simpa using (((hasDerivAt_id' t).add_const t₀).const_mul (Real.sqrt (1 + E₀))).congr_deriv
      (by ring)
  refine (hlin.cos.const_mul (psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀))).congr_deriv ?_
  calc
    psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀) *
        (-Real.sin (Real.sqrt (1 + E₀) * (t + t₀)) * Real.sqrt (1 + E₀))
      = -(Real.sqrt (1 + E₀) ^ 2 * psiAmplitude ψ₀ E₀ L *
          Real.sin (Real.sqrt (1 + E₀) * (t + t₀))) := by ring
    _ = -((1 + E₀) * psiAmplitude ψ₀ E₀ L * Real.sin (Real.sqrt (1 + E₀) * (t + t₀))) := by
          rw [Real.sq_sqrt h1E_pos.le]
    _ = -(1 + E₀) * psiShifted ψ₀ E₀ L t₀ t + ψ₀ := by
          rw [psiShifted_def, psiExact_def, psiEquilibrium_def]; field_simp [h1E_pos.ne']; ring

/-- Second-order linear harmonic ODE satisfied by `psiShifted ψ₀ E₀ L t₀` for $-1 < E_0$. -/
theorem deriv_deriv_psiShifted {ψ₀ E₀ : ℝ} (hE : -1 < E₀) (L t₀ t : ℝ) :
    deriv (deriv (psiShifted ψ₀ E₀ L t₀)) t = -(1 + E₀) * psiShifted ψ₀ E₀ L t₀ t + ψ₀ :=
  (hasDerivAt_deriv_psiShifted hE L t₀ t).deriv

/-- Exact satisfaction of the transformed first-order nonlinear ODE by `psiShifted ψ₀ E₀ L t₀`
for $-1 < E_0$ and $0 \le \mathrm{psiRadicand}(\psi_0, E_0, L)$. -/
theorem sq_deriv_psiShifted {ψ₀ E₀ L : ℝ} (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L)
    (t₀ t : ℝ) :
    (deriv (psiShifted ψ₀ E₀ L t₀) t) ^ 2 =
      E₀ - L ^ 2 - E₀ * (psiShifted ψ₀ E₀ L t₀ t) ^ 2 -
        transformedPotential ψ₀ (psiShifted ψ₀ E₀ L t₀ t) := by
  have h1E_pos : 0 < 1 + E₀ := by linarith
  have h1E_ne : 1 + E₀ ≠ 0 := h1E_pos.ne'
  rw [(hasDerivAt_psiShifted ψ₀ E₀ L t₀ t).deriv, transformedPotential_def, psiShifted_def,
    psiExact_def]
  set s := Real.sin (Real.sqrt (1 + E₀) * (t + t₀))
  set c := Real.cos (Real.sqrt (1 + E₀) * (t + t₀))
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination Real.sin_sq_add_cos_sq _
  have hA2 : psiAmplitude ψ₀ E₀ L ^ 2 = psiRadicand ψ₀ E₀ L := by
    rw [psiAmplitude_def, Real.sq_sqrt hrad]
  calc
    (psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀) * c) ^ 2
      = psiAmplitude ψ₀ E₀ L ^ 2 * Real.sqrt (1 + E₀) ^ 2 * c ^ 2 := by ring
    _ = psiRadicand ψ₀ E₀ L * (1 + E₀) * (1 - s ^ 2) := by
        rw [hA2, Real.sq_sqrt h1E_pos.le, hc2]
    _ = (E₀ - L ^ 2 - E₀ * ψ₀ ^ 2 / (1 + E₀)) -
          (1 + E₀) * (psiAmplitude ψ₀ E₀ L ^ 2 * s ^ 2) := by
        rw [hA2, psiRadicand_def]; field_simp [h1E_ne]
    _ = E₀ - L ^ 2 - E₀ * (psiEquilibrium ψ₀ E₀ + psiAmplitude ψ₀ E₀ L * s) ^ 2 -
          (psiEquilibrium ψ₀ E₀ + psiAmplitude ψ₀ E₀ L * s - ψ₀) ^ 2 := by
        rw [psiEquilibrium_def]; field_simp [h1E_ne]; ring

/-- Exact first-order and second-order ODE satisfaction for the unshifted solution `psiExact`
($t_0 = 0$). -/
theorem psiExact_satisfies_odes {ψ₀ E₀ L : ℝ} (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L)
    (t : ℝ) :
    (deriv (psiExact ψ₀ E₀ L) t) ^ 2 =
        E₀ - L ^ 2 - E₀ * (psiExact ψ₀ E₀ L t) ^ 2 -
          transformedPotential ψ₀ (psiExact ψ₀ E₀ L t) ∧
      deriv (deriv (psiExact ψ₀ E₀ L)) t = -(1 + E₀) * psiExact ψ₀ E₀ L t + ψ₀ := by
  have hfun : psiExact ψ₀ E₀ L = psiShifted ψ₀ E₀ L 0 :=
    funext fun s ↦ (psiShifted_zero _ _ _ s).symm
  rw [hfun]
  exact ⟨sq_deriv_psiShifted hE hrad 0 t, deriv_deriv_psiShifted hE L 0 t⟩

/-- Quadrature integral identity (Supplementary Material Section II): along any interval
$[t_1, t_2]$ on which $\dot{\psi}(\tau) > 0$, integrating $(\sqrt{E_0 - L^2 - E_0 u^2 - U(u)})^{-1}$
from $\psi(t_1)$ to $\psi(t_2)$ recovers the elapsed reduced time $t_2 - t_1$. -/
theorem integral_inv_sqrt_radicand_eq_sub {ψ₀ E₀ L t₀ t₁ t₂ : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand ψ₀ E₀ L) (ht : t₁ ≤ t₂)
    (hmono : ∀ τ ∈ Set.Icc t₁ t₂, 0 < deriv (psiShifted ψ₀ E₀ L t₀) τ) :
    ∫ u in (psiShifted ψ₀ E₀ L t₀ t₁)..(psiShifted ψ₀ E₀ L t₀ t₂),
      (Real.sqrt (E₀ - L ^ 2 - E₀ * u ^ 2 - transformedPotential ψ₀ u))⁻¹ = t₂ - t₁ := by
  set ψ : ℝ → ℝ := psiShifted ψ₀ E₀ L t₀
  set ψ' : ℝ → ℝ := deriv ψ
  set g : ℝ → ℝ := fun u ↦ (Real.sqrt (E₀ - L ^ 2 - E₀ * u ^ 2 - transformedPotential ψ₀ u))⁻¹
  have hψ_deriv : ∀ τ ∈ Set.uIcc t₁ t₂, HasDerivAt ψ (ψ' τ) τ := fun τ _ ↦
    (hasDerivAt_psiShifted ψ₀ E₀ L t₀ τ).differentiableAt.hasDerivAt
  have hψ'_eq : ψ' = fun s ↦
      psiAmplitude ψ₀ E₀ L * Real.sqrt (1 + E₀) * Real.cos (Real.sqrt (1 + E₀) * (s + t₀)) :=
    funext fun s ↦ (hasDerivAt_psiShifted ψ₀ E₀ L t₀ s).deriv
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc t₁ t₂) := by
    rw [hψ'_eq]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).continuousOn
  have hrad_ψ : ∀ τ,
      E₀ - L ^ 2 - E₀ * (ψ τ) ^ 2 - transformedPotential ψ₀ (ψ τ) = (ψ' τ) ^ 2 := fun τ ↦
    (sq_deriv_psiShifted hE hrad t₀ τ).symm
  have hg_cont : ContinuousOn g (ψ '' Set.uIcc t₁ t₂) := by
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn ?_) ?_
    · exact ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sub
        ((continuous_id.sub continuous_const).pow 2)).continuousOn
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [Set.uIcc_of_le ht] at hτ
      rw [hrad_ψ τ, Real.sqrt_sq (hmono τ hτ).le]
      exact (hmono τ hτ).ne'
  rw [← intervalIntegral.integral_comp_mul_deriv' hψ_deriv hψ'_cont hg_cont]
  have hcongr : Set.EqOn (fun τ ↦ (g ∘ ψ) τ * ψ' τ) (fun _ ↦ (1 : ℝ)) (Set.uIcc t₁ t₂) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    dsimp [g, Function.comp]
    rw [hrad_ψ τ, Real.sqrt_sq (hmono τ hτ).le]
    exact inv_mul_cancel₀ (hmono τ hτ).ne'
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]

/-- Phase offset $t_0$ matching arbitrary initial reduced data $(\theta_{\mathrm{init}},
\dot{\theta}_{\mathrm{init}})$ at $t = 0$. -/
noncomputable def psiPhase (ψ₀ θInit θDotInit E₀ L : ℝ) : ℝ :=
  let ω := Real.sqrt (1 + E₀)
  let A := psiAmplitude ψ₀ E₀ L
  let X := -Real.sin θInit * θDotInit / ω
  let Y := Real.cos θInit - psiEquilibrium ψ₀ E₀
  if 0 ≤ X then Real.arcsin (Y / A) / ω else (Real.pi - Real.arcsin (Y / A)) / ω

theorem psiPhase_def (ψ₀ θInit θDotInit E₀ L : ℝ) :
    psiPhase ψ₀ θInit θDotInit E₀ L =
      let ω := Real.sqrt (1 + E₀)
      let A := psiAmplitude ψ₀ E₀ L
      let X := -Real.sin θInit * θDotInit / ω
      let Y := Real.cos θInit - psiEquilibrium ψ₀ E₀
      if 0 ≤ X then Real.arcsin (Y / A) / ω else (Real.pi - Real.arcsin (Y / A)) / ω := rfl

private lemma psiShifted_psiPhase_init (θ₀ : ℝ) {θInit : ℝ} (hθ : θInit ∈ Set.Ioo 0 Real.pi)
    (θDotInit E₀ L : ℝ)
    (hE₀_eq : E₀ = θDotInit ^ 2 + L ^ 2 / Real.sin θInit ^ 2 + reducedPotential θ₀ θInit) :
    psiShifted (Real.cos θ₀) E₀ L (psiPhase (Real.cos θ₀) θInit θDotInit E₀ L) 0 =
        Real.cos θInit ∧
      deriv (psiShifted (Real.cos θ₀) E₀ L (psiPhase (Real.cos θ₀) θInit θDotInit E₀ L)) 0 =
        -Real.sin θInit * θDotInit := by
  obtain ⟨_, h1E, hsum_sq, hrad⟩ := psiRadicand_nonneg_of_eq θ₀ hθ hE₀_eq
  set ψ₀ : ℝ := Real.cos θ₀; set ω : ℝ := Real.sqrt (1 + E₀); set A : ℝ := psiAmplitude ψ₀ E₀ L
  set X : ℝ := -Real.sin θInit * θDotInit / ω; set Y : ℝ := Real.cos θInit - psiEquilibrium ψ₀ E₀
  set t₀ : ℝ := psiPhase ψ₀ θInit θDotInit E₀ L
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr h1E).ne'
  have hω_sq : ω ^ 2 = 1 + E₀ := Real.sq_sqrt h1E.le
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = psiRadicand ψ₀ E₀ L := Real.sq_sqrt hrad
  have hXY : X ^ 2 + Y ^ 2 = A ^ 2 := by
    have hX2 : ω ^ 2 * X ^ 2 = (-Real.sin θInit * θDotInit) ^ 2 := by dsimp [X]; field_simp [hω_ne]
    apply mul_left_cancel₀ h1E.ne'
    calc
      (1 + E₀) * (X ^ 2 + Y ^ 2) = ω ^ 2 * X ^ 2 + (1 + E₀) * Y ^ 2 := by rw [← hω_sq]; ring
      _ = (1 + E₀) * A ^ 2 := by rw [hX2, ← hsum_sq, hA_sq]
  have hsin_cos : A * Real.sin (ω * t₀) = Y ∧ A * Real.cos (ω * t₀) = X := by
    rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
    · have hA0' : A = 0 := hA0.symm
      simp [hA0', show X = 0 by nlinarith [sq_nonneg X, sq_nonneg Y, hXY, hA0'],
        show Y = 0 by nlinarith [sq_nonneg X, sq_nonneg Y, hXY, hA0']]
    · have hA_ne : A ≠ 0 := hA_pos.ne'
      have hYA_sq : (Y / A) ^ 2 + (X / A) ^ 2 = 1 := by field_simp [hA_ne]; linarith [hXY]
      have hYA_b := abs_le.mp ((sq_le_sq.mp (show (Y / A) ^ 2 ≤ 1 ^ 2 by
        nlinarith [sq_nonneg (X / A), hYA_sq])).trans_eq abs_one)
      have hsin_arc := Real.sin_arcsin hYA_b.1 hYA_b.2
      have hcos_arc : Real.cos (Real.arcsin (Y / A)) = |X| / A := by
        rw [Real.cos_arcsin, show 1 - (Y / A) ^ 2 = (X / A) ^ 2 by linarith [hYA_sq],
          Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg hA_nonneg]
      change A * Real.sin (ω * (if 0 ≤ X then Real.arcsin (Y / A) / ω
          else (Real.pi - Real.arcsin (Y / A)) / ω)) = Y ∧
        A * Real.cos (ω * (if 0 ≤ X then Real.arcsin (Y / A) / ω
          else (Real.pi - Real.arcsin (Y / A)) / ω)) = X
      split_ifs with hX_nonneg
      · rw [mul_div_cancel₀ _ hω_ne, hsin_arc, hcos_arc, abs_of_nonneg hX_nonneg]
        exact ⟨mul_div_cancel₀ Y hA_ne, mul_div_cancel₀ X hA_ne⟩
      · push Not at hX_nonneg
        rw [mul_div_cancel₀ _ hω_ne, Real.sin_pi_sub, Real.cos_pi_sub, hsin_arc, hcos_arc,
          abs_of_neg hX_nonneg]
        exact ⟨mul_div_cancel₀ Y hA_ne, by field_simp [hA_ne]⟩
  refine ⟨by rw [psiShifted_def, zero_add, psiExact_def, hsin_cos.1]; dsimp [Y]; ring, ?_⟩
  rw [(hasDerivAt_psiShifted ψ₀ E₀ L t₀ 0).deriv, zero_add,
    show A * ω * Real.cos (ω * t₀) = ω * (A * Real.cos (ω * t₀)) by ring, hsin_cos.2]
  exact mul_div_cancel₀ _ hω_ne

/-- Exact reduced colatitude trajectory $\theta(\tau) = \arccos(\psi(\tau))$. -/
noncomputable def colatExact (ψ₀ E₀ L t₀ τ : ℝ) : ℝ :=
  Real.arccos (psiShifted ψ₀ E₀ L t₀ τ)

theorem colatExact_def (ψ₀ E₀ L t₀ τ : ℝ) :
    colatExact ψ₀ E₀ L t₀ τ = Real.arccos (psiShifted ψ₀ E₀ L t₀ τ) := rfl

/-- Exact reduced azimuthal trajectory
$\varphi(\tau) = \varphi_{\mathrm{init}} + \int_0^\tau L / \sin^2(\theta(s))\,ds$. -/
noncomputable def azimExact (ψ₀ E₀ L t₀ φInit τ : ℝ) : ℝ :=
  φInit + ∫ s in (0 : ℝ)..τ, L / Real.sin (colatExact ψ₀ E₀ L t₀ s) ^ 2

theorem azimExact_def (ψ₀ E₀ L t₀ φInit τ : ℝ) :
    azimExact ψ₀ E₀ L t₀ φInit τ =
      φInit + ∫ s in (0 : ℝ)..τ, L / Real.sin (colatExact ψ₀ E₀ L t₀ s) ^ 2 := rfl

private lemma hasDerivAt_colatExact {ψ₀ E₀ L : ℝ}
    (hhigh : |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L < 1) (t₀ τ : ℝ) :
    HasDerivAt (colatExact ψ₀ E₀ L t₀)
      (-deriv (psiShifted ψ₀ E₀ L t₀) τ / Real.sin (colatExact ψ₀ E₀ L t₀ τ)) τ := by
  obtain ⟨hgt, hlt⟩ := psiShifted_mem_Ioo_neg_one_one hhigh t₀ τ
  have hd_arc := Real.hasDerivAt_arccos (x := psiShifted ψ₀ E₀ L t₀ τ) (by linarith) (by linarith)
  have hd_ψ := (hasDerivAt_psiShifted ψ₀ E₀ L t₀ τ).differentiableAt.hasDerivAt
  refine (hd_arc.comp τ hd_ψ).congr_deriv ?_
  rw [colatExact_def, Real.sin_arccos]; ring

private lemma hasDerivAt_deriv_colatExact {θ₀ E₀ L : ℝ}
    (hE : -1 < E₀) (hrad : 0 ≤ psiRadicand (Real.cos θ₀) E₀ L)
    (hhigh : |psiEquilibrium (Real.cos θ₀) E₀| + psiAmplitude (Real.cos θ₀) E₀ L < 1)
    (t₀ τ : ℝ) :
    let θ := colatExact (Real.cos θ₀) E₀ L t₀
    HasDerivAt (deriv θ)
      (L ^ 2 * Real.cos (θ τ) / Real.sin (θ τ) ^ 3 -
        (1 / 2 : ℝ) * deriv (reducedPotential θ₀) (θ τ)) τ := by
  dsimp only
  set ψ₀ := Real.cos θ₀
  set ψ := psiShifted ψ₀ E₀ L t₀
  set θ := colatExact ψ₀ E₀ L t₀
  obtain ⟨hgt, hlt⟩ := psiShifted_mem_Ioo_neg_one_one hhigh t₀ τ
  have hcos_θ : Real.cos (θ τ) = ψ τ := Real.cos_arccos hgt.le hlt.le
  have hsin_ne : Real.sin (θ τ) ≠ 0 := by
    change Real.sin (colatExact ψ₀ E₀ L t₀ τ) ≠ 0
    rw [colatExact_def, Real.sin_arccos]
    exact (Real.sqrt_pos.mpr (by nlinarith [hgt, hlt])).ne'
  rw [show deriv θ = fun s ↦ -deriv ψ s / Real.sin (θ s) from
    funext fun s ↦ (hasDerivAt_colatExact hhigh t₀ s).deriv]
  have hd_neg_ψ' : HasDerivAt (fun s ↦ -deriv ψ s) ((1 + E₀) * ψ τ - ψ₀) τ :=
    (hasDerivAt_deriv_psiShifted hE L t₀ τ).fun_neg.congr_deriv (by ring)
  have hd_sin_θ : HasDerivAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ τ) * (-deriv ψ τ / Real.sin (θ τ))) τ :=
    (Real.hasDerivAt_sin (θ τ)).comp τ (hasDerivAt_colatExact hhigh t₀ τ)
  refine (hd_neg_ψ'.div hd_sin_θ hsin_ne).congr_deriv ?_
  rw [deriv_reducedPotential hsin_ne θ₀, hcos_θ]
  have hψ'_sq : (deriv ψ τ) ^ 2 = E₀ - L ^ 2 - E₀ * (ψ τ) ^ 2 - (ψ τ - ψ₀) ^ 2 := by
    simpa only [transformedPotential_def] using sq_deriv_psiShifted hE hrad t₀ τ
  have hsin_sq : Real.sin (θ τ) ^ 2 = 1 - ψ τ ^ 2 := by
    rw [← hcos_θ]; linear_combination Real.sin_sq_add_cos_sq (θ τ)
  field_simp [hsin_ne]
  linear_combination ((1 + E₀) * ψ τ - ψ₀) * hsin_sq - ψ τ * hψ'_sq

private lemma hasDerivAt_azimExact {ψ₀ E₀ L : ℝ}
    (hhigh : |psiEquilibrium ψ₀ E₀| + psiAmplitude ψ₀ E₀ L < 1) (t₀ φInit τ : ℝ) :
    HasDerivAt (azimExact ψ₀ E₀ L t₀ φInit)
      (L / Real.sin (colatExact ψ₀ E₀ L t₀ τ) ^ 2) τ := by
  have hcont_colat := Differentiable.continuous fun s ↦
    (hasDerivAt_colatExact hhigh t₀ s).differentiableAt
  have hsin_ne : ∀ s, Real.sin (colatExact ψ₀ E₀ L t₀ s) ^ 2 ≠ 0 := fun s ↦ by
    obtain ⟨hgt, hlt⟩ := psiShifted_mem_Ioo_neg_one_one hhigh t₀ s
    rw [colatExact_def, Real.sin_arccos]
    exact pow_ne_zero 2 (Real.sqrt_pos.mpr (by nlinarith [hgt, hlt])).ne'
  have hcont_int : Continuous (fun s ↦ L / Real.sin (colatExact ψ₀ E₀ L t₀ s) ^ 2) :=
    continuous_const.div ((Real.continuous_sin.comp hcont_colat).pow 2) hsin_ne
  exact (hcont_int.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add φInit

/-! ### 2. Global 12-Coordinate Exact Three-Body Hamiltonian Solution -/

/-- Reduced mechanical energy $E_0 = \frac{p_{\theta,\mathrm{init}}^2 +
p_{\varphi,\mathrm{init}}^2 / \sin^2\theta_{\mathrm{init}}}{4 m} + V(\theta_{\mathrm{init}})$
associated with symmetric three-body initial data. -/
noncomputable def threeBodyReducedEnergy (m θ₀ θInit pThetaInit pPhiInit : ℝ) : ℝ :=
  (pThetaInit ^ 2 + pPhiInit ^ 2 / Real.sin θInit ^ 2) / (4 * m) + reducedPotential θ₀ θInit

theorem threeBodyReducedEnergy_def (m θ₀ θInit pThetaInit pPhiInit : ℝ) :
    threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit =
      (pThetaInit ^ 2 + pPhiInit ^ 2 / Real.sin θInit ^ 2) / (4 * m) +
        reducedPotential θ₀ θInit := rfl

/-- Reduced angular momentum $L = p_{\varphi,\mathrm{init}} / (2\sqrt{m})$ associated with
symmetric three-body initial data. -/
noncomputable def threeBodyReducedAngMom (m pPhiInit : ℝ) : ℝ := pPhiInit / (2 * Real.sqrt m)

theorem threeBodyReducedAngMom_def (m pPhiInit : ℝ) :
    threeBodyReducedAngMom m pPhiInit = pPhiInit / (2 * Real.sqrt m) := rfl

/-- Initial phase $t_0$ for the three-body exact solution. -/
noncomputable def threeBodyPhase (m θ₀ θInit pThetaInit pPhiInit : ℝ) : ℝ :=
  psiPhase (Real.cos θ₀) θInit (pThetaInit / (2 * Real.sqrt m))
    (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit) (threeBodyReducedAngMom m pPhiInit)

theorem threeBodyPhase_def (m θ₀ θInit pThetaInit pPhiInit : ℝ) :
    threeBodyPhase m θ₀ θInit pThetaInit pPhiInit =
      psiPhase (Real.cos θ₀) θInit (pThetaInit / (2 * Real.sqrt m))
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
        (threeBodyReducedAngMom m pPhiInit) := rfl

/-- Exact three-body colatitude coordinate curve $\Theta(t) : \mathrm{Fin}\ 3 \to \mathbb{R}$. -/
noncomputable def threeBodyTheta (m θ₀ θInit pThetaInit pPhiInit t : ℝ) : Fin 3 → ℝ :=
  threeFoldTheta (colatExact (Real.cos θ₀) (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
    (threeBodyReducedAngMom m pPhiInit) (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit)
    (2 / Real.sqrt m * t))

theorem threeBodyTheta_def (m θ₀ θInit pThetaInit pPhiInit t : ℝ) :
    threeBodyTheta m θ₀ θInit pThetaInit pPhiInit t =
      threeFoldTheta (colatExact (Real.cos θ₀)
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
        (threeBodyReducedAngMom m pPhiInit) (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit)
        (2 / Real.sqrt m * t)) := rfl

/-- Exact three-body azimuthal coordinate curve $\Phi(t) : \mathrm{Fin}\ 3 \to \mathbb{R}$. -/
noncomputable def threeBodyPhi (m θ₀ θInit φInit pThetaInit pPhiInit t : ℝ) : Fin 3 → ℝ :=
  threeFoldPhi (azimExact (Real.cos θ₀) (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
    (threeBodyReducedAngMom m pPhiInit) (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit)
    φInit (2 / Real.sqrt m * t))

theorem threeBodyPhi_def (m θ₀ θInit φInit pThetaInit pPhiInit t : ℝ) :
    threeBodyPhi m θ₀ θInit φInit pThetaInit pPhiInit t =
      threeFoldPhi (azimExact (Real.cos θ₀)
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
        (threeBodyReducedAngMom m pPhiInit) (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit)
        φInit (2 / Real.sqrt m * t)) := rfl

/-- Exact three-body colatitude momentum curve $P_\Theta(t) : \mathrm{Fin}\ 3 \to \mathbb{R}$. -/
noncomputable def threeBodyPTheta (m θ₀ θInit pThetaInit pPhiInit t : ℝ) : Fin 3 → ℝ :=
  fun _ ↦ m * deriv (fun s ↦ colatExact (Real.cos θ₀)
    (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit) (threeBodyReducedAngMom m pPhiInit)
    (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit) (2 / Real.sqrt m * s)) t

theorem threeBodyPTheta_def (m θ₀ θInit pThetaInit pPhiInit t : ℝ) :
    threeBodyPTheta m θ₀ θInit pThetaInit pPhiInit t =
      fun _ ↦ m * deriv (fun s ↦ colatExact (Real.cos θ₀)
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
        (threeBodyReducedAngMom m pPhiInit) (threeBodyPhase m θ₀ θInit pThetaInit pPhiInit)
        (2 / Real.sqrt m * s)) t := rfl

/-- Exact three-body azimuthal momentum curve $P_\Phi(t) : \mathrm{Fin}\ 3 \to \mathbb{R}$. -/
def threeBodyPPhi (pPhiInit : ℝ) (_t : ℝ) : Fin 3 → ℝ := fun _ ↦ pPhiInit

theorem threeBodyPPhi_def (pPhiInit t : ℝ) : threeBodyPPhi pPhiInit t = fun _ ↦ pPhiInit := rfl

@[simp, grind =] theorem threeBodyPPhi_apply (pPhiInit t : ℝ) (i : Fin 3) :
    threeBodyPPhi pPhiInit t i = pPhiInit := rfl

/-- Global exact three-body Hamiltonian solution theorem: under northern-hemisphere sub-equatorial
initial conditions (`psiAmplitude < psiEquilibrium`, equivalently $E_0 < \cos^2\theta_0 + L^2$),
the explicit 12-coordinate curve `(threeBodyTheta, threeBodyPhi, threeBodyPTheta, threeBodyPPhi)`
matches the initial data at $t = 0$, remains strictly inside $\Theta_i(t) \in (0, \pi / 2)$ for all
$t \in \mathbb{R}$, and solves Hamilton's equations for `benchmarkHamiltonian m R θ₀` at every
time $t \in \mathbb{R}$ and for every particle $i \in \mathrm{Fin}\ 3$. -/
theorem threeBody_is_exact_hamiltonian_solution
    {m R θ₀ θInit : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hθInit : θInit ∈ Set.Ioo 0 (Real.pi / 2))
    (φInit pThetaInit pPhiInit : ℝ)
    (hamp : psiAmplitude (Real.cos θ₀)
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)
        (threeBodyReducedAngMom m pPhiInit) <
      psiEquilibrium (Real.cos θ₀)
        (threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit)) :
    let Θ := threeBodyTheta m θ₀ θInit pThetaInit pPhiInit
    let Φ := threeBodyPhi m θ₀ θInit φInit pThetaInit pPhiInit
    let PΘ := threeBodyPTheta m θ₀ θInit pThetaInit pPhiInit
    let PΦ := threeBodyPPhi pPhiInit
    Θ 0 = threeFoldTheta θInit ∧
      Φ 0 = threeFoldPhi φInit ∧
      PΘ 0 = (fun _ ↦ pThetaInit) ∧
      PΦ 0 = (fun _ ↦ pPhiInit) ∧
      (∀ t : ℝ, ∀ i : Fin 3, Θ t i ∈ Set.Ioo 0 (Real.pi / 2) ∧
        DifferentiableAt ℝ (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
          (Function.update (PΘ t) i p) (PΦ t)) (PΘ t i) ∧
        DifferentiableAt ℝ (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
          (PΘ t) (Function.update (PΦ t) i p)) (PΦ t i) ∧
        DifferentiableAt ℝ (fun θ_i ↦ benchmarkHamiltonian m R θ₀
          (Function.update (Θ t) i θ_i) (Φ t) (PΘ t) (PΦ t)) (Θ t i) ∧
        DifferentiableAt ℝ (fun φ_i ↦ benchmarkHamiltonian m R θ₀
          (Θ t) (Function.update (Φ t) i φ_i) (PΘ t) (PΦ t)) (Φ t i) ∧
        HasDerivAt (fun s ↦ Θ s i)
          (deriv (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
            (Function.update (PΘ t) i p) (PΦ t)) (PΘ t i)) t ∧
        HasDerivAt (fun s ↦ Φ s i)
          (deriv (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
            (PΘ t) (Function.update (PΦ t) i p)) (PΦ t i)) t ∧
        HasDerivAt (fun s ↦ PΘ s i)
          (-deriv (fun θ_i ↦ benchmarkHamiltonian m R θ₀
            (Function.update (Θ t) i θ_i) (Φ t) (PΘ t) (PΦ t)) (Θ t i)) t ∧
        HasDerivAt (fun s ↦ PΦ s i)
          (-deriv (fun φ_i ↦ benchmarkHamiltonian m R θ₀
            (Θ t) (Function.update (Φ t) i φ_i) (PΘ t) (PΦ t)) (Φ t i)) t) := by
  dsimp only
  set E₀ := threeBodyReducedEnergy m θ₀ θInit pThetaInit pPhiInit
  set L := threeBodyReducedAngMom m pPhiInit
  set θDotInit := pThetaInit / (2 * Real.sqrt m)
  set t₀ := threeBodyPhase m θ₀ θInit pThetaInit pPhiInit
  have hm_ne : m ≠ 0 := hm.ne'
  have hsqrtm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hθInit_pi : θInit ∈ Set.Ioo 0 Real.pi := ⟨hθInit.1, by linarith [hθInit.2, Real.pi_pos]⟩
  have hE₀_eq : E₀ = θDotInit ^ 2 + L ^ 2 / Real.sin θInit ^ 2 + reducedPotential θ₀ θInit := by
    dsimp [E₀, threeBodyReducedEnergy, θDotInit, L, threeBodyReducedAngMom]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hm.le]; field_simp [hm_ne]; ring
  obtain ⟨hE₀_nonneg, _, _, hrad⟩ := psiRadicand_nonneg_of_eq θ₀ hθInit_pi hE₀_eq
  have hE_gt : -1 < E₀ := by linarith
  have hcos_θ₀_lt : |Real.cos θ₀| < 1 := by
    rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩),
      ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ₀.2, Real.pi_pos]) hθ₀.1
  have hhigh : |psiEquilibrium (Real.cos θ₀) E₀| + psiAmplitude (Real.cos θ₀) E₀ L < 1 :=
    abs_psiEquilibrium_add_psiAmplitude_lt_one hE_gt hrad (by linarith [hcos_θ₀_lt])
      (Or.inl hcos_θ₀_lt)
  have hinit_ψ : psiShifted (Real.cos θ₀) E₀ L t₀ 0 = Real.cos θInit ∧
      deriv (psiShifted (Real.cos θ₀) E₀ L t₀) 0 = -Real.sin θInit * θDotInit :=
    psiShifted_psiPhase_init θ₀ hθInit_pi θDotInit E₀ L hE₀_eq
  set κ : ℝ := 2 / Real.sqrt m
  have hκ_sq : κ ^ 2 = 4 / m := by dsimp [κ]; rw [div_pow, Real.sq_sqrt hm.le]; norm_num
  have hκ_L : κ * L = pPhiInit / m := by
    dsimp [κ, L, threeBodyReducedAngMom]
    rw [show 2 / Real.sqrt m * (pPhiInit / (2 * Real.sqrt m)) = pPhiInit / Real.sqrt m ^ 2 by
      field_simp [hsqrtm_ne], Real.sq_sqrt hm.le]
  have hκ_θDot : κ * θDotInit = pThetaInit / m := by
    dsimp [κ, θDotInit]
    rw [show 2 / Real.sqrt m * (pThetaInit / (2 * Real.sqrt m)) = pThetaInit / Real.sqrt m ^ 2 by
      field_simp [hsqrtm_ne], Real.sq_sqrt hm.le]
  have hκ_lin : ∀ t, HasDerivAt (fun s : ℝ ↦ κ * s) κ t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).const_mul κ).congr_deriv (by ring)
  set Θ := threeBodyTheta m θ₀ θInit pThetaInit pPhiInit
  set Φ := threeBodyPhi m θ₀ θInit φInit pThetaInit pPhiInit
  set PΘ := threeBodyPTheta m θ₀ θInit pThetaInit pPhiInit
  set PΦ := threeBodyPPhi pPhiInit
  set θs : ℝ → ℝ := fun s ↦ colatExact (Real.cos θ₀) E₀ L t₀ (κ * s)
  set φs : ℝ → ℝ := fun s ↦ azimExact (Real.cos θ₀) E₀ L t₀ φInit (κ * s)
  have hd_colat : ∀ t, HasDerivAt θs
      (κ * (-deriv (psiShifted (Real.cos θ₀) E₀ L t₀) (κ * t) /
        Real.sin (colatExact (Real.cos θ₀) E₀ L t₀ (κ * t)))) t := fun t ↦
    ((hasDerivAt_colatExact hhigh t₀ (κ * t)).comp t (hκ_lin t)).congr_deriv (by ring)
  have hd_azim : ∀ t, HasDerivAt φs
      (κ * (L / Real.sin (colatExact (Real.cos θ₀) E₀ L t₀ (κ * t)) ^ 2)) t := fun t ↦
    ((hasDerivAt_azimExact hhigh t₀ φInit (κ * t)).comp t (hκ_lin t)).congr_deriv (by ring)
  have hΘ0_s : θs 0 = θInit := by
    change Real.arccos (psiShifted (Real.cos θ₀) E₀ L t₀ (κ * 0)) = θInit
    rw [mul_zero, hinit_ψ.1]
    exact Real.arccos_cos hθInit.1.le (by linarith [hθInit.2, Real.pi_pos])
  have hΦ0_s : φs 0 = φInit := by
    dsimp [φs]; rw [mul_zero, azimExact_def, intervalIntegral.integral_same, add_zero]
  have hPΘ0 : PΘ 0 = fun _ ↦ pThetaInit := by
    ext i; change m * deriv θs 0 = pThetaInit; rw [(hd_colat 0).deriv]
    have hmul0 : κ * 0 = 0 := mul_zero κ
    have hsin0 := (Real.sin_pos_of_pos_of_lt_pi hθInit_pi.1 hθInit_pi.2).ne'
    rw [hmul0, hinit_ψ.2, show colatExact (Real.cos θ₀) E₀ L t₀ 0 = θInit by
      rw [← hmul0]; exact hΘ0_s]
    calc
      m * (κ * (-(-Real.sin θInit * θDotInit) / Real.sin θInit))
        = m * (κ * θDotInit) := by field_simp [hsin0]
      _ = pThetaInit := by rw [hκ_θDot, mul_div_cancel₀ _ hm_ne]
  refine ⟨by change threeFoldTheta (θs 0) = _; rw [hΘ0_s],
    by change threeFoldPhi (φs 0) = _; rw [hΦ0_s], hPΘ0, rfl, fun t i ↦ ?_⟩
  have hθt_mem : θs t ∈ Set.Ioo 0 (Real.pi / 2) := arccos_psiShifted_mem_Ioo hamp hhigh t₀ (κ * t)
  have hsin_ne : Real.sin (θs t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθt_mem.1 (by linarith [hθt_mem.2, Real.pi_pos])).ne'
  have hH_pθ : HasDerivAt (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
        (Function.update (PΘ t) i p) (PΦ t)) (PΘ t i / m) (PΘ t i) := by
    rw [show (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t) (Function.update (PΘ t) i p) (PΦ t)) =
      fun p ↦ benchmarkH1 m (Function.update (PΘ t) i p) +
        (benchmarkH2 m (Θ t) (PΦ t) + benchmarkH3 θ₀ R (Θ t) (Φ t)) by
      ext p; rw [benchmarkHamiltonian_def, add_assoc]]
    exact (hasDerivAt_benchmarkH1_update hm (PΘ t) i).add_const _
  have hH_pφ : HasDerivAt (fun p ↦ benchmarkHamiltonian m R θ₀ (Θ t) (Φ t)
        (PΘ t) (Function.update (PΦ t) i p)) (pPhiInit / (m * Real.sin (θs t) ^ 2)) (PΦ t i) :=
    ((hasDerivAt_benchmarkH2_update_pPhi hm (Θ t) (PΦ t) i).const_add _).add_const _
  have hH_θ : HasDerivAt (fun θ_i ↦ benchmarkHamiltonian m R θ₀
        (Function.update (Θ t) i θ_i) (Φ t) (PΘ t) (PΦ t))
      (-(pPhiInit ^ 2 * Real.cos (θs t)) / (m * Real.sin (θs t) ^ 3) +
        2 * deriv (reducedPotential θ₀) (θs t)) (Θ t i) :=
    ((hasDerivAt_benchmarkH2_update_theta hm (Θ t) (PΦ t) i hsin_ne).const_add _).fun_add
      (hasDerivAt_benchmarkH3_update_theta_threeFold hR hθt_mem θ₀ (φs t) i)
  have hH_φ : HasDerivAt (fun φ_i ↦ benchmarkHamiltonian m R θ₀
        (Θ t) (Function.update (Φ t) i φ_i) (PΘ t) (PΦ t)) 0 (Φ t i) :=
    (hasDerivAt_benchmarkH3_update_phi_threeFold hR hθt_mem θ₀ (φs t) i).const_add _
  refine ⟨hθt_mem, hH_pθ.differentiableAt, hH_pφ.differentiableAt, hH_θ.differentiableAt,
    hH_φ.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hH_pθ.deriv]
    exact (hd_colat t).congr_deriv (by
      change _ = m * deriv θs t / m; rw [(hd_colat t).deriv, mul_div_cancel_left₀ _ hm_ne])
  · rw [hH_pφ.deriv]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (fun s ↦ Φ s i) = fun s ↦ φs s + c := by
      fin_cases i
      · exact ⟨0, by ext s; change threeFoldPhi (φs s) 0 = φs s + 0; simp⟩
      · exact ⟨2 * Real.pi / 3, by ext s; change threeFoldPhi (φs s) 1 = _; simp⟩
      · exact ⟨4 * Real.pi / 3, by ext s; change threeFoldPhi (φs s) 2 = _; simp⟩
    rw [hc]; refine ((hd_azim t).add_const c).congr_deriv ?_
    change κ * (L / Real.sin (θs t) ^ 2) = pPhiInit / (m * Real.sin (θs t) ^ 2)
    rw [mul_div_assoc', hκ_L, div_div]
  · rw [hH_θ.deriv, show (fun s ↦ PΘ s i) =
        fun s ↦ m * κ * deriv (colatExact (Real.cos θ₀) E₀ L t₀) (κ * s) by
      ext s; change m * deriv θs s = _
      rw [(hd_colat s).deriv, (hasDerivAt_colatExact hhigh t₀ (κ * s)).deriv]; ring]
    refine (((hasDerivAt_deriv_colatExact hE_gt hrad hhigh t₀ (κ * t)).comp t
      (hκ_lin t)).const_mul (m * κ)).congr_deriv ?_
    have hL2 : κ ^ 2 * L ^ 2 = pPhiInit ^ 2 / m ^ 2 := by rw [← mul_pow, hκ_L, div_pow]
    calc
      m * κ * ((L ^ 2 * Real.cos (θs t) / Real.sin (θs t) ^ 3 -
          (1 / 2 : ℝ) * deriv (reducedPotential θ₀) (θs t)) * κ)
        = m * (κ ^ 2 * L ^ 2) * Real.cos (θs t) / Real.sin (θs t) ^ 3 -
            (1 / 2 : ℝ) * m * κ ^ 2 * deriv (reducedPotential θ₀) (θs t) := by ring
      _ = -(-(pPhiInit ^ 2 * Real.cos (θs t)) / (m * Real.sin (θs t) ^ 3) +
            2 * deriv (reducedPotential θ₀) (θs t)) := by
            rw [hL2, hκ_sq]; field_simp [hm_ne, hsin_ne]; ring
  · rw [hH_φ.deriv, neg_zero]; exact hasDerivAt_const t pPhiInit

/-- Six-petaled closed-trajectory resonance condition (Supplementary Material Section III):
$\int_0^{2\pi / \sqrt{E_0 + 1}} \dot{\varphi}(\tau)\,d\tau = \frac{2\pi}{6}$, ensuring that a
single radial oscillation period advances the azimuth by $\pi / 3$ and closes after $6$ petals. -/
noncomputable def sixFoldClosureCondition (θ₀ E₀ L t₀ : ℝ) : Prop :=
  azimExact (Real.cos θ₀) E₀ L t₀ 0 (2 * Real.pi / Real.sqrt (E₀ + 1)) = 2 * Real.pi / 6

/-- Intended-domain non-vacuity witness: the paper's benchmark equilibrium parameter
$\theta_0 = \pi / 4$ with initial data $\theta_{\mathrm{init}} = \pi / 4$,
$p_{\theta,\mathrm{init}} = 1 / 4$, $p_{\varphi,\mathrm{init}} = 0$, $m = 1$, $R = 1$ satisfies
all hypotheses of `threeBody_is_exact_hamiltonian_solution`. -/
theorem benchmark_quarter_pi_hypothesis_witness :
    (0 : ℝ) < 1 ∧ (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) ∧
      psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) 0)
        (threeBodyReducedAngMom 1 0) <
      psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨zero_lt_one, ⟨by linarith, by linarith⟩, ?_⟩
  have hE : threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) 0 = 1 / 64 := by
    rw [threeBodyReducedEnergy_def, reducedPotential_self]; norm_num
  have hL : threeBodyReducedAngMom 1 0 = 0 := by rw [threeBodyReducedAngMom_def]; norm_num
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hE, hL, psiAmplitude_lt_psiEquilibrium_iff (by norm_num) hcos_pos, hcos_sq]; norm_num

/-- Intended-domain non-vacuity witness with genuine non-zero angular momentum: at
$\theta_0 = \pi / 4$, $\theta_{\mathrm{init}} = \pi / 4$, $p_{\theta,\mathrm{init}} = 1 / 4$,
$p_{\varphi,\mathrm{init}} = 1 / 2$, $m = 1$, $R = 1$, all hypotheses of
`threeBody_is_exact_hamiltonian_solution` hold and $L > 0$. -/
theorem benchmark_quarter_pi_nonzero_angMom_witness :
    (0 : ℝ) < 1 ∧ (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) ∧
      psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2))
        (threeBodyReducedAngMom 1 (1 / 2)) <
      psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2)) ∧
      0 < threeBodyReducedAngMom 1 (1 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hE : threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2) = 9 / 64 := by
    rw [threeBodyReducedEnergy_def, reducedPotential_self, hsin_sq]; norm_num
  have hL : threeBodyReducedAngMom 1 (1 / 2) = 1 / 4 := by
    rw [threeBodyReducedAngMom_def]; norm_num
  refine ⟨zero_lt_one, ⟨by linarith, by linarith⟩, ?_, by rw [hL]; norm_num⟩
  rw [hE, hL, psiAmplitude_lt_psiEquilibrium_iff (by norm_num) hcos_pos, hcos_sq]; norm_num

private lemma quarterPi_energy_eq (p : ℝ) :
    threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p = 1 / 64 + p ^ 2 / 2 := by
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [threeBodyReducedEnergy_def, reducedPotential_self, hsin_sq]; ring

private lemma quarterPi_angMom_eq (p : ℝ) :
    threeBodyReducedAngMom 1 p = p / 2 := by
  rw [threeBodyReducedAngMom_def, Real.sqrt_one, mul_one]

private lemma quarterPi_radicand_pos (p : ℝ) :
    0 < psiRadicand (Real.cos (Real.pi / 4))
      (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
      (threeBodyReducedAngMom 1 p) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ : (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hE_eq : threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p =
      ((1 / 4 : ℝ) / (2 * Real.sqrt 1)) ^ 2 +
        threeBodyReducedAngMom 1 p ^ 2 / Real.sin (Real.pi / 4) ^ 2 +
        reducedPotential (Real.pi / 4) (Real.pi / 4) := by
    rw [threeBodyReducedEnergy_def, threeBodyReducedAngMom_def, Real.sqrt_one]; ring
  obtain ⟨_, h1E, hsum_sq, _⟩ := psiRadicand_nonneg_of_eq (Real.pi / 4) hθ hE_eq
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hterm_pos : 0 < (-Real.sin (Real.pi / 4) * ((1 / 4 : ℝ) / (2 * Real.sqrt 1))) ^ 2 :=
    sq_pos_of_neg (by rw [Real.sqrt_one]; linarith)
  have hmul_pos : 0 < (1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) *
      psiRadicand (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        (threeBodyReducedAngMom 1 p) := by
    rw [hsum_sq]; nlinarith [h1E.le, sq_nonneg (Real.cos (Real.pi / 4) -
      psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p))]
  exact pos_of_mul_pos_right hmul_pos h1E.le

private lemma quarterPi_sub_equatorial {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        (threeBodyReducedAngMom 1 p) <
      psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hE : -1 < threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p := by
    rw [quarterPi_energy_eq]; nlinarith [sq_nonneg p]
  rw [psiAmplitude_lt_psiEquilibrium_iff hE hcos_pos, quarterPi_energy_eq, quarterPi_angMom_eq,
    hcos_sq]
  nlinarith [hp.1, hp.2]

private lemma quarterPi_pole_avoidance (p : ℝ) :
    |psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)| +
      psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        (threeBodyReducedAngMom 1 p) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE : -1 < threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p := by
    rw [quarterPi_energy_eq]; nlinarith [sq_nonneg p]
  have hcos_lt : |Real.cos (Real.pi / 4)| < 1 := by
    rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩), ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hbound : |Real.cos (Real.pi / 4)| ≤
      1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p := by
    rw [quarterPi_energy_eq]; nlinarith [sq_nonneg p]
  exact abs_psiEquilibrium_add_psiAmplitude_lt_one hE (quarterPi_radicand_pos p).le hbound
    (Or.inl hcos_lt)

private lemma continuous_quarterPi_phase :
    Continuous (fun p : ℝ ↦ threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE_cont : Continuous (fun p : ℝ ↦
      threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) := by
    simp only [quarterPi_energy_eq]
    exact continuous_const.add ((continuous_pow 2).div_const 2)
  have hL_cont : Continuous (fun p : ℝ ↦ threeBodyReducedAngMom 1 p) := by
    simp only [quarterPi_angMom_eq]
    exact continuous_id.div_const 2
  have h1E_pos : ∀ p : ℝ,
      0 < 1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p := fun p ↦ by
    rw [quarterPi_energy_eq]; nlinarith [sq_nonneg p]
  have h1E_cont : Continuous (fun p : ℝ ↦
      1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) :=
    continuous_const.add hE_cont
  have hω_cont : Continuous (fun p : ℝ ↦
      Real.sqrt (1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)) :=
    Real.continuous_sqrt.comp h1E_cont
  have hA_cont : Continuous (fun p : ℝ ↦
      psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        (threeBodyReducedAngMom 1 p)) := by
    simp only [psiAmplitude_def, psiRadicand_def]
    refine Real.continuous_sqrt.comp (Continuous.div ?_ h1E_cont (fun p ↦ (h1E_pos p).ne'))
    exact (hE_cont.sub (hL_cont.pow 2)).sub
      ((hE_cont.mul continuous_const).div h1E_cont (fun p ↦ (h1E_pos p).ne'))
  have hY_cont : Continuous (fun p : ℝ ↦
      Real.cos (Real.pi / 4) - psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)) := by
    simp only [psiEquilibrium_def]
    exact continuous_const.sub (continuous_const.div h1E_cont (fun p ↦ (h1E_pos p).ne'))
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_eq : (fun p : ℝ ↦ threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) =
      fun p : ℝ ↦
        (Real.pi - Real.arcsin
          ((Real.cos (Real.pi / 4) - psiEquilibrium (Real.cos (Real.pi / 4))
              (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)) /
            psiAmplitude (Real.cos (Real.pi / 4))
              (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
              (threeBodyReducedAngMom 1 p))) /
          Real.sqrt (1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) := by
    ext p
    rw [threeBodyPhase_def, psiPhase_def]
    dsimp only
    have hX_neg : -Real.sin (Real.pi / 4) * ((1 / 4 : ℝ) / (2 * Real.sqrt 1)) /
        Real.sqrt (1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) < 0 := by
      have hω_pos : 0 < Real.sqrt
          (1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p) :=
        Real.sqrt_pos.mpr (h1E_pos p)
      have hnum_neg : -Real.sin (Real.pi / 4) * ((1 / 4 : ℝ) / (2 * Real.sqrt 1)) < 0 := by
        rw [Real.sqrt_one]; linarith
      exact div_neg_of_neg_of_pos hnum_neg hω_pos
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hX_neg)
  rw [h_eq]
  refine (continuous_const.sub (Real.continuous_arcsin.comp (hY_cont.div hA_cont ?_))).div
    hω_cont (fun p ↦ (Real.sqrt_pos.mpr (h1E_pos p)).ne')
  intro p
  rw [psiAmplitude_def]
  exact (Real.sqrt_pos.mpr (quarterPi_radicand_pos p)).ne'

private lemma continuousOn_quarterPi_azim :
    ContinuousOn (fun p : ℝ ↦
      azimExact (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        (threeBodyReducedAngMom 1 p)
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
        0 (2 * Real.pi / Real.sqrt
          (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p + 1)))
      (Set.Icc (0 : ℝ) (1 / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hE_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1) := by
    simp only [quarterPi_energy_eq]
    exact continuous_const.add (((continuous_subtype_val).pow 2).div_const 2)
  have hL_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      threeBodyReducedAngMom 1 x.1) := by
    simp only [quarterPi_angMom_eq]
    exact continuous_subtype_val.div_const 2
  have ht₀_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1) :=
    continuous_quarterPi_phase.comp continuous_subtype_val
  have h1E_pos : ∀ x : Set.Icc (0 : ℝ) (1 / 2),
      0 < 1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1 := fun x ↦ by
    rw [quarterPi_energy_eq]; nlinarith [sq_nonneg x.1]
  have h1E_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      1 + threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1) :=
    continuous_const.add hE_cont
  have hA_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      psiAmplitude (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1)
        (threeBodyReducedAngMom 1 x.1)) := by
    simp only [psiAmplitude_def, psiRadicand_def]
    refine Real.continuous_sqrt.comp (Continuous.div ?_ h1E_cont (fun x ↦ (h1E_pos x).ne'))
    exact (hE_cont.sub (hL_cont.pow 2)).sub
      ((hE_cont.mul continuous_const).div h1E_cont (fun x ↦ (h1E_pos x).ne'))
  have heq_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      psiEquilibrium (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1)) := by
    simp only [psiEquilibrium_def]
    exact continuous_const.div h1E_cont (fun x ↦ (h1E_pos x).ne')
  have hcolat_cont : Continuous (fun q : Set.Icc (0 : ℝ) (1 / 2) × ℝ ↦
      colatExact (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) q.1.1)
        (threeBodyReducedAngMom 1 q.1.1)
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) q.1.1) q.2) := by
    simp only [colatExact_def, psiShifted_def, psiExact_def]
    refine Real.continuous_arccos.comp ((heq_cont.comp continuous_fst).add
      ((hA_cont.comp continuous_fst).mul (Real.continuous_sin.comp
        ((Real.continuous_sqrt.comp (continuous_const.add (hE_cont.comp continuous_fst))).mul
          (continuous_snd.add (ht₀_cont.comp continuous_fst))))))
  have hsin_ne : ∀ q : Set.Icc (0 : ℝ) (1 / 2) × ℝ,
      Real.sin (colatExact (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) q.1.1)
        (threeBodyReducedAngMom 1 q.1.1)
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) q.1.1) q.2) ^ 2 ≠ 0 := by
    intro q
    have hmem := arccos_psiShifted_mem_Ioo (quarterPi_sub_equatorial q.1.2)
      (quarterPi_pole_avoidance q.1.1)
      (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) q.1.1) q.2
    exact pow_ne_zero 2
      (Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])).ne'
  have hf_cont : Continuous (Function.uncurry fun (x : Set.Icc (0 : ℝ) (1 / 2)) (s : ℝ) ↦
      threeBodyReducedAngMom 1 x.1 /
        Real.sin (colatExact (Real.cos (Real.pi / 4))
          (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1)
          (threeBodyReducedAngMom 1 x.1)
          (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1) s) ^ 2) :=
    (hL_cont.comp continuous_fst).div ((Real.continuous_sin.comp hcolat_cont).pow 2) hsin_ne
  have hs_cont : Continuous (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦
      2 * Real.pi / Real.sqrt
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1 + 1)) := by
    refine continuous_const.div (Real.continuous_sqrt.comp (hE_cont.add continuous_const)) ?_
    intro x
    have hpos : 0 < threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) x.1 + 1 := by
      linarith [h1E_pos x]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hint_cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := MeasureTheory.volume) hf_cont hs_cont
  simp only [azimExact_def, zero_add]
  exact hint_cont

private lemma quarterPi_azim_half_gt :
    2 * Real.pi / 6 <
      azimExact (Real.cos (Real.pi / 4))
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2))
        (threeBodyReducedAngMom 1 (1 / 2))
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2))
        0 (2 * Real.pi / Real.sqrt
          (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2) + 1)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hL : threeBodyReducedAngMom 1 (1 / 2) = 1 / 4 := by
    rw [quarterPi_angMom_eq]; norm_num
  have hE : threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2) = 9 / 64 := by
    rw [quarterPi_energy_eq]; norm_num
  set T : ℝ := 2 * Real.pi / Real.sqrt
    (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2) + 1)
  have hT_eq : T = 2 * Real.pi / Real.sqrt (73 / 64) := by
    dsimp [T]; rw [hE]; norm_num
  have hT_pos : 0 < T := by
    rw [hT_eq]; exact div_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt_lt : Real.sqrt (73 / 64) < 9 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT_gt : 16 * Real.pi / 9 < T := by
    rw [hT_eq]
    have hdiv : 2 * Real.pi / (9 / 8) < 2 * Real.pi / Real.sqrt (73 / 64) :=
      div_lt_div_of_pos_left (by linarith) (Real.sqrt_pos.mpr (by norm_num)) hsqrt_lt
    linarith
  set θs : ℝ → ℝ := colatExact (Real.cos (Real.pi / 4))
    (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2))
    (threeBodyReducedAngMom 1 (1 / 2))
    (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2))
  have hsin_bounds : ∀ s, 0 < Real.sin (θs s) ^ 2 ∧ Real.sin (θs s) ^ 2 ≤ 1 := fun s ↦ by
    have hmem : θs s ∈ Set.Ioo 0 (Real.pi / 2) :=
      arccos_psiShifted_mem_Ioo (quarterPi_sub_equatorial hhp)
        (quarterPi_pole_avoidance (1 / 2))
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) (1 / 2)) s
    have hsin_pos : 0 < Real.sin (θs s) :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])
    exact ⟨sq_pos_of_pos hsin_pos,
      by nlinarith [Real.sin_sq_add_cos_sq (θs s), sq_nonneg (Real.cos (θs s))]⟩
  have hint_cont : Continuous (fun s ↦
      threeBodyReducedAngMom 1 (1 / 2) / Real.sin (θs s) ^ 2) := by
    have hcolat_cont : Continuous θs := Differentiable.continuous fun s ↦
      (hasDerivAt_colatExact (quarterPi_pole_avoidance (1 / 2)) _ s).differentiableAt
    exact continuous_const.div ((Real.continuous_sin.comp hcolat_cont).pow 2)
      (fun s ↦ (hsin_bounds s).1.ne')
  have hmono : ∫ s in (0 : ℝ)..T, (1 / 4 : ℝ) ≤
      ∫ s in (0 : ℝ)..T, threeBodyReducedAngMom 1 (1 / 2) / Real.sin (θs s) ^ 2 := by
    refine intervalIntegral.integral_mono_on hT_pos.le intervalIntegrable_const
      (hint_cont.intervalIntegrable 0 T) (fun s _ ↦ ?_)
    rw [hL]
    have h1 : (1 / 4 : ℝ) / 1 ≤ (1 / 4 : ℝ) / Real.sin (θs s) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (hsin_bounds s).1 (hsin_bounds s).2
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [azimExact_def, zero_add]
  change 2 * Real.pi / 6 < ∫ s in (0 : ℝ)..T, threeBodyReducedAngMom 1 (1 / 2) / Real.sin (θs s) ^ 2
  linarith

/-- Existence of a non-zero azimuthal momentum $p_{\varphi,\mathrm{init}} \in (0, 1 / 2)$ at the
paper's benchmark parameters $\theta_0 = \theta_{\mathrm{init}} = \pi / 4$,
$p_{\theta,\mathrm{init}} = 1 / 4$, $m = 1$ that satisfies both sub-equatorial northern-hemisphere
confinement (`psiAmplitude < psiEquilibrium`) and the six-petaled closure condition
`sixFoldClosureCondition`. -/
theorem exists_pPhi_sixFoldClosure_quarter_pi :
    ∃ pPhiInit ∈ Set.Ioo (0 : ℝ) (1 / 2),
      psiAmplitude (Real.cos (Real.pi / 4))
          (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) pPhiInit)
          (threeBodyReducedAngMom 1 pPhiInit) <
        psiEquilibrium (Real.cos (Real.pi / 4))
          (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) pPhiInit) ∧
      sixFoldClosureCondition (Real.pi / 4)
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) pPhiInit)
        (threeBodyReducedAngMom 1 pPhiInit)
        (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) pPhiInit) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set f : ℝ → ℝ := fun p ↦
    azimExact (Real.cos (Real.pi / 4))
      (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
      (threeBodyReducedAngMom 1 p)
      (threeBodyPhase 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p)
      0 (2 * Real.pi / Real.sqrt
        (threeBodyReducedEnergy 1 (Real.pi / 4) (Real.pi / 4) (1 / 4) p + 1))
  have hf0 : f 0 = 0 := by
    dsimp [f]
    have hL0 : threeBodyReducedAngMom 1 0 = 0 := by rw [quarterPi_angMom_eq]; norm_num
    simp [azimExact_def, hL0]
  have hf0_lt : f 0 < 2 * Real.pi / 6 := by rw [hf0]; linarith
  have hfhalf_gt : 2 * Real.pi / 6 < f (1 / 2) := quarterPi_azim_half_gt
  obtain ⟨p, hp_mem, hfp⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    continuousOn_quarterPi_azim ⟨hf0_lt.le, hfhalf_gt.le⟩
  have hp_ne_zero : p ≠ 0 := fun h ↦ by subst h; linarith
  have hp_ne_half : p ≠ 1 / 2 := fun h ↦ by subst h; linarith
  refine ⟨p, ⟨lt_of_le_of_ne hp_mem.1 hp_ne_zero.symm, lt_of_le_of_ne hp_mem.2 hp_ne_half⟩,
    quarterPi_sub_equatorial hp_mem, hfp⟩

end Papers.arxiv_2104_10908
