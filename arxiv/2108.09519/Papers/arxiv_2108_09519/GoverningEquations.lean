module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, Jeffrey W. Banks, William D.
   Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman,
   "High-order accurate schemes for Maxwell's equations with nonlinear active media and material
   interfaces", arXiv:2108.09519, https://arxiv.org/abs/2108.09519, DOI:
   https://doi.org/10.1016/j.jcp.2022.111051. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Governing Maxwell–MLA Equations, Four-Level Active Media, and Soliton Reduction

Formalization of the nonlinear Maxwell–multi-level atomic (Maxwell–MLA) PDE–ODE system
(`arXiv:2108.09519v1`, Section 2), the four-level active gain medium rate equations,
the benchmark material parameter sets (Appendix D), and the two-level soliton
reduction and asymptotic profile (Section 4.3).

## Main declarations

* `Papers.arxiv_2108_09519.Euclid3`, `Papers.arxiv_2108_09519.curlReal`: three-dimensional
  Euclidean space $\mathbb{R}^3$ and the classical 3D curl operator $\nabla \times \mathbf{u}$.
* `Papers.arxiv_2108_09519.MaxwellMLAParams`: physical constants $(\varepsilon_0, \mu_0, c)$
  and medium coupling tensors $(b_1, b_0, a, \alpha, \beta)$ for an $\mathcal{N}_n$-level,
  $\mathcal{N}_p$-polarization active medium.
* `Papers.arxiv_2108_09519.IsMaxwellMLASolution`: classical pointwise solution predicate for
  the second-order Maxwell–MLA PDE–ODE system on $\Omega \times I \subseteq \mathbb{R}^3 \times
  \mathbb{R}$.
* `Papers.arxiv_2108_09519.maxwellMLA_totalPopulation_deriv_zero`: conservation of total
  atomic population $\partial_t \sum_\ell N_\ell = 0$ when $\alpha$ and $\beta$ have zero column
  sums.
* `Papers.arxiv_2108_09519.FourLevelActiveParams`,
  `Papers.arxiv_2108_09519.FourLevelActiveParams.toMaxwellMLAParams`: exact $4 \times 4$,
  $4 \times 2$, and $2 \times 4$ matrices for a four-level lasing medium and proof of population
  conservation.
* `Papers.arxiv_2108_09519.mlaMat2Params`, `Papers.arxiv_2108_09519.mlaMat3Params`,
  `Papers.arxiv_2108_09519.mlaMat4levelsParams`: material parameter definitions from Appendix D.
* `Papers.arxiv_2108_09519.IsTwoLevelSolitonSystem`,
  `Papers.arxiv_2108_09519.twoLevelSoliton_iff_maxwellMLA`,
  `Papers.arxiv_2108_09519.solitonE`, `Papers.arxiv_2108_09519.solitonP`,
  `Papers.arxiv_2108_09519.solitonD`: two-level soliton system reduction and asymptotic ansatz.

## Source correspondence

* Section 2 (`tex/eqns.tex`, Equations (2.1a)–(2.1c), four-level matrices lines 51–98)
* Appendix D (`tex/materialDefinitions.tex`, `mlaMat2`, `mlaMat3`, `mlaMat4levels`)
* Section 4.3 (`tex/soliton.tex`, two-level soliton system and asymptotic profiles)
-/

public section

namespace Papers.arxiv_2108_09519

open InnerProductSpace Laplacian

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Classical three-dimensional curl $\nabla \times \mathbf{u}$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def curlReal (u : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2
    ![(fderiv ℝ u x (EuclideanSpace.single 1 1)) 2 -
        (fderiv ℝ u x (EuclideanSpace.single 2 1)) 1,
      (fderiv ℝ u x (EuclideanSpace.single 2 1)) 0 -
        (fderiv ℝ u x (EuclideanSpace.single 0 1)) 2,
      (fderiv ℝ u x (EuclideanSpace.single 0 1)) 1 -
        (fderiv ℝ u x (EuclideanSpace.single 1 1)) 0]

@[simp]
lemma curlReal_apply_zero (u : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal u x 0 = (fderiv ℝ u x (EuclideanSpace.single 1 1)) 2 -
      (fderiv ℝ u x (EuclideanSpace.single 2 1)) 1 := rfl

@[simp]
lemma curlReal_apply_one (u : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal u x 1 = (fderiv ℝ u x (EuclideanSpace.single 2 1)) 0 -
      (fderiv ℝ u x (EuclideanSpace.single 0 1)) 2 := rfl

@[simp]
lemma curlReal_apply_two (u : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal u x 2 = (fderiv ℝ u x (EuclideanSpace.single 0 1)) 1 -
      (fderiv ℝ u x (EuclideanSpace.single 1 1)) 0 := rfl

@[simp]
lemma curlReal_const (c x : Euclid3) :
    curlReal (fun _ : Euclid3 ↦ c) x = 0 := by
  have h : fderiv ℝ (fun _ : Euclid3 ↦ c) x = 0 := (hasFDerivAt_const c x).fderiv
  ext j
  fin_cases j <;> simp [h]

/-- Parameters of a general nonlinear Maxwell–multi-level atomic (Maxwell–MLA) medium with
`Np` polarization vectors and `Nn` atomic energy levels (`tex/eqns.tex`, `\label{eqn:mbe}`). -/
@[ext]
structure MaxwellMLAParams (Np Nn : ℕ) where
  /-- Vacuum permittivity $\varepsilon_0 > 0$. -/
  eps0 : ℝ
  /-- Vacuum permeability $\mu_0 > 0$. -/
  mu0 : ℝ
  /-- Vacuum speed of light $c > 0$. -/
  c : ℝ
  /-- Linear damping coefficients $b_{1,m}$ in the polarization ODEs. -/
  b1 : Fin Np → ℝ
  /-- Restoring frequency coefficients $b_{0,m}$ in the polarization ODEs. -/
  b0 : Fin Np → ℝ
  /-- Coupling matrix $a_{m,\ell}$ from population densities to polarizations. -/
  a : Matrix (Fin Np) (Fin Nn) ℝ
  /-- Linear population relaxation matrix $\alpha_{\ell,\hat{\ell}}$. -/
  alpha : Matrix (Fin Nn) (Fin Nn) ℝ
  /-- Nonlinear stimulated emission/absorption coupling matrix $\beta_{\ell,m}$. -/
  beta : Matrix (Fin Nn) (Fin Np) ℝ
  /-- Positivity of vacuum permittivity. -/
  eps0_pos : 0 < eps0
  /-- Positivity of vacuum permeability. -/
  mu0_pos : 0 < mu0
  /-- Positivity of the speed of light. -/
  c_pos : 0 < c
  /-- Dispersion relation $c^2 \varepsilon_0 \mu_0 = 1$, equivalent to
  $c = 1/\sqrt{\varepsilon_0\mu_0}$. -/
  c_sq_eq : c ^ 2 * eps0 * mu0 = 1

/-- Total electric polarization vector $\mathbf{P}(\mathbf{x}, t) = \sum_{m=1}^{\mathcal{N}_p}
\mathbf{P}_m(\mathbf{x}, t)$ (`tex/eqns.tex`, `\label{eqn:nonlin_e}`). -/
@[expose] def totalPolarization {Np : ℕ} (P : Fin Np → Euclid3 → ℝ → Euclid3)
    (x : Euclid3) (t : ℝ) : Euclid3 :=
  ∑ m : Fin Np, P m x t

lemma totalPolarization_def {Np : ℕ} (P : Fin Np → Euclid3 → ℝ → Euclid3)
    (x : Euclid3) (t : ℝ) :
    totalPolarization P x t = ∑ m : Fin Np, P m x t := rfl

@[simp]
lemma totalPolarization_zero {Np : ℕ} (x : Euclid3) (t : ℝ) :
    totalPolarization (fun (_ : Fin Np) (_ : Euclid3) (_ : ℝ) ↦ (0 : Euclid3)) x t = 0 := by
  simp [totalPolarization]

/-- Classical pointwise solution predicate for the second-order Maxwell–MLA system
`\eqref{eqn:nonlin_e}`–`\eqref{eqn:nonlin_n}` on $\Omega \times I \subseteq \mathbb{R}^3 \times
\mathbb{R}$, carrying explicit time derivatives $(\partial_t \mathbf{E}, \partial_t^2 \mathbf{E},
\partial_t \mathbf{P}_m, \partial_t^2 \mathbf{P}_m, \partial_t N_\ell)$ witnessed via
`HasDerivAt`. -/
structure IsMaxwellMLASolution {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn)
    (Ω : Set Euclid3) (I : Set ℝ)
    (E dE ddE : Euclid3 → ℝ → Euclid3)
    (P dP ddP : Fin Np → Euclid3 → ℝ → Euclid3)
    (N dN : Fin Nn → Euclid3 → ℝ → ℝ) : Prop where
  /-- First time derivative of $\mathbf{E}$. -/
  hasDerivAt_E : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (E x) (dE x t) t
  /-- Second time derivative of $\mathbf{E}$. -/
  hasDerivAt_dE : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (dE x) (ddE x t) t
  /-- First time derivative of each polarization $\mathbf{P}_m$. -/
  hasDerivAt_P : ∀ m : Fin Np, ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (P m x) (dP m x t) t
  /-- Second time derivative of each polarization $\mathbf{P}_m$. -/
  hasDerivAt_dP : ∀ m : Fin Np, ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (dP m x) (ddP m x t) t
  /-- First time derivative of each atomic level population $N_\ell$. -/
  hasDerivAt_N : ∀ ℓ : Fin Nn, ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (N ℓ x) (dN ℓ x t) t
  /-- Second-order Maxwell wave equation `\eqref{eqn:nonlin_e}`. -/
  maxwell_eq : ∀ x ∈ Ω, ∀ t ∈ I,
    ddE x t = p.c ^ 2 • Δ (fun y ↦ E y t) x - p.eps0⁻¹ • ∑ m : Fin Np, ddP m x t
  /-- Polarization oscillator ODE `\eqref{eqn:nonlin_p}`. -/
  polarization_eq : ∀ m : Fin Np, ∀ x ∈ Ω, ∀ t ∈ I,
    ddP m x t + p.b1 m • dP m x t + p.b0 m • P m x t =
      (∑ ℓ : Fin Nn, p.a m ℓ * N ℓ x t) • E x t
  /-- Carrier population rate equation `\eqref{eqn:nonlin_n}`. -/
  population_eq : ∀ ℓ : Fin Nn, ∀ x ∈ Ω, ∀ t ∈ I,
    dN ℓ x t = (∑ k : Fin Nn, p.alpha ℓ k * N k x t) +
      ∑ m : Fin Np, p.beta ℓ m * inner ℝ (E x t) (dP m x t)

/-- If every column of $\alpha$ sums to $0$ and every column of $\beta$ sums to $0$, then the
total atomic carrier population $\sum_\ell N_\ell(\mathbf{x}, t)$ has zero time derivative at
every point $(\mathbf{x}, t) \in \Omega \times I$ (`tex/eqns.tex`, line 30). -/
theorem maxwellMLA_totalPopulation_deriv_zero {Np Nn : ℕ} {p : MaxwellMLAParams Np Nn}
    {Ω : Set Euclid3} {I : Set ℝ}
    {E dE ddE : Euclid3 → ℝ → Euclid3}
    {P dP ddP : Fin Np → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    (hsol : IsMaxwellMLASolution p Ω I E dE ddE P dP ddP N dN)
    (halpha : ∀ k : Fin Nn, ∑ ℓ : Fin Nn, p.alpha ℓ k = 0)
    (hbeta : ∀ m : Fin Np, ∑ ℓ : Fin Nn, p.beta ℓ m = 0)
    {x : Euclid3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ ℓ : Fin Nn, N ℓ x s) 0 t := by
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ ℓ : Fin Nn, N ℓ x s) (∑ ℓ : Fin Nn, dN ℓ x t) t := by
    have h1 : (fun s ↦ ∑ ℓ : Fin Nn, N ℓ x s) = ∑ ℓ : Fin Nn, N ℓ x := by
      ext s
      simp
    rw [h1]
    exact HasDerivAt.sum fun ℓ _ ↦ hsol.hasDerivAt_N ℓ x hx t ht
  have hzero : ∑ ℓ : Fin Nn, dN ℓ x t = 0 := by
    simp_rw [hsol.population_eq _ x hx t ht]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : ∑ k : Fin Nn, ∑ ℓ : Fin Nn, p.alpha ℓ k * N k x t = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_mul, halpha k, zero_mul]
    have h2 : ∑ ℓ : Fin Nn, ∑ m : Fin Np, p.beta ℓ m * inner ℝ (E x t) (dP m x t) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← Finset.sum_mul, hbeta m, zero_mul]
    rw [h1, h2, add_zero]
  rwa [hzero] at hsum_deriv

/-- Physical parameters of the four-level active gain medium depicted in `fig:4-level`
(`tex/eqns.tex`, lines 45–98), with transitions $3 \leftrightarrow 0$ and $2 \leftrightarrow 1$. -/
@[ext]
structure FourLevelActiveParams where
  /-- Vacuum permittivity $\varepsilon_0 > 0$. -/
  eps0 : ℝ
  /-- Vacuum permeability $\mu_0 > 0$. -/
  mu0 : ℝ
  /-- Vacuum speed of light $c > 0$. -/
  c : ℝ
  /-- Reduced Planck constant $\hbar > 0$. -/
  hbar : ℝ
  /-- Transition frequency $\omega_{30} > 0$. -/
  omega30 : ℝ
  /-- Transition frequency $\omega_{21} > 0$. -/
  omega21 : ℝ
  /-- Relaxation time $\tau_{10} > 0$. -/
  tau10 : ℝ
  /-- Relaxation time $\tau_{30} > 0$. -/
  tau30 : ℝ
  /-- Relaxation time $\tau_{21} > 0$. -/
  tau21 : ℝ
  /-- Relaxation time $\tau_{32} > 0$. -/
  tau32 : ℝ
  /-- Polarization damping rate $\gamma_{30} \ge 0$. -/
  gamma30 : ℝ
  /-- Polarization damping rate $\gamma_{21} \ge 0$. -/
  gamma21 : ℝ
  /-- Coupling constant $\kappa_{30} > 0$. -/
  kappa30 : ℝ
  /-- Coupling constant $\kappa_{21} > 0$. -/
  kappa21 : ℝ
  /-- Positivity of $\varepsilon_0$. -/
  eps0_pos : 0 < eps0
  /-- Positivity of $\mu_0$. -/
  mu0_pos : 0 < mu0
  /-- Positivity of $c$. -/
  c_pos : 0 < c
  /-- Dispersion relation $c^2 \varepsilon_0 \mu_0 = 1$. -/
  c_sq_eq : c ^ 2 * eps0 * mu0 = 1
  /-- Positivity of $\hbar$. -/
  hbar_pos : 0 < hbar
  /-- Positivity of $\omega_{30}$. -/
  omega30_pos : 0 < omega30
  /-- Positivity of $\omega_{21}$. -/
  omega21_pos : 0 < omega21
  /-- Positivity of $\tau_{10}$. -/
  tau10_pos : 0 < tau10
  /-- Positivity of $\tau_{30}$. -/
  tau30_pos : 0 < tau30
  /-- Positivity of $\tau_{21}$. -/
  tau21_pos : 0 < tau21
  /-- Positivity of $\tau_{32}$. -/
  tau32_pos : 0 < tau32
  /-- Non-negativity of $\gamma_{30}$. -/
  gamma30_nonneg : 0 ≤ gamma30
  /-- Non-negativity of $\gamma_{21}$. -/
  gamma21_nonneg : 0 ≤ gamma21
  /-- Positivity of $\kappa_{30}$. -/
  kappa30_pos : 0 < kappa30
  /-- Positivity of $\kappa_{21}$. -/
  kappa21_pos : 0 < kappa21

/-- Embedding of a four-level active gain medium into `MaxwellMLAParams 2 4` with
$\mathbf{P}_0 = \mathbf{P}_{30}$ and $\mathbf{P}_1 = \mathbf{P}_{21}$ (`tex/eqns.tex`,
lines 59–98). -/
@[expose] noncomputable def FourLevelActiveParams.toMaxwellMLAParams
    (q : FourLevelActiveParams) : MaxwellMLAParams 2 4 where
  eps0 := q.eps0
  mu0 := q.mu0
  c := q.c
  b1 := ![q.gamma30, q.gamma21]
  b0 := ![q.omega30 ^ 2, q.omega21 ^ 2]
  a := Matrix.of
    ![![q.kappa30, 0, 0, -q.kappa30],
      ![0, q.kappa21, -q.kappa21, 0]]
  alpha := Matrix.of
    ![![0, q.tau10⁻¹, 0, q.tau30⁻¹],
      ![0, -q.tau10⁻¹, q.tau21⁻¹, 0],
      ![0, 0, -q.tau21⁻¹, q.tau32⁻¹],
      ![0, 0, 0, -q.tau30⁻¹ - q.tau32⁻¹]]
  beta := Matrix.of
    ![![-(q.hbar * q.omega30)⁻¹, 0],
      ![0, -(q.hbar * q.omega21)⁻¹],
      ![0, (q.hbar * q.omega21)⁻¹],
      ![(q.hbar * q.omega30)⁻¹, 0]]
  eps0_pos := q.eps0_pos
  mu0_pos := q.mu0_pos
  c_pos := q.c_pos
  c_sq_eq := q.c_sq_eq

@[simp] lemma FourLevelActiveParams.toMaxwellMLAParams_eps0 (q : FourLevelActiveParams) :
    q.toMaxwellMLAParams.eps0 = q.eps0 := rfl

@[simp] lemma FourLevelActiveParams.toMaxwellMLAParams_mu0 (q : FourLevelActiveParams) :
    q.toMaxwellMLAParams.mu0 = q.mu0 := rfl

@[simp] lemma FourLevelActiveParams.toMaxwellMLAParams_c (q : FourLevelActiveParams) :
    q.toMaxwellMLAParams.c = q.c := rfl

@[simp] lemma FourLevelActiveParams.toMaxwellMLAParams_b1 (q : FourLevelActiveParams) :
    q.toMaxwellMLAParams.b1 = ![q.gamma30, q.gamma21] := rfl

@[simp] lemma FourLevelActiveParams.toMaxwellMLAParams_b0 (q : FourLevelActiveParams) :
    q.toMaxwellMLAParams.b0 = ![q.omega30 ^ 2, q.omega21 ^ 2] := rfl

/-- Every column of the four-level relaxation matrix $\alpha$ sums to $0$. -/
theorem FourLevelActiveParams.colSum_alpha_zero (q : FourLevelActiveParams) (k : Fin 4) :
    ∑ ℓ : Fin 4, q.toMaxwellMLAParams.alpha ℓ k = 0 := by
  fin_cases k <;> simp [FourLevelActiveParams.toMaxwellMLAParams, Fin.sum_univ_four]

/-- Every column of the four-level field-coupling matrix $\beta$ sums to $0$. -/
theorem FourLevelActiveParams.colSum_beta_zero (q : FourLevelActiveParams) (m : Fin 2) :
    ∑ ℓ : Fin 4, q.toMaxwellMLAParams.beta ℓ m = 0 := by
  fin_cases m <;> simp [FourLevelActiveParams.toMaxwellMLAParams, Fin.sum_univ_four]

/-- Total population conservation $\partial_t(N_0 + N_1 + N_2 + N_3) = 0$ for any solution of
the four-level active medium system. -/
theorem FourLevelActiveParams.totalPopulation_deriv_zero (q : FourLevelActiveParams)
    {Ω : Set Euclid3} {I : Set ℝ}
    {E dE ddE : Euclid3 → ℝ → Euclid3}
    {P dP ddP : Fin 2 → Euclid3 → ℝ → Euclid3}
    {N dN : Fin 4 → Euclid3 → ℝ → ℝ}
    (hsol : IsMaxwellMLASolution q.toMaxwellMLAParams Ω I E dE ddE P dP ddP N dN)
    {x : Euclid3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ ℓ : Fin 4, N ℓ x s) 0 t :=
  maxwellMLA_totalPopulation_deriv_zero hsol q.colSum_alpha_zero q.colSum_beta_zero hx ht

/-- Active material `mlaMat2` (`tex/materialDefinitions.tex`, `\label{sec:mlaMat2}`). -/
noncomputable def mlaMat2Params : MaxwellMLAParams 2 4 where
  eps0 := 1
  mu0 := 1
  c := 1
  b1 := ![0.1, 0.1]
  b0 := ![1, 1]
  a := Matrix.of
    ![![2.3418, 0, 0, 2.3418],
      ![0, 11.666, 11.666, 0]]
  alpha := Matrix.of
    ![![0, 0.0010542, 0, 0.000000012723],
      ![0, -0.0010542, 0.0000014641, 0],
      ![0, 0, -0.0000014641, 0.0012299],
      ![0, 0, 0, -0.0012299]]
  beta := Matrix.of
    ![![-2.3418, 0],
      ![0, -2.4362],
      ![0, 2.4362],
      ![2.3418, 0]]
  eps0_pos := by norm_num
  mu0_pos := by norm_num
  c_pos := by norm_num
  c_sq_eq := by norm_num

/-- Column sums of $\alpha$ for `mlaMat2` (`0` for columns `0, 1, 2`, and `0.000000012723` for
column `3`). -/
theorem mlaMat2_colSum_alpha (k : Fin 4) :
    ∑ ℓ : Fin 4, mlaMat2Params.alpha ℓ k = if k = 3 then 0.000000012723 else 0 := by
  fin_cases k <;> simp [mlaMat2Params, Fin.sum_univ_four]

/-- Column sums of $\beta$ vanish for `mlaMat2`. -/
theorem mlaMat2_colSum_beta_zero (m : Fin 2) :
    ∑ ℓ : Fin 4, mlaMat2Params.beta ℓ m = 0 := by
  fin_cases m <;> simp [mlaMat2Params, Fin.sum_univ_four]

/-- Active material `mlaMat3` (`tex/materialDefinitions.tex`, `\label{sec:mlaMat3}`). -/
noncomputable def mlaMat3Params : MaxwellMLAParams 1 1 where
  eps0 := 2
  mu0 := 1
  c := 1 / Real.sqrt 2
  b1 := ![0]
  b0 := ![1]
  a := Matrix.of ![![10]]
  alpha := Matrix.of ![![0.01]]
  beta := Matrix.of ![![1]]
  eps0_pos := by norm_num
  mu0_pos := by norm_num
  c_pos := by positivity
  c_sq_eq := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (1 / Real.sqrt 2) ^ 2 * 2 * 1 = (1 / (Real.sqrt 2) ^ 2) * 2 := by ring
      _ = (1 / 2) * 2 := by rw [h2]
      _ = 1 := by norm_num

/-- Active material `mlaMat4levels` (`tex/materialDefinitions.tex`, `\label{sec:mlaMat4levels}`). -/
noncomputable def mlaMat4levelsParams : MaxwellMLAParams 2 4 where
  eps0 := 2
  mu0 := 1
  c := 1 / Real.sqrt 2
  b1 := ![64.0180, 152.1820]
  b0 := ![769.2308, 710.8037]
  a := Matrix.of
    ![![2.3418, 0, 0, -2.3418],
      ![0, 11.666, -11.666, 0]]
  alpha := Matrix.of
    ![![0, 0.0010542, 0, 0.000000012723],
      ![0, -0.0010542, 0.0000014641, 0],
      ![0, 0, -0.0000014641, 0.0012299],
      ![0, 0, 0, -0.0012299]]
  beta := Matrix.of
    ![![-1801.421965974931, 0],
      ![0, -1873.997239424281],
      ![0, 1873.997239424281],
      ![1801.421965974931, 0]]
  eps0_pos := by norm_num
  mu0_pos := by norm_num
  c_pos := by positivity
  c_sq_eq := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (1 / Real.sqrt 2) ^ 2 * 2 * 1 = (1 / (Real.sqrt 2) ^ 2) * 2 := by ring
      _ = (1 / 2) * 2 := by rw [h2]
      _ = 1 := by norm_num

/-- Column sums of $\alpha$ for `mlaMat4levels` (`0` for columns `0, 1, 2`, and `0.000000012723`
for column `3`). -/
theorem mlaMat4levels_colSum_alpha (k : Fin 4) :
    ∑ ℓ : Fin 4, mlaMat4levelsParams.alpha ℓ k = if k = 3 then 0.000000012723 else 0 := by
  fin_cases k <;> simp [mlaMat4levelsParams, Fin.sum_univ_four]

/-- Column sums of $\beta$ vanish for `mlaMat4levels`. -/
theorem mlaMat4levels_colSum_beta_zero (m : Fin 2) :
    ∑ ℓ : Fin 4, mlaMat4levelsParams.beta ℓ m = 0 := by
  fin_cases m <;> simp [mlaMat4levelsParams, Fin.sum_univ_four]

/-- Two-level soliton PDE–ODE system (`tex/soliton.tex`, `\label{eqn:oneLevelSoliton}`):
$\mathbf{E}_{tt} - c^2 \Delta \mathbf{E} = -\eta \mathbf{P}_{tt}$,
$\mathbf{P}_{tt} + \mathbf{P} = \hat{\delta}^2 D \mathbf{E}$,
$D_t = -\mathbf{E} \cdot \mathbf{P}_t$. -/
structure IsTwoLevelSolitonSystem (c eta deltaHat : ℝ)
    (Ω : Set Euclid3) (I : Set ℝ)
    (E dE ddE P dP ddP : Euclid3 → ℝ → Euclid3)
    (D dD : Euclid3 → ℝ → ℝ) : Prop where
  /-- First time derivative of $\mathbf{E}$. -/
  hasDerivAt_E : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (E x) (dE x t) t
  /-- Second time derivative of $\mathbf{E}$. -/
  hasDerivAt_dE : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (dE x) (ddE x t) t
  /-- First time derivative of $\mathbf{P}$. -/
  hasDerivAt_P : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (P x) (dP x t) t
  /-- Second time derivative of $\mathbf{P}$. -/
  hasDerivAt_dP : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (dP x) (ddP x t) t
  /-- First time derivative of population inversion $D = N_0 - N_1$. -/
  hasDerivAt_D : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (D x) (dD x t) t
  /-- Wave equation `\eqref{eqn:2levelE}`. -/
  wave_eq : ∀ x ∈ Ω, ∀ t ∈ I,
    ddE x t - c ^ 2 • Δ (fun y ↦ E y t) x = -eta • ddP x t
  /-- Polarization ODE `\eqref{eqn:2levelP}`. -/
  pol_eq : ∀ x ∈ Ω, ∀ t ∈ I,
    ddP x t + P x t = (deltaHat ^ 2 * D x t) • E x t
  /-- Inversion ODE `\eqref{eqn:2levelD}`. -/
  inv_eq : ∀ x ∈ Ω, ∀ t ∈ I,
    dD x t = -inner ℝ (E x t) (dP x t)

/-- Parameter embedding of the two-level soliton system (`\eqref{eqn:oneLevelSoliton}`) into
`MaxwellMLAParams 1 1` (`tex/soliton.tex`, line 25). -/
noncomputable def twoLevelSolitonParams {c eta : ℝ} (hc : 0 < c) (heta : 0 < eta)
    (deltaHat : ℝ) : MaxwellMLAParams 1 1 where
  eps0 := eta⁻¹
  mu0 := (c ^ 2 * eta⁻¹)⁻¹
  c := c
  b1 := ![0]
  b0 := ![1]
  a := Matrix.of ![![deltaHat ^ 2]]
  alpha := Matrix.of ![![0]]
  beta := Matrix.of ![![-1]]
  eps0_pos := inv_pos.mpr heta
  mu0_pos := inv_pos.mpr (mul_pos (sq_pos_of_pos hc) (inv_pos.mpr heta))
  c_pos := hc
  c_sq_eq := by
    have hc2 : c ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc)
    have he : eta⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt heta)
    field_simp [hc2, he]

/-- Exact equivalence between the two-level soliton system `\eqref{eqn:oneLevelSoliton}` and the
1-polarization, 1-level Maxwell–MLA system (`tex/soliton.tex`, line 25). -/
theorem twoLevelSoliton_iff_maxwellMLA {c eta deltaHat : ℝ} (hc : 0 < c) (heta : 0 < eta)
    {Ω : Set Euclid3} {I : Set ℝ}
    {E dE ddE P dP ddP : Euclid3 → ℝ → Euclid3} {D dD : Euclid3 → ℝ → ℝ} :
    IsTwoLevelSolitonSystem c eta deltaHat Ω I E dE ddE P dP ddP D dD ↔
      IsMaxwellMLASolution (twoLevelSolitonParams hc heta deltaHat) Ω I E dE ddE
        (fun _ ↦ P) (fun _ ↦ dP) (fun _ ↦ ddP) (fun _ ↦ D) (fun _ ↦ dD) := by
  constructor
  · intro h
    refine
      { hasDerivAt_E := h.hasDerivAt_E
        hasDerivAt_dE := h.hasDerivAt_dE
        hasDerivAt_P := fun _ ↦ h.hasDerivAt_P
        hasDerivAt_dP := fun _ ↦ h.hasDerivAt_dP
        hasDerivAt_N := fun _ ↦ h.hasDerivAt_D
        maxwell_eq := fun x hx t ht ↦ ?_
        polarization_eq := fun m x hx t ht ↦ ?_
        population_eq := fun ℓ x hx t ht ↦ ?_ }
    · have hw := h.wave_eq x hx t ht
      simp only [twoLevelSolitonParams, inv_inv, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [sub_eq_iff_eq_add.mp hw]
      abel_nf
      module
    · fin_cases m
      have hp := h.pol_eq x hx t ht
      simpa [twoLevelSolitonParams] using hp
    · fin_cases ℓ
      have hi := h.inv_eq x hx t ht
      simpa [twoLevelSolitonParams] using hi
  · intro h
    refine
      { hasDerivAt_E := h.hasDerivAt_E
        hasDerivAt_dE := h.hasDerivAt_dE
        hasDerivAt_P := h.hasDerivAt_P 0
        hasDerivAt_dP := h.hasDerivAt_dP 0
        hasDerivAt_D := h.hasDerivAt_N 0
        wave_eq := fun x hx t ht ↦ ?_
        pol_eq := fun x hx t ht ↦ ?_
        inv_eq := fun x hx t ht ↦ ?_ }
    · have hm := h.maxwell_eq x hx t ht
      simp only [twoLevelSolitonParams, inv_inv, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hm
      rw [hm]
      abel_nf
      module
    · have hp := h.polarization_eq 0 x hx t ht
      simpa [twoLevelSolitonParams] using hp
    · have hn := h.population_eq 0 x hx t ht
      simpa [twoLevelSolitonParams] using hn

/-- Hyperbolic secant $\mathrm{sech}(x) = (\cosh x)^{-1}$. -/
noncomputable def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

@[simp]
lemma sech_zero : sech 0 = 1 := by
  simp [sech]

/-- Asymptotic 1D soliton electric-field profile `\eqref{eqn:asymE1d}` (`tex/soliton.tex`, line 40):
$E(x,t) = 2\sqrt{\frac{\eta U}{1-U}}\,\mathrm{sech}(\hat{\delta}(x - x_0 - Ut))\sin(x - t)$. -/
noncomputable def solitonE (eta U deltaHat x0 x t : ℝ) : ℝ :=
  2 * Real.sqrt (eta * U / (1 - U)) * sech (deltaHat * (x - x0 - U * t)) * Real.sin (x - t)

/-- Asymptotic 1D soliton polarization profile `\eqref{eqn:asymP1d}` (`tex/soliton.tex`, line 41):
$P(x,t) = 2\hat{\delta}\,\mathrm{tanh}(\hat{\delta}(x - x_0 - Ut))\,
\mathrm{sech}(\hat{\delta}(x - x_0 - Ut))\cos(x - t)$. -/
noncomputable def solitonP (deltaHat x0 x t : ℝ) : ℝ :=
  2 * deltaHat * Real.tanh (deltaHat * (x - x0 - t / 2)) *
    sech (deltaHat * (x - x0 - t / 2)) * Real.cos (x - t)

/-- General-speed asymptotic 1D soliton polarization profile `\eqref{eqn:asymP1d}` for arbitrary
velocity $U$. -/
noncomputable def solitonPWithSpeed (U deltaHat x0 x t : ℝ) : ℝ :=
  2 * deltaHat * Real.tanh (deltaHat * (x - x0 - U * t)) *
    sech (deltaHat * (x - x0 - U * t)) * Real.cos (x - t)

/-- Asymptotic 1D soliton population inversion profile `\eqref{eqn:asymD1d}` (`tex/soliton.tex`,
line 42): $D(x,t) = 1 - 2\,\mathrm{sech}^2(\hat{\delta}(x - x_0 - Ut))$. -/
noncomputable def solitonD (U deltaHat x0 x t : ℝ) : ℝ :=
  1 - 2 * (sech (deltaHat * (x - x0 - U * t))) ^ 2

@[simp]
lemma solitonP_eq_solitonPWithSpeed (deltaHat x0 x t : ℝ) :
    solitonP deltaHat x0 x t = solitonPWithSpeed (1 / 2) deltaHat x0 x t := by
  simp [solitonP, solitonPWithSpeed, div_eq_inv_mul, mul_comm]

/-- At the pulse center $x = x_0$ and initial time $t = 0$, the asymptotic population inversion
attains complete inversion $D(x_0, 0) = -1$. -/
@[simp]
theorem solitonD_center (U deltaHat x0 : ℝ) :
    solitonD U deltaHat x0 x0 0 = -1 := by
  simp [solitonD]
  norm_num

/-- At the pulse center $x = x_0$ and initial time $t = 0$, the asymptotic polarization vanishes:
$P(x_0, 0) = 0$. -/
@[simp]
theorem solitonPWithSpeed_center (U deltaHat x0 : ℝ) :
    solitonPWithSpeed U deltaHat x0 x0 0 = 0 := by
  simp [solitonPWithSpeed, Real.tanh_zero]

end Papers.arxiv_2108_09519
