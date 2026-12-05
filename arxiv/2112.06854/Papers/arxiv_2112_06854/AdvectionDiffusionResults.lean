module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Shafaet Islam, Qiqi Wang,
   "Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations",
   arXiv:2112.06854v1, https://arxiv.org/abs/2112.06854. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.AdvectionDiffusion
public import Papers.arxiv_2112_06854.EllipseOptimization

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Steady Advection-Diffusion Discretizations and Spectral Conditioning (`sec4-results.tex`)

Formalization of Section 4 (*Results*) of Mohammad Shafaet Islam and Qiqi Wang,
*"Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations"*
(`arXiv:2112.06854v1`), proved under standard Lean axioms.

## Main declarations

- `advDiffForcing1D`, `centralDiffSecond1D`, `upwindDiffFirst1D`, `advDiffStencil1D`,
  `centralDiffSecond2DX`, `centralDiffSecond2DY`, `upwindDiffFirst2DX`, `upwindDiffFirst2DY`,
  `advDiffStencil2D`: 1D/2D finite-difference stencils and forcing profile.
- `advDiffStencil1D_nonneg_eq`, `advDiff1D_entries_nonneg`, `advDiff1D_mulVec_eq_stencil`,
  `advDiffStencil2D_nonneg_eq`, `advDiff2D_entries_nonneg`, `advDiff2D_mulVec_eq_stencil`,
  `isSymm_advDiff1D_zero`, `isSymm_advDiff2D_zero`, `advDiff1D_skewSymm_gap`,
  `not_isSymm_advDiff1D`, `advDiff1D_skewSymm_gap_strictMonoOn`: 1D/2D stencil-matrix match across
  all advection signs and boundary rows, Poisson symmetry, and $|a| / h$ skew-symmetry gap.
- `srjChebyshevSchedule`, `tendsto_srj_advDiff1D`, `tendsto_srj_advDiff2D`,
  `tendsto_table4_advDiff1D`, `tendsto_table4_advDiff1D_sinForcing`, `tendsto_table4_advDiff2D`:
  global exact-arithmetic convergence and Euclidean residual decay below arbitrary $\varepsilon > 0$
  both for closed-form Manteuffel–Chebyshev schedules and for all five tabulated Table 4 schedules.
- `advDiff1D_N128_spectrum_real_lt_one`, `advDiff2D_N256_spectrum_real_lt_one`,
  `spectralRadius_srj_advDiff1D_lt_one`, `advDiff1D_N128_c0_cOneTenth_spectralRadius_lt_one`,
  `advDiff1D_N128_table4_spectralRadius_lt_one`, `advDiff1D_symWeight_ratio_eq_pow`,
  `advDiff1D_symWeight_ratio_strictMonoOn`, `advDiff1D_N128_symWeight_ratio_gt`,
  `advDiffJacobiToeplitzSymbol`, `jacobiMatrix_advDiff1D_mulVec_fourier`,
  `advDiffJacobiToeplitzSymbol_eq_cos_sub_sin`, `advDiffJacobiToeplitzSymbol_mem_ellipseBoundary`,
  `advDiffJacobiToeplitzMinor_strictMonoOn`, `srjTable4M5_toeplitzSymbol_ordering_a250`: exact real
  spectrum vs. $(1 + P)^n$ symmetrization conditioning, Toeplitz symbol ellipse, and Table 4 scheme
  ordering.

## Source correspondence

- `sec4-results.tex`:
  - `\label{eqn:1d-advection-diffusion}`, lines 7–43: 1D stencils, matrix match, and skew-symmetry.
  - `\label{eqn:2d-advection-diffusion}`, `\label{eqn:2D-bc-dirichlet}`,
    `\label{eqn:2D-bc-neumann}`, `\label{fig:2D-square-domain}`, lines 118–175: 2D stencils/entries.
  - `\label{fig:convergence_of_advection_diffusion}`,
    `\label{fig:convergence_of_advection_diffusion_2D}`, lines 53–97, 175–205: 1D/2D convergence.
  - `\label{fig:eigenvalue_spectrum_BJ}`, `\label{fig:spectral_radius_vs_advection}`, lines 44,
    99–114, 207–210: exact real spectrum, symmetrization conditioning, and Toeplitz symbol ellipse.

-/

public section

namespace Papers.arxiv_2112_06854

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### 1. 1D and 2D Steady Advection-Diffusion Stencils and Matrix Properties -/

section StencilsAndSymmetry

/-- Sinusoidal forcing function $f(x) = \sin(2\pi x)$ on $[0, 1]$. -/
noncomputable def advDiffForcing1D (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

@[simp, grind =] theorem advDiffForcing1D_def (x : ℝ) :
    advDiffForcing1D x = Real.sin (2 * Real.pi * x) := by rfl

/-- Second-order central finite-difference quotient $(u(x + h) - 2 u(x) + u(x - h)) / h^2$. -/
noncomputable def centralDiffSecond1D (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (u (x + h) - 2 * u x + u (x - h)) / h ^ 2

@[simp, grind =] theorem centralDiffSecond1D_def (u : ℝ → ℝ) (h x : ℝ) :
    centralDiffSecond1D u h x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := by rfl

/-- Signed first-order upwind difference quotient on a uniform 1D mesh of spacing `h`. -/
noncomputable def upwindDiffFirst1D (a : ℝ) (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  if 0 ≤ a then (u x - u (x - h)) / h else (u (x + h) - u x) / h

@[simp, grind =] theorem upwindDiffFirst1D_def (a : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    upwindDiffFirst1D a u h x =
      if 0 ≤ a then (u x - u (x - h)) / h else (u (x + h) - u x) / h := by rfl

/-- Combined 1D steady advection-diffusion finite-difference operator. -/
noncomputable def advDiffStencil1D (ν a : ℝ) (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  -ν * centralDiffSecond1D u h x + a * upwindDiffFirst1D a u h x

@[simp, grind =] theorem advDiffStencil1D_def (ν a : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    advDiffStencil1D ν a u h x =
      -ν * centralDiffSecond1D u h x + a * upwindDiffFirst1D a u h x := by rfl

/-- Second-order central difference quotient in the $x$-direction on a 2D Cartesian grid. -/
noncomputable def centralDiffSecond2DX (u : ℝ × ℝ → ℝ) (hx : ℝ) (p : ℝ × ℝ) : ℝ :=
  (u (p.1 + hx, p.2) - 2 * u p + u (p.1 - hx, p.2)) / hx ^ 2

@[simp, grind =] theorem centralDiffSecond2DX_def (u : ℝ × ℝ → ℝ) (hx : ℝ) (p : ℝ × ℝ) :
    centralDiffSecond2DX u hx p =
      (u (p.1 + hx, p.2) - 2 * u p + u (p.1 - hx, p.2)) / hx ^ 2 := by rfl

/-- Second-order central difference quotient in the $y$-direction on a 2D Cartesian grid. -/
noncomputable def centralDiffSecond2DY (u : ℝ × ℝ → ℝ) (hy : ℝ) (p : ℝ × ℝ) : ℝ :=
  (u (p.1, p.2 + hy) - 2 * u p + u (p.1, p.2 - hy)) / hy ^ 2

@[simp, grind =] theorem centralDiffSecond2DY_def (u : ℝ × ℝ → ℝ) (hy : ℝ) (p : ℝ × ℝ) :
    centralDiffSecond2DY u hy p =
      (u (p.1, p.2 + hy) - 2 * u p + u (p.1, p.2 - hy)) / hy ^ 2 := by rfl

/-- Signed first-order upwind difference quotient in the $x$-direction on a 2D grid. -/
noncomputable def upwindDiffFirst2DX (ax : ℝ) (u : ℝ × ℝ → ℝ) (hx : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ ax then (u p - u (p.1 - hx, p.2)) / hx else (u (p.1 + hx, p.2) - u p) / hx

@[simp, grind =] theorem upwindDiffFirst2DX_def (ax : ℝ) (u : ℝ × ℝ → ℝ) (hx : ℝ) (p : ℝ × ℝ) :
    upwindDiffFirst2DX ax u hx p =
      if 0 ≤ ax then (u p - u (p.1 - hx, p.2)) / hx else (u (p.1 + hx, p.2) - u p) / hx := by rfl

/-- Signed first-order upwind difference quotient in the $y$-direction on a 2D grid. -/
noncomputable def upwindDiffFirst2DY (ay : ℝ) (u : ℝ × ℝ → ℝ) (hy : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ ay then (u p - u (p.1, p.2 - hy)) / hy else (u (p.1, p.2 + hy) - u p) / hy

@[simp, grind =] theorem upwindDiffFirst2DY_def (ay : ℝ) (u : ℝ × ℝ → ℝ) (hy : ℝ) (p : ℝ × ℝ) :
    upwindDiffFirst2DY ay u hy p =
      if 0 ≤ ay then (u p - u (p.1, p.2 - hy)) / hy else (u (p.1, p.2 + hy) - u p) / hy := by rfl

/-- Counterexample for the `sec4-results.tex` line 152 denominator typo (`\Delta x` in place of
`\Delta y` on the $a_y < 0$ branch of $\partial u / \partial y$): on $u(x, y) = y$ (`∂_y u = 1`)
with $h_x = 1$, $h_y = 1/2$, and $a_y = -1 < 0$, `upwindDiffFirst2DY` reproduces $1$, whereas
dividing by $h_x$ yields $1/2 \ne 1$. -/
theorem upwindDiffFirst2DY_dx_typo_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.2
    let hx : ℝ := 1
    let hy : ℝ := 1 / 2
    upwindDiffFirst2DY (-1) u hy (0, 0) = 1 ∧
      (u (0, 0 + hy) - u (0, 0)) / hx = 1 / 2 ∧
      (u (0, 0 + hy) - u (0, 0)) / hx ≠ upwindDiffFirst2DY (-1) u hy (0, 0) := by
  norm_num [upwindDiffFirst2DY_def]

/-- Five-point 2D steady advection-diffusion finite-difference operator. -/
noncomputable def advDiffStencil2D (ν ax ay : ℝ) (u : ℝ × ℝ → ℝ) (hx hy : ℝ) (p : ℝ × ℝ) : ℝ :=
  -ν * (centralDiffSecond2DX u hx p + centralDiffSecond2DY u hy p) +
    ax * upwindDiffFirst2DX ax u hx p + ay * upwindDiffFirst2DY ay u hy p

@[simp, grind =] theorem advDiffStencil2D_def (ν ax ay : ℝ) (u : ℝ × ℝ → ℝ) (hx hy : ℝ)
    (p : ℝ × ℝ) :
    advDiffStencil2D ν ax ay u hx hy p =
      -ν * (centralDiffSecond2DX u hx p + centralDiffSecond2DY u hy p) +
        ax * upwindDiffFirst2DX ax u hx p + ay * upwindDiffFirst2DY ay u hy p := by rfl

/-- Three-point nodal coefficient expansion of `advDiffStencil1D` when $a \ge 0$ and $h \ne 0$. -/
theorem advDiffStencil1D_nonneg_eq (ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (u : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (x : ℝ) :
    advDiffStencil1D ν a u h x =
      (-ν / h ^ 2 - a / h) * u (x - h) + (2 * ν / h ^ 2 + a / h) * u x +
        (-ν / h ^ 2) * u (x + h) := by
  simp only [advDiffStencil1D_def, centralDiffSecond1D_def, upwindDiffFirst1D_def, ha, ↓reduceIte]
  field_simp [hh]; ring

/-- Exact tridiagonal stencil coefficients of `Matrix.advDiff1D N ν a h` for $a \ge 0$, including
interior rows and the outflow Neumann boundary row $i + 1 = N$. -/
theorem advDiff1D_entries_nonneg {N : ℕ} (ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    (∀ (i : Fin N) (hi0 : 0 < i.1) (hiN : i.1 + 1 < N),
      advDiff1D N ν a h i ⟨i.1 - 1, by omega⟩ = -ν / h ^ 2 - a / h ∧
        advDiff1D N ν a h i i = 2 * ν / h ^ 2 + a / h ∧
        advDiff1D N ν a h i ⟨i.1 + 1, hiN⟩ = -ν / h ^ 2) ∧
    ∀ (i : Fin N), i.1 + 1 = N → advDiff1D N ν a h i i = ν / h ^ 2 + a / h := by
  refine ⟨fun i hi0 hiN ↦ ⟨?_, ?_, ?_⟩, fun i hiN ↦ ?_⟩
  · have hne : i.1 ≠ i.1 - 1 := by omega
    rw [advDiff1D_apply]; dsimp only
    simp only [hne, ha, ↓reduceIte, abs_of_nonneg ha]
    split_ifs <;> first | omega | ring
  · rw [advDiff1D_apply]; simp only [hiN.ne, ↓reduceIte, abs_of_nonneg ha]; ring
  · have hne : i.1 ≠ i.1 + 1 := by omega
    rw [advDiff1D_apply]; simp only [hne, show ¬ (i.1 = i.1 + 1 + 1) by omega, ha, ↓reduceIte]; ring
  · rw [advDiff1D_apply]; simp only [hiN, ha, ↓reduceIte, abs_of_nonneg ha]

/-- Exact operator-to-stencil correspondence for `Matrix.advDiff1D` on $x_k = (k + 1) h$: for
every real advection speed $a \in \mathbb{R}$, $h \ne 0$, homogeneous Dirichlet left boundary
$u(0) = 0$, and homogeneous Neumann right ghost-point reflection $u((N + 1) h) = u(N h)$,
`advDiff1D N ν a h *ᵥ v` evaluates `advDiffStencil1D` at every grid point. -/
theorem advDiff1D_mulVec_eq_stencil {N : ℕ} (ν a : ℝ) {h : ℝ} (hh : h ≠ 0)
    {u : ℝ → ℝ} (hDir : u 0 = 0) (hNeu : u (((N + 1 : ℕ) : ℝ) * h) = u ((N : ℝ) * h))
    (i : Fin N) :
    (advDiff1D N ν a h *ᵥ fun k : Fin N ↦ u (((k.1 + 1 : ℕ) : ℝ) * h)) i =
      advDiffStencil1D ν a u h (((i.1 + 1 : ℕ) : ℝ) * h) := by
  let v : Fin N → ℝ := fun k ↦ u (((k.1 + 1 : ℕ) : ℝ) * h)
  let x : ℝ := ((i.1 + 1 : ℕ) : ℝ) * h
  let cSub : ℝ := if 0 ≤ a then -ν / h ^ 2 - a / h else -ν / h ^ 2
  let cInt : ℝ := if 0 ≤ a then 2 * ν / h ^ 2 + a / h else 2 * ν / h ^ 2 - a / h
  let cSup : ℝ := if 0 ≤ a then -ν / h ^ 2 else -ν / h ^ 2 + a / h
  have hxp : x + h = ((i.1 + 2 : ℕ) : ℝ) * h := by dsimp [x]; push_cast; ring
  have hxm : x - h = (i.1 : ℝ) * h := by dsimp [x]; push_cast; ring
  have hsten : advDiffStencil1D ν a u h x =
      cSub * u (x - h) + cInt * u x + cSup * u (x + h) := by
    dsimp only [cSub, cInt, cSup]
    by_cases ha : 0 ≤ a <;>
      simp only [advDiffStencil1D_def, centralDiffSecond1D_def, upwindDiffFirst1D_def, ha,
        ↓reduceIte] <;>
      field_simp [hh] <;> ring
  change (∑ j : Fin N, advDiff1D N ν a h i j * v j) = advDiffStencil1D ν a u h x
  rw [hsten, hxp, hxm]
  have hterm : ∀ j : Fin N, advDiff1D N ν a h i j * v j =
      (if j = i then advDiff1D N ν a h i i * v i else 0) +
      (if i.1 = j.1 + 1 then cSub * v j else 0) +
      (if i.1 + 1 = j.1 then cSup * v j else 0) := fun j ↦ by
    by_cases hij : j = i
    · subst hij
      have h1 : ¬ (j.1 = j.1 + 1) := by omega
      have h2 : ¬ (j.1 + 1 = j.1) := by omega
      simp only [↓reduceIte, h1, h2, add_zero]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_iff.mpr (Ne.symm hij)
      rw [advDiff1D_apply]; simp only [hij, hne, ↓reduceIte, zero_add]
      by_cases h1 : i.1 = j.1 + 1
      · have h2 : ¬ (j.1 + 1 + 1 = j.1) := by omega
        dsimp only [cSub]
        by_cases ha : 0 ≤ a
        · simp only [h1, h2, ha, ↓reduceIte, abs_of_nonneg ha, add_zero]; ring
        · simp only [h1, h2, ha, ↓reduceIte, add_zero]; ring
      · by_cases h2 : i.1 + 1 = j.1
        · dsimp only [cSup]
          by_cases ha : 0 ≤ a
          · simp only [h1, h2, ha, ↓reduceIte, zero_add]; ring
          · simp only [h1, h2, ha, ↓reduceIte, abs_of_neg (not_le.mp ha), zero_add]; ring
        · simp [h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_diag : (∑ j : Fin N, if j = i then advDiff1D N ν a h i i * v i else 0) =
      advDiff1D N ν a h i i * v i := by simp
  have hsum_sub : (∑ j : Fin N, if i.1 = j.1 + 1 then cSub * v j else 0) =
      cSub * u ((i.1 : ℝ) * h) := by
    by_cases hi0 : i.1 = 0
    · rw [hi0, Nat.cast_zero, zero_mul, hDir, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
      have hiff : ∀ j : Fin N, (i.1 = j.1 + 1) ↔ j = j₀ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp [j₀]; omega), fun h ↦ by subst h; dsimp [j₀]; omega⟩
      simp_rw [hiff]; rw [Finset.sum_ite_eq' Finset.univ j₀]
      simp only [Finset.mem_univ, ↓reduceIte, v, j₀]; rw [show i.1 - 1 + 1 = i.1 by omega]
  have hsum_sup : (∑ j : Fin N, if i.1 + 1 = j.1 then cSup * v j else 0) =
      if i.1 + 1 = N then 0 else cSup * u (((i.1 + 2 : ℕ) : ℝ) * h) := by
    by_cases hiN : i.1 + 1 = N
    · simp only [hiN, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · simp only [hiN, ↓reduceIte]
      let j₁ : Fin N := ⟨i.1 + 1, by omega⟩
      have hiff : ∀ j : Fin N, (i.1 + 1 = j.1) ↔ j = j₁ := fun j ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp_rw [hiff]; rw [Finset.sum_ite_eq' Finset.univ j₁]
      simp only [Finset.mem_univ, ↓reduceIte, v, j₁]
  rw [hsum_diag, hsum_sub, hsum_sup]
  by_cases hiN : i.1 + 1 = N
  · have hdiagN : advDiff1D N ν a h i i = cInt + cSup := by
      rw [advDiff1D_apply]; dsimp only [cInt, cSup]
      by_cases ha : 0 ≤ a
      · simp only [hiN, ha, ↓reduceIte, abs_of_nonneg ha]; ring
      · simp only [hiN, ha, ↓reduceIte]; ring
    have hvi : v i = u ((N : ℝ) * h) := by dsimp [v]; rw [hiN]
    have hu2 : u (((i.1 + 2 : ℕ) : ℝ) * h) = u ((N : ℝ) * h) := by
      rw [show i.1 + 2 = N + 1 by omega, hNeu]
    simp only [x, hiN, ↓reduceIte, hdiagN, hvi, hu2, add_zero]; ring
  · have hdiagi : advDiff1D N ν a h i i = cInt := by
      rw [advDiff1D_apply]; dsimp only [cInt]
      by_cases ha : 0 ≤ a
      · simp only [hiN, ha, ↓reduceIte, abs_of_nonneg ha]; ring
      · simp only [hiN, ha, ↓reduceIte, abs_of_neg (not_le.mp ha)]; ring
    simp only [hiN, ↓reduceIte, hdiagi, v]; ring

/-- Five-point nodal coefficient expansion of `advDiffStencil2D` for $a_x, a_y \ge 0$ and
$h_x, h_y \ne 0$. -/
theorem advDiffStencil2D_nonneg_eq (ν : ℝ) {ax ay : ℝ} (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (u : ℝ × ℝ → ℝ) {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (x y : ℝ) :
    advDiffStencil2D ν ax ay u hx hy (x, y) =
      (-ν / hy ^ 2 - ay / hy) * u (x, y - hy) + (-ν / hx ^ 2 - ax / hx) * u (x - hx, y) +
        (2 * ν / hx ^ 2 + 2 * ν / hy ^ 2 + ax / hx + ay / hy) * u (x, y) +
        (-ν / hx ^ 2) * u (x + hx, y) + (-ν / hy ^ 2) * u (x, y + hy) := by
  simp only [advDiffStencil2D_def, centralDiffSecond2DX_def, centralDiffSecond2DY_def,
    upwindDiffFirst2DX_def, upwindDiffFirst2DY_def, hax, hay, ↓reduceIte]
  field_simp [hhx, hhy]; ring

/-- Complete five-point pentadiagonal entry formulas ($a_{-N}, a_{-1}, a_0, a_1, a_N$) for
`Matrix.advDiff2D Nx Ny ν ax ay hx hy` at interior grid nodes when $a_x \ge 0$ and $a_y \ge 0$. -/
theorem advDiff2D_entries_nonneg {Nx Ny : ℕ} (ν : ℝ) {ax ay : ℝ} (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hx hy : ℝ) {i : Fin Nx} {j : Fin Ny} (hi0 : 0 < i.1) (hiN : i.1 + 1 < Nx)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < Ny) :
    advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.1 - 1, by omega⟩) = -ν / hy ^ 2 - ay / hy ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (⟨i.1 - 1, by omega⟩, j) = -ν / hx ^ 2 - ax / hx ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, j) =
        2 * ν / hx ^ 2 + 2 * ν / hy ^ 2 + ax / hx + ay / hy ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (⟨i.1 + 1, hiN⟩, j) = -ν / hx ^ 2 ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.1 + 1, hjN⟩) = -ν / hy ^ 2 := by
  have hint := advDiff2D_apply_interior (ν := ν) (ax := ax) (ay := ay) (hx := hx) (hy := hy)
    hi0 hiN hj0 hjN
  have hx_ent := (advDiff1D_entries_nonneg (N := Nx) ν hax hx).1 i hi0 hiN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hint.2.1 hay).2, abs_of_nonneg hay]; ring
  · have hne : i ≠ ⟨i.1 - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    rw [advDiff2D_def, kroneckerSum_apply]; simp only [hne, ↓reduceIte, add_zero, hx_ent.1]
  · rw [hint.1, abs_of_nonneg hax, abs_of_nonneg hay]; ring
  · have hne : i ≠ ⟨i.1 + 1, hiN⟩ := Fin.ne_of_val_ne (by simp)
    rw [advDiff2D_def, kroneckerSum_apply]; simp only [hne, ↓reduceIte, add_zero, hx_ent.2.2]
  · rw [(hint.2.1 hay).1]; ring

private lemma kroneckerSum_mulVec_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) (w : m × n → ℝ) (i : m) (j : n) :
    (kroneckerSum A B *ᵥ w) (i, j) =
      (A *ᵥ fun k ↦ w (k, j)) i + (B *ᵥ fun l ↦ w (i, l)) j := by
  change (∑ kl : m × n, kroneckerSum A B (i, j) kl * w kl) =
    (∑ k : m, A i k * w (k, j)) + (∑ l : n, B j l * w (i, l))
  rw [Fintype.sum_prod_type]
  simp_rw [kroneckerSum_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [ite_mul, Finset.sum_ite_eq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [ite_mul, Finset.sum_ite_eq]

/-- Exact 2D boundary-value operator-to-stencil correspondence for `Matrix.advDiff2D`
(`sec4-results.tex`, Equations `(33)`–`(35)` `eqn:2d-advection-diffusion`, `eqn:2D-bc-dirichlet`,
`eqn:2D-bc-neumann`): for arbitrary advection speeds $a_x, a_y \in \mathbb{R}$, spacings
$h_x, h_y \ne 0$, homogeneous Dirichlet left/bottom conditions $u(0, y) = 0$ and $u(x, 0) = 0$,
and homogeneous Neumann right/top ghost-point reflections
$u((N_x + 1) h_x, y) = u(N_x h_x, y)$ and $u(x, (N_y + 1) h_y) = u(x, N_y h_y)$,
`advDiff2D Nx Ny ν ax ay hx hy *ᵥ w` evaluates `advDiffStencil2D` at every grid point `(i, j)`. -/
theorem advDiff2D_mulVec_eq_stencil {Nx Ny : ℕ} (ν ax ay : ℝ) {hx hy : ℝ} (hhx : hx ≠ 0)
    (hhy : hy ≠ 0) {u : ℝ × ℝ → ℝ} (hDirX : ∀ y : ℝ, u (0, y) = 0)
    (hNeuX : ∀ y : ℝ, u (((Nx + 1 : ℕ) : ℝ) * hx, y) = u ((Nx : ℝ) * hx, y))
    (hDirY : ∀ x : ℝ, u (x, 0) = 0)
    (hNeuY : ∀ x : ℝ, u (x, ((Ny + 1 : ℕ) : ℝ) * hy) = u (x, (Ny : ℝ) * hy))
    (ij : Fin Nx × Fin Ny) :
    (advDiff2D Nx Ny ν ax ay hx hy *ᵥ fun kl : Fin Nx × Fin Ny ↦
        u (((kl.1.1 + 1 : ℕ) : ℝ) * hx, ((kl.2.1 + 1 : ℕ) : ℝ) * hy)) ij =
      advDiffStencil2D ν ax ay u hx hy
        (((ij.1.1 + 1 : ℕ) : ℝ) * hx, ((ij.2.1 + 1 : ℕ) : ℝ) * hy) := by
  rcases ij with ⟨i, j⟩
  let x : ℝ := ((i.1 + 1 : ℕ) : ℝ) * hx
  let y : ℝ := ((j.1 + 1 : ℕ) : ℝ) * hy
  rw [advDiff2D_def, kroneckerSum_mulVec_apply,
    advDiff1D_mulVec_eq_stencil ν ax hhx (u := fun s ↦ u (s, y)) (hDirX y) (hNeuX y) i,
    advDiff1D_mulVec_eq_stencil ν ay hhy (u := fun t ↦ u (x, t)) (hDirY x) (hNeuY x) j]
  simp only [advDiffStencil1D_def, centralDiffSecond1D_def, upwindDiffFirst1D_def,
    advDiffStencil2D_def, centralDiffSecond2DX_def, centralDiffSecond2DY_def,
    upwindDiffFirst2DX_def, upwindDiffFirst2DY_def, x, y]
  ring

/-- At zero advection ($a = 0$), `Matrix.advDiff1D N ν 0 h` is symmetric (Poisson matrix). -/
theorem isSymm_advDiff1D_zero (N : ℕ) (ν h : ℝ) : (advDiff1D N ν 0 h).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · have hne : i.1 ≠ j.1 := Fin.val_ne_iff.mpr hij
    rw [advDiff1D_apply, advDiff1D_apply]
    simp only [hne, hne.symm, le_refl (0 : ℝ), ↓reduceIte, abs_zero, zero_div, add_zero]
    split_ifs <;> first | rfl | omega

/-- At zero advection ($a_x = a_y = 0$), `Matrix.advDiff2D Nx Ny ν 0 0 hx hy` is symmetric. -/
theorem isSymm_advDiff2D_zero (Nx Ny : ℕ) (ν hx hy : ℝ) :
    (advDiff2D Nx Ny ν 0 0 hx hy).IsSymm := by
  rw [advDiff2D_def]
  exact (isSymm_advDiff1D_zero Nx ν hx).kroneckerSum (isSymm_advDiff1D_zero Ny ν hy)

private lemma advDiff1D_one_zero_sub_zero_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ν a h : ℝ) :
    advDiff1D N ν a h 1 0 - advDiff1D N ν a h 0 1 = -a / h := by
  have hv0 : (0 : Fin N).1 = 0 := Fin.val_zero N
  have hv1 : (1 : Fin N).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hN
  rw [advDiff1D_apply, advDiff1D_apply, hv0, hv1]
  simp only [one_ne_zero, zero_ne_one, zero_add, Nat.reduceEqDiff, ↓reduceIte]
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, abs_of_nonneg ha]; ring
  · simp only [ha, ↓reduceIte, abs_of_neg (not_le.mp ha)]; ring

/-- Explicit off-diagonal skew-symmetry gap of `Matrix.advDiff1D N ν a h` across the first two
nodes for $N \ge 2$: `A 1 0 - A 0 1 = -a / h`, so `|A 1 0 - A 0 1| = |a| / h` when $h > 0$. -/
theorem advDiff1D_skewSymm_gap {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ν a : ℝ) {h : ℝ} (hh : 0 < h) :
    advDiff1D N ν a h 1 0 - advDiff1D N ν a h 0 1 = -a / h ∧
      |advDiff1D N ν a h 1 0 - advDiff1D N ν a h 0 1| = |a| / h := by
  have hdiff := advDiff1D_one_zero_sub_zero_one hN ν a h
  exact ⟨hdiff, by rw [hdiff, neg_div, abs_neg, abs_div, abs_of_pos hh]⟩

/-- Whenever $N \ge 2$, $a \ne 0$, and $h \ne 0$, `Matrix.advDiff1D N ν a h` is not symmetric. -/
theorem not_isSymm_advDiff1D {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) :
    ¬ (advDiff1D N ν a h).IsSymm := by
  have : NeZero N := ⟨by omega⟩
  intro hsym
  have hdiff := advDiff1D_one_zero_sub_zero_one hN ν a h
  rw [hsym.apply 0 1, sub_self] at hdiff
  exact div_ne_zero (neg_ne_zero.mpr ha) hh hdiff.symm

/-- For $N \ge 2$ and $h > 0$, `|advDiff1D N ν a h 1 0 - advDiff1D N ν a h 0 1|` is strictly
increasing with advection speed $a$ on $[0, \infty)$. -/
theorem advDiff1D_skewSymm_gap_strictMonoOn {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ν : ℝ) {h : ℝ}
    (hh : 0 < h) :
    StrictMonoOn (fun a ↦ |advDiff1D N ν a h 1 0 - advDiff1D N ν a h 0 1|) (Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  rw [mem_Ici] at ha₁ ha₂
  dsimp only
  rw [(advDiff1D_skewSymm_gap hN ν a₁ hh).2, (advDiff1D_skewSymm_gap hN ν a₂ hh).2,
    abs_of_nonneg ha₁, abs_of_nonneg ha₂]
  exact div_lt_div_of_pos_right hlt hh

end StencilsAndSymmetry

/-! ### 2. Global Exact-Arithmetic Convergence and Residual Decay -/

section GlobalConvergence

/-- Ordered list of $M$ Manteuffel–Chebyshev SRJ relaxation weights for aspect ratio $c$. -/
noncomputable def srjChebyshevSchedule (M : ℕ) (c : ℝ) : List ℝ :=
  List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1

theorem srjChebyshevSchedule_def (M : ℕ) (c : ℝ) :
    srjChebyshevSchedule M c = List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1 := by rfl

private lemma norm_eval_srjChebyshevSchedule_lt_one_of_real {M : ℕ} (hM : 1 ≤ M) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {z : ℂ} (him : z.im = 0) (hnorm : ‖z‖ < 1) :
    ‖(srjAmplificationPoly ((srjChebyshevSchedule M c).map Complex.ofReal)).eval z‖ < 1 := by
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
  have hn : ‖(z.re : ℂ)‖ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have habs_re : |z.re| < 1 := by rwa [hz_eq, hn] at hnorm
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs_re
  have hpoly := (srjChebyshevPoly_eq_srjAmplificationPoly hM hc0 hc1).1
  rw [← srjChebyshevSchedule_def] at hpoly
  have hmap : srjAmplificationPoly ((srjChebyshevSchedule M c).map Complex.ofReal) =
      (srjChebyshevPoly M c).map Complex.ofRealHom := by
    rw [hpoly]
    exact (Polynomial.srjAmplificationPoly_map Complex.ofRealHom (srjChebyshevSchedule M c)).symm
  rw [hmap, hz_eq, ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  exact abs_eval_srjChebyshevPoly_lt_one_of_mem_Ico hM hc0 hc1 hlo.le hhi

private lemma tendsto_srj_of_real_jacobi {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (hspec : spectrum ℂ (A.jacobiMatrix.map Complex.ofReal) ⊆ {z : ℂ | z.im = 0 ∧ ‖z‖ < 1})
    (ω : List ℝ)
    (hbnd : ∀ z : ℂ, z.im = 0 → ‖z‖ < 1 →
      ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖ < 1)
    (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  forall_tendsto_srjCycle_iterate_of_real_spectrum_subset hA hdiag ω hspec
    (fun z hz ↦ hbnd z hz.1 hz.2) b x₀

private lemma exists_residual_l2_lt {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) {b : I → ℝ} {x : ℕ → I → ℝ}
    (hlim : Tendsto x atTop (nhds (A⁻¹ *ᵥ b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ < ε := by
  have hsol : b - A *ᵥ (A⁻¹ *ᵥ b) = 0 := by
    rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec, sub_self]
  have hcont_mv : Continuous fun y : I → ℝ ↦ b - A *ᵥ y :=
    continuous_const.sub (continuous_pi fun i ↦ by
      change Continuous fun y : I → ℝ ↦ ∑ j : I, A i j * y j; fun_prop)
  have hcont : Continuous fun y : I → ℝ ↦ ‖WithLp.toLp 2 (b - A *ᵥ y)‖ :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 fun _ : I ↦ ℝ).comp hcont_mv)
  have hlim0 := (hcont.tendsto (A⁻¹ *ᵥ b)).comp hlim
  rw [hsol, WithLp.toLp_zero, norm_zero] at hlim0
  exact eventually_atTop.mp ((tendsto_order.mp hlim0).2 ε hε)

/-- **1D SRJ and Jacobi Global Convergence**: for any `N`, $\nu > 0$, $h > 0$, $a \in \mathbb{R}$,
$M \ge 1$, $0 \le c < 1$, `b`, and `x₀`, both unrelaxed Jacobi (`[1]`) and the
Manteuffel–Chebyshev SRJ schedule converge to `(advDiff1D N ν a h)⁻¹ *ᵥ b`, and from `fun _ ↦ 1`
their Euclidean residual norm eventually drops below every $\varepsilon > 0$. -/
theorem tendsto_srj_advDiff1D (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) {M : ℕ}
    (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (b x₀ : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let A := advDiff1D N ν a h
    let ω := List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1
    Tendsto (fun k : ℕ ↦ (A.srjCycle [1] b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      (∃ K : ℕ, ∀ k ≥ K, ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle [1] b)^[k] (fun _ ↦ 1))‖ < ε) ∧
      ∃ K : ℕ, ∀ k ≥ K, ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle ω b)^[k] (fun _ ↦ 1))‖ < ε := by
  have hA : IsUnit (advDiff1D N ν a h) := isUnit_advDiff1D N hν hh
  have hd : ∀ i : Fin N, advDiff1D N ν a h i i ≠ 0 := diag_advDiff1D_ne_zero N hν hh
  have hs : spectrum ℂ ((advDiff1D N ν a h).jacobiMatrix.map Complex.ofReal) ⊆
      {z : ℂ | z.im = 0 ∧ ‖z‖ < 1} :=
    fun _ hμ ↦ spectrum_jacobiMatrix_advDiff1D_real_and_lt_one N hν hh hμ
  exact ⟨tendsto_srj_of_real_jacobi hA hd hs [1] (fun _ _ hz ↦ by simpa using hz) b x₀,
    tendsto_srj_of_real_jacobi hA hd hs (srjChebyshevSchedule M c)
      (fun _ ↦ norm_eval_srjChebyshevSchedule_lt_one_of_real hM hc0 hc1) b x₀,
    exists_residual_l2_lt hA
      (tendsto_srj_of_real_jacobi hA hd hs [1] (fun _ _ hz ↦ by simpa using hz) b fun _ ↦ 1) hε,
    exists_residual_l2_lt hA (tendsto_srj_of_real_jacobi hA hd hs (srjChebyshevSchedule M c)
      (fun _ ↦ norm_eval_srjChebyshevSchedule_lt_one_of_real hM hc0 hc1) b fun _ ↦ 1) hε⟩

/-- Section 4.1 benchmark instantiation (`sec4-results.tex`, lines 51–55): on $N = 128$ nodes with
$\nu = 1$, $h = 1 / 128$, sinusoidal forcing `b i = advDiffForcing1D ((i + 1) / 128)`, initial
guess `fun _ ↦ 1`, and residual tolerance $10^{-6}$, every Manteuffel–Chebyshev SRJ schedule
($M \ge 1$, $0 \le c < 1$) converges to `A⁻¹ *ᵥ b` and drives the Euclidean residual below
$10^{-6}$. -/
theorem tendsto_srj_advDiff1D_sinForcing (a : ℝ) {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    let A := advDiff1D 128 1 a (1 / 128)
    let b : Fin 128 → ℝ := fun i ↦ advDiffForcing1D (((i.1 + 1 : ℕ) : ℝ) / 128)
    let ω := List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1
    Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] (fun _ ↦ 1)) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle ω b)^[k] (fun _ ↦ 1))‖ < (1 : ℝ) / 10 ^ 6 := by
  have h := tendsto_srj_advDiff1D 128 (ν := 1) (a := a) (h := 1 / 128) zero_lt_one (by norm_num)
    hM hc0 hc1 (fun i ↦ advDiffForcing1D (((i.1 + 1 : ℕ) : ℝ) / 128)) (fun _ ↦ 1)
    (ε := (1 : ℝ) / 10 ^ 6) (by norm_num)
  exact ⟨h.2.1, h.2.2.2⟩

/-- **2D SRJ and Jacobi Global Convergence**: for any `Nx, Ny`, $\nu > 0$, $h_x, h_y > 0$,
$a_x, a_y \in \mathbb{R}$, $M \ge 1$, $0 \le c < 1$, `b`, and `x₀`, both unrelaxed Jacobi (`[1]`)
and the Manteuffel–Chebyshev SRJ schedule converge to `(advDiff2D Nx Ny ν ax ay hx hy)⁻¹ *ᵥ b`,
and from `fun _ ↦ 1` their Euclidean residual norm eventually drops below every $\varepsilon > 0$.
-/
theorem tendsto_srj_advDiff2D (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν) (hhx : 0 < hx)
    (hhy : 0 < hy) {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (b x₀ : Fin Nx × Fin Ny → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let A := advDiff2D Nx Ny ν ax ay hx hy
    let ω := List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1
    Tendsto (fun k : ℕ ↦ (A.srjCycle [1] b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      (∃ K : ℕ, ∀ k ≥ K, ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle [1] b)^[k] (fun _ ↦ 1))‖ < ε) ∧
      ∃ K : ℕ, ∀ k ≥ K, ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle ω b)^[k] (fun _ ↦ 1))‖ < ε := by
  have hA : IsUnit (advDiff2D Nx Ny ν ax ay hx hy) := isUnit_advDiff2D Nx Ny hν hhx hhy
  have hd : ∀ ij : Fin Nx × Fin Ny, advDiff2D Nx Ny ν ax ay hx hy ij ij ≠ 0 :=
    diag_advDiff2D_ne_zero Nx Ny hν hhx hhy
  have hs : spectrum ℂ ((advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix.map Complex.ofReal) ⊆
      {z : ℂ | z.im = 0 ∧ ‖z‖ < 1} :=
    fun _ hμ ↦ spectrum_jacobiMatrix_advDiff2D_real_and_lt_one Nx Ny hν hhx hhy hμ
  exact ⟨tendsto_srj_of_real_jacobi hA hd hs [1] (fun _ _ hz ↦ by simpa using hz) b x₀,
    tendsto_srj_of_real_jacobi hA hd hs (srjChebyshevSchedule M c)
      (fun _ ↦ norm_eval_srjChebyshevSchedule_lt_one_of_real hM hc0 hc1) b x₀,
    exists_residual_l2_lt hA
      (tendsto_srj_of_real_jacobi hA hd hs [1] (fun _ _ hz ↦ by simpa using hz) b fun _ ↦ 1) hε,
    exists_residual_l2_lt hA (tendsto_srj_of_real_jacobi hA hd hs (srjChebyshevSchedule M c)
      (fun _ ↦ norm_eval_srjChebyshevSchedule_lt_one_of_real hM hc0 hc1) b fun _ ↦ 1) hε⟩

private lemma norm_eval_srjTable4M5_lt_one_of_real (idx : Fin 5) {z : ℂ} (him : z.im = 0)
    (hnorm : ‖z‖ < 1) :
    ‖(srjAmplificationPoly ((srjTable4M5 idx).map Complex.ofReal)).eval z‖ < 1 := by
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
  have hn : ‖(z.re : ℂ)‖ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have habs_re : |z.re| < 1 := by rwa [hz_eq, hn] at hnorm
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs_re
  have hmap : srjAmplificationPoly ((srjTable4M5 idx).map Complex.ofReal) =
      (srjAmplificationPoly (srjTable4M5 idx)).map Complex.ofRealHom :=
    (Polynomial.srjAmplificationPoly_map Complex.ofRealHom (srjTable4M5 idx)).symm
  rw [hmap, hz_eq, ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  exact abs_eval_srjTable4M5_lt_one idx ⟨hlo.le, hhi⟩

/-- **1D Convergence of All Five Tabulated Table 4 Schemes (`sec4-results.tex`, lines 51–55)**:
for every `idx : Fin 5` (`c ∈ {0, 1/10, 1/5, 1/3, 1/2}`), grid size `N`, $\nu > 0$, $h > 0$,
$a \in \mathbb{R}$, `b`, and `x₀`, `srjTable4M5 idx` converges to `(advDiff1D N ν a h)⁻¹ *ᵥ b`
and drives the Euclidean residual from `fun _ ↦ 1` below every $\varepsilon > 0$. -/
theorem tendsto_table4_advDiff1D (idx : Fin 5) (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (b x₀ : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let A := advDiff1D N ν a h
    Tendsto (fun k : ℕ ↦ (A.srjCycle (srjTable4M5 idx) b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle (srjTable4M5 idx) b)^[k] (fun _ ↦ 1))‖ < ε := by
  have hA : IsUnit (advDiff1D N ν a h) := isUnit_advDiff1D N hν hh
  have hd : ∀ i : Fin N, advDiff1D N ν a h i i ≠ 0 := diag_advDiff1D_ne_zero N hν hh
  have hs : spectrum ℂ ((advDiff1D N ν a h).jacobiMatrix.map Complex.ofReal) ⊆
      {z : ℂ | z.im = 0 ∧ ‖z‖ < 1} :=
    fun _ hμ ↦ spectrum_jacobiMatrix_advDiff1D_real_and_lt_one N hν hh hμ
  exact ⟨tendsto_srj_of_real_jacobi hA hd hs (srjTable4M5 idx)
      (fun _ ↦ norm_eval_srjTable4M5_lt_one_of_real idx) b x₀,
    exists_residual_l2_lt hA (tendsto_srj_of_real_jacobi hA hd hs (srjTable4M5 idx)
      (fun _ ↦ norm_eval_srjTable4M5_lt_one_of_real idx) b fun _ ↦ 1) hε⟩

/-- Section 4.1 $N = 128$ sinusoidal benchmark instantiation for all five tabulated Table 4
schemes (`sec4-results.tex`, lines 51–55): with $\nu = 1$, $h = 1 / 128$, sinusoidal forcing, and
initial guess `fun _ ↦ 1`, every `srjTable4M5 idx` converges to `A⁻¹ *ᵥ b` and drives the
Euclidean residual below $10^{-6}$. -/
theorem tendsto_table4_advDiff1D_sinForcing (idx : Fin 5) (a : ℝ) :
    let A := advDiff1D 128 1 a (1 / 128)
    let b : Fin 128 → ℝ := fun i ↦ advDiffForcing1D (((i.1 + 1 : ℕ) : ℝ) / 128)
    Tendsto (fun k : ℕ ↦ (A.srjCycle (srjTable4M5 idx) b)^[k] (fun _ ↦ 1)) atTop
        (nhds (A⁻¹ *ᵥ b)) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle (srjTable4M5 idx) b)^[k] (fun _ ↦ 1))‖ <
          (1 : ℝ) / 10 ^ 6 :=
  tendsto_table4_advDiff1D idx 128 zero_lt_one (by norm_num)
    (fun i ↦ advDiffForcing1D (((i.1 + 1 : ℕ) : ℝ) / 128)) (fun _ ↦ 1) (by norm_num)

/-- **2D Convergence of All Five Tabulated Table 4 Schemes (`sec4-results.tex`, lines 175–205)**:
for every `idx : Fin 5`, grid sizes `Nx, Ny` (including $256 \times 256$), $\nu > 0$,
$h_x, h_y > 0$, $a_x, a_y \in \mathbb{R}$, `b`, and `x₀`, `srjTable4M5 idx` converges to
`(advDiff2D Nx Ny ν ax ay hx hy)⁻¹ *ᵥ b` and drives the Euclidean residual from `fun _ ↦ 1` below
every $\varepsilon > 0$ (including $\varepsilon = 10^{-8}$). -/
theorem tendsto_table4_advDiff2D (idx : Fin 5) (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν)
    (hhx : 0 < hx) (hhy : 0 < hy) (b x₀ : Fin Nx × Fin Ny → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let A := advDiff2D Nx Ny ν ax ay hx hy
    Tendsto (fun k : ℕ ↦ (A.srjCycle (srjTable4M5 idx) b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        ‖WithLp.toLp 2 (b - A *ᵥ (A.srjCycle (srjTable4M5 idx) b)^[k] (fun _ ↦ 1))‖ < ε := by
  have hA : IsUnit (advDiff2D Nx Ny ν ax ay hx hy) := isUnit_advDiff2D Nx Ny hν hhx hhy
  have hd : ∀ ij : Fin Nx × Fin Ny, advDiff2D Nx Ny ν ax ay hx hy ij ij ≠ 0 :=
    diag_advDiff2D_ne_zero Nx Ny hν hhx hhy
  have hs : spectrum ℂ ((advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix.map Complex.ofReal) ⊆
      {z : ℂ | z.im = 0 ∧ ‖z‖ < 1} :=
    fun _ hμ ↦ spectrum_jacobiMatrix_advDiff2D_real_and_lt_one Nx Ny hν hhx hhy hμ
  exact ⟨tendsto_srj_of_real_jacobi hA hd hs (srjTable4M5 idx)
      (fun _ ↦ norm_eval_srjTable4M5_lt_one_of_real idx) b x₀,
    exists_residual_l2_lt hA (tendsto_srj_of_real_jacobi hA hd hs (srjTable4M5 idx)
      (fun _ ↦ norm_eval_srjTable4M5_lt_one_of_real idx) b fun _ ↦ 1) hε⟩

end GlobalConvergence

/-! ### 3. Exact Real Spectrum vs. Symmetrization Ill-Conditioning and Toeplitz Symbol Ellipse -/

section SpectrumConditioningAndToeplitz

private lemma map_ofRealHom_jacobiMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) :
    (A.map Complex.ofRealHom).jacobiMatrix = A.jacobiMatrix.map Complex.ofReal := by
  have hD : A.diagPart⁻¹ = diagonal fun i ↦ (A i i)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, diag_apply, one_apply_eq]
      exact mul_inv_cancel₀ (hdiag i)
    · simp [hij])
  have hDC : (A.map Complex.ofRealHom).diagPart⁻¹ =
      diagonal fun i ↦ ((A i i : ℂ))⁻¹ := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, diag_apply, map_apply, Complex.ofRealHom_eq_coe, one_apply_eq]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hdiag i))
    · simp [hij])
  rw [jacobiMatrix_def, jacobiMatrix_def, hD, hDC]
  ext i j; by_cases hij : i = j <;> simp [diagonal_mul, diagPart_def, hij]

/-- In exact arithmetic over $\mathbb{C}$, for $N = 128$, $\nu = 1$, $h = 1 / 128$, and every
$a \in \mathbb{R}$, every eigenvalue $\mu$ of the 1D Jacobi matrix `B_J` satisfies $\mu.\mathrm{im}
= 0$ and $|\mathrm{Re}\,\mu| < 1$. -/
theorem advDiff1D_N128_spectrum_real_lt_one (a : ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((advDiff1D 128 1 a (1 / 128)).jacobiMatrix.map Complex.ofReal)) :
    μ.im = 0 ∧ |μ.re| < 1 := by
  obtain ⟨him, hnorm⟩ :=
    spectrum_jacobiMatrix_advDiff1D_real_and_lt_one 128 zero_lt_one (by norm_num) hμ
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
  rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact ⟨him, hnorm⟩

/-- In exact arithmetic over $\mathbb{C}$, for $256 \times 256$ DOFs, $\nu = 1$,
$h_x = h_y = 1 / 256$, and arbitrary $a_x, a_y \in \mathbb{R}$, every eigenvalue $\mu$ of the 2D
Jacobi matrix `B_J` satisfies $\mu.\mathrm{im} = 0$ and $|\mathrm{Re}\,\mu| < 1$. -/
theorem advDiff2D_N256_spectrum_real_lt_one (ax ay : ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      ((advDiff2D 256 256 1 ax ay (1 / 256) (1 / 256)).jacobiMatrix.map Complex.ofReal)) :
    μ.im = 0 ∧ |μ.re| < 1 := by
  obtain ⟨him, hnorm⟩ :=
    spectrum_jacobiMatrix_advDiff2D_real_and_lt_one 256 256 zero_lt_one (by norm_num)
      (by norm_num) hμ
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
  rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact ⟨him, hnorm⟩

/-- For every `N`, $\nu > 0$, $h > 0$, $a \in \mathbb{R}$, $M \ge 1$, and $0 \le c < 1$, the
exact-arithmetic spectral radius of `srjChebyshevSchedule M c` on `advDiff1D N ν a h` is $< 1$. -/
theorem spectralRadius_srj_advDiff1D_lt_one (N : ℕ) {ν h : ℝ} (a : ℝ) (hν : 0 < ν) (hh : 0 < h)
    {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    spectralRadius ℂ
      (srjIterMatrix ((advDiff1D N ν a h).map Complex.ofRealHom).jacobiMatrix
        ((srjChebyshevSchedule M c).map Complex.ofReal)) < 1 := by
  rw [map_ofRealHom_jacobiMatrix (diag_advDiff1D_ne_zero N hν hh)]
  refine spectralRadius_srjIterMatrix_lt_one_of_forall _ _ fun z hz ↦ ?_
  obtain ⟨him, hnorm⟩ := spectrum_jacobiMatrix_advDiff1D_real_and_lt_one N hν hh hz
  exact norm_eval_srjChebyshevSchedule_lt_one_of_real hM hc0 hc1 him hnorm

/-- For $N = 128$, $\nu = 1$, $h = 1 / 128$, and every $a \in \mathbb{R}$ (including all $a > 400$),
both the exact $M = 5, c = 0$ and $M = 5, c = 1 / 10$ schemes have SRJ spectral radius $< 1$. -/
theorem advDiff1D_N128_c0_cOneTenth_spectralRadius_lt_one (a : ℝ) :
    let A := advDiff1D 128 1 a (1 / 128)
    let ω₀ := List.ofFn fun k : Fin 5 ↦ srjChebyshevWeight 5 0 k.1
    let ω₁ := List.ofFn fun k : Fin 5 ↦ srjChebyshevWeight 5 (1 / 10) k.1
    spectralRadius ℂ (srjIterMatrix (A.map Complex.ofRealHom).jacobiMatrix
        (ω₀.map Complex.ofReal)) < 1 ∧
      spectralRadius ℂ (srjIterMatrix (A.map Complex.ofRealHom).jacobiMatrix
        (ω₁.map Complex.ofReal)) < 1 :=
  ⟨spectralRadius_srj_advDiff1D_lt_one 128 a zero_lt_one (by norm_num) (by decide)
      le_rfl zero_lt_one,
    spectralRadius_srj_advDiff1D_lt_one 128 a zero_lt_one (by norm_num) (by decide)
      (by norm_num) (by norm_num)⟩

/-- In exact arithmetic over $\mathbb{C}$, for every `idx : Fin 5` (including $c = 0$ at `idx = 0`
and $c = 1/10$ at `idx = 1`) and every $a \in \mathbb{R}$ (including all $a > 400$), the $N = 128$,
$\nu = 1$, $h = 1 / 128$ 1D SRJ iteration matrix under `srjTable4M5 idx` has spectral radius
strictly less than $1$. -/
theorem advDiff1D_N128_table4_spectralRadius_lt_one (idx : Fin 5) (a : ℝ) :
    spectralRadius ℂ
      (srjIterMatrix ((advDiff1D 128 1 a (1 / 128)).map Complex.ofRealHom).jacobiMatrix
        ((srjTable4M5 idx).map Complex.ofReal)) < 1 := by
  rw [map_ofRealHom_jacobiMatrix (diag_advDiff1D_ne_zero 128 zero_lt_one (by norm_num))]
  refine spectralRadius_srjIterMatrix_lt_one_of_forall _ _ fun z hz ↦ ?_
  obtain ⟨him, hnorm⟩ :=
    spectrum_jacobiMatrix_advDiff1D_real_and_lt_one 128 zero_lt_one (by norm_num) hz
  exact norm_eval_srjTable4M5_lt_one_of_real idx him hnorm

private lemma advDiff1DPeclet_eq (ν a h : ℝ) : advDiff1DPeclet ν a h = |a| * h / ν :=
  Matrix.advDiff1DPeclet_def ν a h

private lemma advDiff1DSymWeight_eq (ν a h : ℝ) (i : ℕ) :
    advDiff1DSymWeight ν a h i =
      if 0 ≤ a then Real.sqrt (1 + advDiff1DPeclet ν a h) ^ i
      else (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ ^ i :=
  Matrix.advDiff1DSymWeight_def ν a h i

/-- Geometric growth of `Matrix.advDiff1DSymWeight` when $a \ge 0$: `w 0 = 1`, `(w n / w 0) ^ 2 =
(1 + P) ^ n` (`P = advDiff1DPeclet ν a h`), and `w (2 * n) / w 0 = (1 + P) ^ n`. -/
theorem advDiff1D_symWeight_ratio_eq_pow {ν a h : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hh : 0 < h)
    (n : ℕ) :
    advDiff1DSymWeight ν a h 0 = 1 ∧
      (advDiff1DSymWeight ν a h n / advDiff1DSymWeight ν a h 0) ^ 2 =
        (1 + advDiff1DPeclet ν a h) ^ n ∧
      advDiff1DSymWeight ν a h (2 * n) / advDiff1DSymWeight ν a h 0 =
        (1 + advDiff1DPeclet ν a h) ^ n := by
  have h1P : 0 ≤ 1 + advDiff1DPeclet ν a h := by
    rw [advDiff1DPeclet_eq]; linarith [div_nonneg (mul_nonneg (abs_nonneg a) hh.le) hν.le]
  have hw0 : advDiff1DSymWeight ν a h 0 = 1 := by rw [advDiff1DSymWeight_eq]; simp [ha]
  refine ⟨hw0, ?_, ?_⟩
  · rw [hw0, div_one, advDiff1DSymWeight_eq]; simp only [ha, ↓reduceIte]
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h1P]
  · rw [hw0, div_one, advDiff1DSymWeight_eq]; simp only [ha, ↓reduceIte, pow_mul, Real.sq_sqrt h1P]

/-- For $\nu > 0$, $h > 0$, and $n \ge 1$, `advDiff1DSymWeight ν a h n / advDiff1DSymWeight ν a h 0`
is strictly increasing with $a$ on $[0, \infty)$. -/
theorem advDiff1D_symWeight_ratio_strictMonoOn {ν h : ℝ} (hν : 0 < ν) (hh : 0 < h) {n : ℕ}
    (hn : 1 ≤ n) :
    StrictMonoOn (fun a ↦ advDiff1DSymWeight ν a h n / advDiff1DSymWeight ν a h 0) (Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  rw [mem_Ici] at ha₁ ha₂; dsimp only
  have hP1 : advDiff1DPeclet ν a₁ h = a₁ * h / ν := by rw [advDiff1DPeclet_eq, abs_of_nonneg ha₁]
  have hP2 : advDiff1DPeclet ν a₂ h = a₂ * h / ν := by rw [advDiff1DPeclet_eq, abs_of_nonneg ha₂]
  have h1P1_pos : 0 < 1 + advDiff1DPeclet ν a₁ h := by rw [hP1]; positivity
  have hltP : 1 + advDiff1DPeclet ν a₁ h < 1 + advDiff1DPeclet ν a₂ h := by
    rw [hP1, hP2]; linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hh) hν]
  rw [(advDiff1D_symWeight_ratio_eq_pow hν ha₁ hh n).1,
    (advDiff1D_symWeight_ratio_eq_pow hν ha₂ hh n).1, div_one, div_one,
    advDiff1DSymWeight_eq, advDiff1DSymWeight_eq]
  simp only [ha₁, ha₂, ↓reduceIte]
  exact pow_lt_pow_left₀ (Real.sqrt_lt_sqrt h1P1_pos.le hltP) (Real.sqrt_nonneg _) (by omega)

/-- Exponential ill-conditioning of diagonal symmetrization at $N = 128$ ($\nu = 1$, $h = 1 / 128$,
$n = 127$): `(w 127 / w 0) ^ 2 > 6 * 10 ^ 31` at $a = 100$ (with $(1 + P)^{128} > 10^{32}$), while
`w 127 / w 0` exceeds $10^{21}$ at $a = 150$, $10^{33}$ at $a = 300$, and $10^{39}$ for $a > 400$.
-/
theorem advDiff1D_N128_symWeight_ratio_gt :
    (6 : ℝ) * 10 ^ 31 <
        (advDiff1DSymWeight 1 100 (1 / 128) 127 / advDiff1DSymWeight 1 100 (1 / 128) 0) ^ 2 ∧
      (10 : ℝ) ^ 32 < (1 + advDiff1DPeclet 1 100 (1 / 128)) ^ 128 ∧
      (10 : ℝ) ^ 21 <
        advDiff1DSymWeight 1 150 (1 / 128) 127 / advDiff1DSymWeight 1 150 (1 / 128) 0 ∧
      (10 : ℝ) ^ 33 <
        advDiff1DSymWeight 1 300 (1 / 128) 127 / advDiff1DSymWeight 1 300 (1 / 128) 0 ∧
      ∀ a : ℝ, 400 < a →
        (10 : ℝ) ^ 39 <
          advDiff1DSymWeight 1 a (1 / 128) 127 / advDiff1DSymWeight 1 a (1 / 128) 0 := by
  have hh : (0 : ℝ) < 1 / 128 := by norm_num
  have hlt_of_sq {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
      (hsq : M ^ 2 < (1 + advDiff1DPeclet 1 a (1 / 128)) ^ 127) :
      M < advDiff1DSymWeight 1 a (1 / 128) 127 / advDiff1DSymWeight 1 a (1 / 128) 0 := by
    rw [← (advDiff1D_symWeight_ratio_eq_pow zero_lt_one ha hh 127).2.1] at hsq
    have hr_pos : 0 ≤ advDiff1DSymWeight 1 a (1 / 128) 127 / advDiff1DSymWeight 1 a (1 / 128) 0 :=
      div_nonneg (advDiff1DSymWeight_pos zero_lt_one hh 127).le
        (advDiff1DSymWeight_pos zero_lt_one hh 0).le
    nlinarith
  refine ⟨?_, by rw [advDiff1DPeclet_eq]; norm_num, ?_, ?_, fun a ha ↦ ?_⟩
  · rw [(advDiff1D_symWeight_ratio_eq_pow zero_lt_one (by norm_num) hh 127).2.1, advDiff1DPeclet_eq]
    norm_num
  · refine hlt_of_sq (by norm_num) (by positivity) ?_; rw [advDiff1DPeclet_eq]; norm_num
  · refine hlt_of_sq (by norm_num) (by positivity) ?_; rw [advDiff1DPeclet_eq]; norm_num
  · have h400 : (10 : ℝ) ^ 39 <
        advDiff1DSymWeight 1 400 (1 / 128) 127 / advDiff1DSymWeight 1 400 (1 / 128) 0 := by
      refine hlt_of_sq (by norm_num) (by positivity) ?_; rw [advDiff1DPeclet_eq]; norm_num
    exact h400.trans (advDiff1D_symWeight_ratio_strictMonoOn zero_lt_one hh (by decide)
      (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) ha)

/-- Interior Toeplitz symbol $((1 + P) e^{-\mathrm{i}\theta} + e^{\mathrm{i}\theta}) / (2 + P)$ of
the upwind 1D advection-diffusion Jacobi iteration matrix. -/
noncomputable def advDiffJacobiToeplitzSymbol (P θ : ℝ) : ℂ :=
  (((1 + P) : ℂ) * Complex.exp (-(θ * Complex.I)) + Complex.exp (θ * Complex.I)) / ((2 + P) : ℂ)

@[simp, grind =] theorem advDiffJacobiToeplitzSymbol_def (P θ : ℝ) :
    advDiffJacobiToeplitzSymbol P θ =
      (((1 + P) : ℂ) * Complex.exp (-(θ * Complex.I)) + Complex.exp (θ * Complex.I)) /
        ((2 + P) : ℂ) := by rfl

/-- At every interior row $0 < i$ with $i + 1 < N$, the Jacobi matrix of
`Matrix.advDiff1D N ν a h` ($a \ge 0$, $\nu > 0$, $h > 0$) acts on the Fourier mode
$k \mapsto e^{\mathrm{i} (k + 1) \theta}$ by multiplication by
`advDiffJacobiToeplitzSymbol (advDiff1DPeclet ν a h) θ`. -/
theorem jacobiMatrix_advDiff1D_mulVec_fourier {N : ℕ} {ν a h : ℝ} (hν : 0 < ν) (ha : 0 ≤ a)
    (hh : 0 < h) (θ : ℝ) {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    (((advDiff1D N ν a h).jacobiMatrix.map Complex.ofReal) *ᵥ
        fun k : Fin N ↦ Complex.exp (((k.1 + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))) i =
      advDiffJacobiToeplitzSymbol (advDiff1DPeclet ν a h) θ *
        Complex.exp (((i.1 + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
  let A := advDiff1D N ν a h
  let P := advDiff1DPeclet ν a h
  let φ : Fin N → ℂ := fun k ↦ Complex.exp (((k.1 + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))
  have hP_eq : P = a * h / ν := by dsimp [P]; rw [advDiff1DPeclet_eq, abs_of_nonneg ha]
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  have hDinv : A.diagPart⁻¹ = diagonal fun k ↦ (A k k)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext k l; by_cases hkl : k = l
    · subst hkl; simp only [diagonal_apply_eq, diag_apply, one_apply_eq]
      exact mul_inv_cancel₀ (diag_advDiff1D_ne_zero N hν hh k)
    · simp [hkl])
  have hBJ_row : ∀ j : Fin N, A.jacobiMatrix i j =
      if j = i then 0 else -(A i i)⁻¹ * A i j := fun j ↦ by
    rw [jacobiMatrix_def, hDinv, diagonal_mul, Matrix.sub_apply, diagPart_def]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, ↓reduceIte, diagonal_apply_ne _ (Ne.symm hij)]; ring
  have hent := (advDiff1D_entries_nonneg (N := N) ν ha h).1 i hi0 hiN
  let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
  let j₁ : Fin N := ⟨i.1 + 1, hiN⟩
  have hterm : ∀ j : Fin N, (A.jacobiMatrix.map Complex.ofReal) i j * φ j =
      (if j = j₀ then (((-(A i i)⁻¹ * A i j₀ : ℝ) : ℂ) * φ j₀) else 0) +
      (if j = j₁ then (((-(A i i)⁻¹ * A i j₁ : ℝ) : ℂ) * φ j₁) else 0) := fun j ↦ by
    rw [map_apply, hBJ_row j]
    by_cases hj : j = i
    · subst hj
      simp [Fin.ne_of_val_ne (by dsimp [j₀]; omega : j.1 ≠ j₀.1),
        Fin.ne_of_val_ne (by dsimp [j₁]; omega : j.1 ≠ j₁.1)]
    · simp only [hj, ↓reduceIte]
      by_cases h0 : j = j₀
      · subst h0; simp [Fin.ne_of_val_ne (by dsimp [j₀, j₁]; omega : j₀.1 ≠ j₁.1)]
      · by_cases h1 : j = j₁
        · subst h1; simp [h0]
        · have hne_val : i.1 ≠ j.1 := Fin.val_ne_iff.mpr (Ne.symm hj)
          have hn0 : ¬ (i.1 = j.1 + 1) := fun heq ↦ h0 (Fin.ext (by dsimp [j₀]; omega))
          have hn1 : ¬ (i.1 + 1 = j.1) := fun heq ↦ h1 (Fin.ext heq.symm)
          have hA0 : A i j = 0 := by
            change advDiff1D N ν a h i j = 0; rw [advDiff1D_apply]; simp [hne_val, hn0, hn1]
          simp [h0, h1, hA0]
  change (∑ j : Fin N, (A.jacobiMatrix.map Complex.ofReal) i j * φ j) =
    advDiffJacobiToeplitzSymbol P θ * φ i
  simp_rw [hterm]; rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2P_pos : 0 < 2 * ν + a * h := by positivity
  have hsub_ratio : -(A i i)⁻¹ * A i j₀ = (1 + P) / (2 + P) := by
    change -(advDiff1D N ν a h i i)⁻¹ * advDiff1D N ν a h i j₀ = _
    rw [hent.2.1, hent.1, hP_eq]; field_simp [hν.ne', hh.ne', h2P_pos.ne']; ring
  have hsup_ratio : -(A i i)⁻¹ * A i j₁ = 1 / (2 + P) := by
    change -(advDiff1D N ν a h i i)⁻¹ * advDiff1D N ν a h i j₁ = _
    rw [hent.2.1, hent.2.2, hP_eq]; field_simp [hν.ne', hh.ne', h2P_pos.ne']
  have hφ0 : φ j₀ = Complex.exp (-((θ : ℂ) * Complex.I)) * φ i := by
    dsimp [φ, j₀]; rw [← Complex.exp_add]; congr 1
    rw [show i.1 - 1 + 1 = i.1 by omega]; push_cast; ring
  have hφ1 : φ j₁ = Complex.exp ((θ : ℂ) * Complex.I) * φ i := by
    dsimp [φ, j₁]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2PC : ((2 : ℂ) + (P : ℂ)) ≠ 0 := by exact_mod_cast (show (2 + P : ℝ) ≠ 0 by linarith)
  rw [hsub_ratio, hsup_ratio, hφ0, hφ1, advDiffJacobiToeplitzSymbol_def]
  push_cast; field_simp [h2PC]

/-- Real-imaginary trigonometric decomposition of `advDiffJacobiToeplitzSymbol`:
$\sigma(P, \theta) = \cos\theta - \mathrm{i} \frac{P}{2 + P} \sin\theta$ whenever $2 + P \ne 0$. -/
theorem advDiffJacobiToeplitzSymbol_eq_cos_sub_sin {P : ℝ} (hP : 2 + P ≠ 0) (θ : ℝ) :
    advDiffJacobiToeplitzSymbol P θ =
      (Real.cos θ : ℂ) - ((P / (2 + P) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  have h2PC : ((2 : ℂ) + (P : ℂ)) ≠ 0 := by exact_mod_cast hP
  have hexp_pos : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [advDiffJacobiToeplitzSymbol_def, hexp_pos, hexp_neg]
  push_cast; field_simp [h2PC]; ring

/-- For every mesh Péclet number $P \ge 0$ and phase $\theta \in \mathbb{R}$,
`advDiffJacobiToeplitzSymbol P θ` lies on `Complex.shiftedEllipseBoundary 0 1 (P / (2 + P))`. -/
theorem advDiffJacobiToeplitzSymbol_mem_ellipseBoundary {P : ℝ} (hP : 0 ≤ P) (θ : ℝ) :
    advDiffJacobiToeplitzSymbol P θ ∈ Complex.shiftedEllipseBoundary 0 1 (P / (2 + P)) := by
  rw [advDiffJacobiToeplitzSymbol_eq_cos_sub_sin (by linarith) θ,
    Complex.mem_shiftedEllipseBoundary]
  refine ⟨Real.cos θ, -Real.sin θ, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im]; ring
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re]; ring

/-- The vertical semi-axis $b(P) = P / (2 + P)$ of the upwind Jacobi Toeplitz symbol ellipse
vanishes at $P = 0$, satisfies $b(P) < 1$ for all $P \ge 0$, and is strictly increasing on
$[0, \infty)$. -/
theorem advDiffJacobiToeplitzMinor_strictMonoOn :
    (0 : ℝ) / (2 + 0) = 0 ∧
      (∀ P : ℝ, 0 ≤ P → P / (2 + P) < 1) ∧
      StrictMonoOn (fun P : ℝ ↦ P / (2 + P)) (Ici 0) := by
  refine ⟨by norm_num, fun P hP ↦ by rw [div_lt_one (by linarith)]; linarith,
    fun P₁ hP₁ P₂ hP₂ hlt ↦ ?_⟩
  rw [mem_Ici] at hP₁ hP₂; dsimp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma norm_eval_srjAmplificationPoly_mul_I_sq (ws : List ℝ) (y : ℝ) :
    ‖(srjAmplificationPoly (ws.map Complex.ofReal)).eval (((y : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (ws.map fun w ↦ (1 - w) ^ 2 + (w * y) ^ 2).prod := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, srjAmplificationPoly_cons, eval_mul, eval_add, eval_C, eval_mul, eval_C,
      eval_X, norm_mul, mul_pow, ih, List.map_cons, List.prod_cons]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, show (1 - (w : ℂ)) + (w : ℂ) * ((y : ℂ) * Complex.I) =
      ((1 - w : ℝ) : ℂ) + ((w * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]

/-- On the upwind Jacobi Toeplitz symbol curve at $N = 128$, $\nu = 1$, $h = 1 / 128$, $a = 250$,
and phase $\theta = \pi / 2$ ($z = -\frac{250}{506}\,\mathrm{i}$), the five $M = 5$ SRJ schedules
`srjTable4M5 0`..`srjTable4M5 4` satisfy `1 < ‖G(z; 0)‖`, `‖G(z; 4)‖ < 1`, and
`‖G(z; 4)‖ < ‖G(z; 3)‖ < ‖G(z; 2)‖ < ‖G(z; 1)‖ < ‖G(z; 0)‖`. -/
theorem srjTable4M5_toeplitzSymbol_ordering_a250 :
    let z := advDiffJacobiToeplitzSymbol (advDiff1DPeclet 1 250 (1 / 128)) (Real.pi / 2)
    let g := fun idx : Fin 5 ↦
      ‖(srjAmplificationPoly ((srjTable4M5 idx).map Complex.ofReal)).eval z‖
    z = -((250 / 506 : ℝ) : ℂ) * Complex.I ∧
      1 < g 0 ∧ g 4 < 1 ∧ g 4 < g 3 ∧ g 3 < g 2 ∧ g 2 < g 1 ∧ g 1 < g 0 := by
  dsimp only
  let z := advDiffJacobiToeplitzSymbol (advDiff1DPeclet 1 250 (1 / 128)) (Real.pi / 2)
  let g : Fin 5 → ℝ := fun idx ↦
    ‖(srjAmplificationPoly ((srjTable4M5 idx).map Complex.ofReal)).eval z‖
  have hP : advDiff1DPeclet 1 250 (1 / 128) = 250 / 128 := by rw [advDiff1DPeclet_eq]; norm_num
  have hz : z = -((250 / 506 : ℝ) : ℂ) * Complex.I := by
    dsimp [z]; rw [hP, advDiffJacobiToeplitzSymbol_eq_cos_sub_sin (by norm_num),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; norm_num
  have hg_sq (idx : Fin 5) :
      g idx ^ 2 = ((srjTable4M5 idx).map fun w ↦ (1 - w) ^ 2 + (w * (-250 / 506)) ^ 2).prod := by
    dsimp [g]; rw [hz, show -((250 / 506 : ℝ) : ℂ) * Complex.I =
      ((-250 / 506 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact norm_eval_srjAmplificationPoly_mul_I_sq (srjTable4M5 idx) (-250 / 506)
  have hlt {i j : Fin 5} (h : g i ^ 2 < g j ^ 2) : g i < g j := by
    nlinarith [norm_nonneg ((srjAmplificationPoly ((srjTable4M5 i).map Complex.ofReal)).eval z),
      norm_nonneg ((srjAmplificationPoly ((srjTable4M5 j).map Complex.ofReal)).eval z)]
  refine ⟨hz, ?_, ?_, hlt ?_, hlt ?_, hlt ?_, hlt ?_⟩
  · nlinarith [norm_nonneg ((srjAmplificationPoly ((srjTable4M5 0).map Complex.ofReal)).eval z),
      show 1 < g 0 ^ 2 by rw [hg_sq 0, srjTable4M5_zero]; norm_num]
  · nlinarith [norm_nonneg ((srjAmplificationPoly ((srjTable4M5 4).map Complex.ofReal)).eval z),
      show g 4 ^ 2 < 1 by rw [hg_sq 4, srjTable4M5_four]; norm_num]
  · rw [hg_sq 4, hg_sq 3, srjTable4M5_four, srjTable4M5_three]; norm_num
  · rw [hg_sq 3, hg_sq 2, srjTable4M5_three, srjTable4M5_two]; norm_num
  · rw [hg_sq 2, hg_sq 1, srjTable4M5_two, srjTable4M5_one]; norm_num
  · rw [hg_sq 1, hg_sq 0, srjTable4M5_one, srjTable4M5_zero]; norm_num

end SpectrumConditioningAndToeplitz

end Papers.arxiv_2112_06854

end
