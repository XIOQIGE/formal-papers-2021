module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Fractional-Degree Diophantine Inequalities

Foundational definitions, arc dissections, exponential sums, kernels, linear Taylor forms, and
singular slice integrals for Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*,
*Mathematika* (2021), `arXiv:2107.14536v1`.

## Main declarations

- `Papers.arxiv_2107_14536.fracPoly`, `Papers.arxiv_2107_14536.diophantineBoxCount`,
  `Papers.arxiv_2107_14536.inhomogBoxCount`, `Papers.arxiv_2107_14536.definiteRepCount`,
  `Papers.arxiv_2107_14536.definiteCutoffP`, `Papers.arxiv_2107_14536.mem_Icc_one_floor_iff`,
  `Papers.arxiv_2107_14536.mem_Ioc_floor_two_mul_iff`: diagonal fractional-degree generalized
  polynomials, homogeneous and inhomogeneous box solution counts, definite representation counts,
  and the definite height cutoff.
- `Papers.arxiv_2107_14536.fracExpSum`, `Papers.arxiv_2107_14536.dyadicFracExpSum`,
  `Papers.arxiv_2107_14536.weightedFracExpSum`, `Papers.arxiv_2107_14536.oscApprox`:
  fractional-power exponential sums, dyadic sums, weighted sums, and major-arc oscillatory
  integral approximations.
- `Papers.arxiv_2107_14536.fejerSincKernel`, `Papers.arxiv_2107_14536.scaledFejerKernel`,
  `Papers.arxiv_2107_14536.tentKernel`: normalized Fejér–sinc kernel
  $\mathrm{sinc}^2(\pi \alpha)$, dilated Davenport–Heilbronn kernel $w_\eta$, and tent Fourier
  transform $\Lambda$.
- `Papers.arxiv_2107_14536.arcDelta0`, `Papers.arxiv_2107_14536.arcOmega`,
  `Papers.arxiv_2107_14536.majorArc`, `Papers.arxiv_2107_14536.minorArcs`,
  `Papers.arxiv_2107_14536.minorArcsPos`, `Papers.arxiv_2107_14536.minorArcsNeg`,
  `Papers.arxiv_2107_14536.trivialArcs`, `Papers.arxiv_2107_14536.trivialArcsPos`,
  `Papers.arxiv_2107_14536.trivialArcsNeg`: Davenport–Heilbronn–Freeman major, minor, and
  trivial arc sets on $\mathbb{R}$.
- `Papers.arxiv_2107_14536.setFracExpSum`, `Papers.arxiv_2107_14536.pairFracExpSum`,
  `Papers.arxiv_2107_14536.fracDiffCount`, `Papers.arxiv_2107_14536.pairFracDiffCount`,
  `Papers.arxiv_2107_14536.genBinom`, `Papers.arxiv_2107_14536.linearTaylorForm`,
  `Papers.arxiv_2107_14536.linearTaylorBoxCount`: Watt fractional-difference counts and
  Arkhipov–Zhitkov Taylor linear forms.
- `Papers.arxiv_2107_14536.signCoeff`, `Papers.arxiv_2107_14536.singularSliceDomain`,
  `Papers.arxiv_2107_14536.singularSliceIntegrand`,
  `Papers.arxiv_2107_14536.singularSliceIntegral`,
  `Papers.arxiv_2107_14536.truncatedSingularSlice`,
  `Papers.arxiv_2107_14536.singularConstC`,
  `Papers.arxiv_2107_14536.singularIntegralFactor`: singular slice domain $\mathcal{U}$,
  untruncated and `[0, |\lambda_s|]`-truncated slice integrals $\Psi_0$ and $\Psi$, and singular
  integral constants $C(s, \theta; \boldsymbol{\lambda})$ and
  $\Omega(s, \theta; \boldsymbol{\lambda})$.

## Source correspondence

- `main.tex` (`\label{eq2.1.1}`–`\label{eq2.1.8}`,
  `\label{eq2.2.5}`–`\label{eq2.2.11}`, `\label{eq2.3.1}`–`\label{eq2.3.5}`,
  `\label{eq2.6.1}`, `\label{eq2.6.9}`, `\label{eq2.8.1}`).

## Formalization notes

See `README.md#formalization-notes` regarding the `[0, |\lambda_s|]` truncation formula
`(6.9)` versus the untruncated slice integral `singularSliceIntegral`.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators

/-! ### Generalized fractional polynomials and Diophantine counting functions -/

/-- Diagonal generalized polynomial $\mathcal{F}(\mathbf{x}) = \sum_{i=1}^s \lambda_i x_i^\theta$
for real exponent $\theta$, coefficients `lam : Fin s → ℝ`, and natural-number tuple
`x : Fin s → ℕ`. -/
noncomputable def fracPoly {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (x : Fin s → ℕ) : ℝ :=
  ∑ i : Fin s, lam i * (x i : ℝ) ^ θ

/-- Definitional unfolding of `fracPoly`. -/
theorem fracPoly_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (x : Fin s → ℕ) :
    fracPoly θ lam x = ∑ i : Fin s, lam i * (x i : ℝ) ^ θ := by rfl

/-- Membership in `Finset.Icc 1 ⌊P⌋₊` characterizes positive integers in $[1, P]$ for every real
$P$. -/
theorem mem_Icc_one_floor_iff {P : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊P⌋₊ ↔ (1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ P := by
  rw [Finset.mem_Icc]
  rcases lt_or_ge P 0 with hP | hP
  · rw [Nat.floor_of_nonpos hP.le]
    exact ⟨fun ⟨h1, h0⟩ ↦ absurd (h1.trans h0) (by decide),
      fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) (by linarith)⟩
  · rw [Nat.le_floor_iff hP]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩⟩

/-- Membership in `Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊` characterizes integers in $(P, 2P]$ for $P \ge 0$. -/
theorem mem_Ioc_floor_two_mul_iff {P : ℝ} (hP : 0 ≤ P) {n : ℕ} :
    n ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ↔ P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P := by
  rw [Finset.mem_Ioc, Nat.floor_lt hP, Nat.le_floor_iff (by positivity)]

/-- Homogeneous Diophantine box solution count
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda})$: the number of positive integer tuples
$\mathbf{x} \in ([1, P] \cap \mathbb{Z})^s$ satisfying $|\mathcal{F}(\mathbf{x})| < \tau$. -/
noncomputable def diophantineBoxCount {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (τ P : ℝ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
    fun x ↦ |fracPoly θ lam x| < τ).card

/-- Definitional unfolding of `diophantineBoxCount`. -/
theorem diophantineBoxCount_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (τ P : ℝ) :
    diophantineBoxCount θ lam τ P =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
        fun x ↦ |fracPoly θ lam x| < τ).card := by rfl

/-- Inhomogeneous Diophantine box solution count
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}, L)$: the number of positive integer tuples
$\mathbf{x} \in ([1, P] \cap \mathbb{Z})^s$ satisfying $|\mathcal{F}(\mathbf{x}) - L| < \tau$. -/
noncomputable def inhomogBoxCount {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (L τ P : ℝ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
    fun x ↦ |fracPoly θ lam x - L| < τ).card

/-- Definitional unfolding of `inhomogBoxCount`. -/
theorem inhomogBoxCount_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (L τ P : ℝ) :
    inhomogBoxCount θ lam L τ P =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
        fun x ↦ |fracPoly θ lam x - L| < τ).card := by rfl

@[simp, grind =]
theorem inhomogBoxCount_zero {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (τ P : ℝ) :
    inhomogBoxCount θ lam 0 τ P = diophantineBoxCount θ lam τ P := by
  simp [inhomogBoxCount_def, diophantineBoxCount_def]

/-- Positive-definite representation count $\rho_s(\tau, \nu; \boldsymbol{\lambda})$: the number of
positive integer tuples $\mathbf{x} \in \mathbb{N}_{\ge 1}^s$ satisfying
$|\mathcal{F}(\mathbf{x}) - \nu| < \tau$. -/
noncomputable def definiteRepCount {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (τ ν : ℝ) : ℕ :=
  {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - ν| < τ}.ncard

/-- Definitional unfolding of `definiteRepCount`. -/
theorem definiteRepCount_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (τ ν : ℝ) :
    definiteRepCount θ lam τ ν =
      {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - ν| < τ}.ncard := by rfl

/-- Natural height cutoff $P = 2 (\sum_{i=1}^s \lambda_i^{-1/\theta} + 1) \nu^{1/\theta}$ bounding
all positive integer solutions of $|\mathcal{F}(\mathbf{x}) - \nu| < \tau$ in the positive-definite
regime. -/
noncomputable def definiteCutoffP {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (ν : ℝ) : ℝ :=
  2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1) * ν ^ (1 / θ)

/-- Definitional unfolding of `definiteCutoffP`. -/
theorem definiteCutoffP_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (ν : ℝ) :
    definiteCutoffP θ lam ν =
      2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1) * ν ^ (1 / θ) := by rfl

/-! ### Fractional exponential sums, oscillatory approximations, and kernels -/

/-- Fractional-power exponential sum $f(\alpha; P) = \sum_{1 \le x \le P} e(\alpha x^\theta)$. -/
noncomputable def fracExpSum (θ P α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (α * (x : ℝ) ^ θ)

/-- Definitional unfolding of `fracExpSum`. -/
theorem fracExpSum_def (θ P α : ℝ) :
    fracExpSum θ P α = ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (α * (x : ℝ) ^ θ) := by rfl

@[simp, grind =]
theorem fracExpSum_of_lt_one {θ P : ℝ} (hP : P < 1) (α : ℝ) : fracExpSum θ P α = 0 := by
  have hfl : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr hP
  simp [fracExpSum_def, hfl]

/-- Conjugation symmetry $\overline{f(\alpha; P)} = f(-\alpha; P)$ of `fracExpSum`. -/
theorem star_fracExpSum (θ P α : ℝ) : star (fracExpSum θ P α) = fracExpSum θ P (-α) := by
  simp only [fracExpSum_def, star_sum, CircleMethod.star_stdExp, neg_mul]

/-- Dyadic fractional-power exponential sum
$g(\alpha; P) = \sum_{P < x \le 2P} e(\alpha x^\theta)$. -/
noncomputable def dyadicFracExpSum (θ P α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊, CircleMethod.stdExp (α * (x : ℝ) ^ θ)

/-- Definitional unfolding of `dyadicFracExpSum`. -/
theorem dyadicFracExpSum_def (θ P α : ℝ) :
    dyadicFracExpSum θ P α =
      ∑ x ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊, CircleMethod.stdExp (α * (x : ℝ) ^ θ) := by rfl

/-- Weighted fractional-power exponential sum
$f_{\mathfrak{a}}(\alpha; P) = \sum_{1 \le x \le P} \mathfrak{a}_x e(\alpha x^\theta)$. -/
noncomputable def weightedFracExpSum (θ : ℝ) (a : ℕ → ℂ) (P α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, a x * CircleMethod.stdExp (α * (x : ℝ) ^ θ)

/-- Definitional unfolding of `weightedFracExpSum`. -/
theorem weightedFracExpSum_def (θ : ℝ) (a : ℕ → ℂ) (P α : ℝ) :
    weightedFracExpSum θ a P α =
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, a x * CircleMethod.stdExp (α * (x : ℝ) ^ θ) := by rfl

@[simp, grind =]
theorem weightedFracExpSum_one (θ P α : ℝ) :
    weightedFracExpSum θ (fun _ ↦ 1) P α = fracExpSum θ P α := by
  simp [weightedFracExpSum_def, fracExpSum_def]

/-- Major-arc oscillatory integral approximation
$\upsilon(\alpha; P) = \int_0^P e(\alpha \gamma^\theta)\,d\gamma$. -/
noncomputable def oscApprox (θ P α : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..P, CircleMethod.stdExp (α * γ ^ θ)

/-- Definitional unfolding of `oscApprox`. -/
theorem oscApprox_def (θ P α : ℝ) :
    oscApprox θ P α = ∫ γ in (0 : ℝ)..P, CircleMethod.stdExp (α * γ ^ θ) := by rfl

/-- Normalized Fejér–sinc kernel $K(\alpha) = \mathrm{sinc}^2(\pi \alpha) =
\left(\frac{\sin(\pi\alpha)}{\pi\alpha}\right)^2$ (equal to $1$ at $\alpha = 0$). -/
noncomputable def fejerSincKernel (α : ℝ) : ℝ :=
  (Real.sinc (Real.pi * α)) ^ 2

/-- Definitional unfolding of `fejerSincKernel`. -/
theorem fejerSincKernel_def (α : ℝ) :
    fejerSincKernel α = (Real.sinc (Real.pi * α)) ^ 2 := by rfl

@[simp, grind =]
theorem fejerSincKernel_zero : fejerSincKernel 0 = 1 := by
  simp [fejerSincKernel_def]

@[simp, grind =]
theorem fejerSincKernel_neg (α : ℝ) : fejerSincKernel (-α) = fejerSincKernel α := by
  simp [fejerSincKernel_def, mul_neg]

/-- Nonnegativity $0 \le K(\alpha)$ of `fejerSincKernel`. -/
theorem fejerSincKernel_nonneg (α : ℝ) : 0 ≤ fejerSincKernel α :=
  sq_nonneg _

/-- Uniform upper bound $K(\alpha) \le 1$ on `fejerSincKernel`. -/
theorem fejerSincKernel_le_one (α : ℝ) : fejerSincKernel α ≤ 1 := by
  rw [fejerSincKernel_def, sq_le_one_iff_abs_le_one]
  exact Real.abs_sinc_le_one (Real.pi * α)

/-- Dilated Davenport–Heilbronn Fejér kernel $w_\eta(x) = \eta K(\eta x)$. -/
noncomputable def scaledFejerKernel (η x : ℝ) : ℝ :=
  η * fejerSincKernel (η * x)

/-- Definitional unfolding of `scaledFejerKernel`. -/
theorem scaledFejerKernel_def (η x : ℝ) :
    scaledFejerKernel η x = η * fejerSincKernel (η * x) := by rfl

@[simp, grind =]
theorem scaledFejerKernel_one (x : ℝ) : scaledFejerKernel 1 x = fejerSincKernel x := by
  simp [scaledFejerKernel_def]

/-- Tent function $\Lambda(x) = \max(0, 1 - |x|)$, the Fourier partner of `fejerSincKernel`. -/
noncomputable def tentKernel (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

/-- Definitional unfolding of `tentKernel`. -/
theorem tentKernel_def (x : ℝ) : tentKernel x = max 0 (1 - |x|) := by rfl

@[simp, grind =]
theorem tentKernel_zero : tentKernel 0 = 1 := by simp [tentKernel_def]

@[simp, grind =]
theorem tentKernel_neg (x : ℝ) : tentKernel (-x) = tentKernel x := by
  simp [tentKernel_def]

/-- Nonnegativity $0 \le \Lambda(x)$ of `tentKernel`. -/
theorem tentKernel_nonneg (x : ℝ) : 0 ≤ tentKernel x :=
  le_max_left 0 (1 - |x|)

/-- Open interval indicator $\chi_\tau(\xi) = 1$ if $|\xi| < \tau$ and $0$ otherwise. -/
noncomputable def boxIndicator (τ ξ : ℝ) : ℝ :=
  if |ξ| < τ then 1 else 0

/-- Definitional unfolding of `boxIndicator`. -/
theorem boxIndicator_def (τ ξ : ℝ) :
    boxIndicator τ ξ = if |ξ| < τ then 1 else 0 := by rfl

/-! ### Davenport–Heilbronn–Freeman arc dissection -/

/-- Major-arc exponent margin $\delta_0(\theta) = 4^{-\theta}$. -/
noncomputable def arcDelta0 (θ : ℝ) : ℝ :=
  (4 : ℝ) ^ (-θ)

/-- Definitional unfolding of `arcDelta0`. -/
theorem arcDelta0_def (θ : ℝ) : arcDelta0 θ = (4 : ℝ) ^ (-θ) := by rfl

/-- Positivity $0 < 4^{-\theta}$ of `arcDelta0`. -/
theorem arcDelta0_pos (θ : ℝ) : 0 < arcDelta0 θ := by
  rw [arcDelta0_def]; positivity

/-- Minor-to-trivial arc threshold exponent
$\omega(\theta) = \min\left(\frac{1 - \{\theta\}}{12}, 5^{-100\theta}\right)$. -/
noncomputable def arcOmega (θ : ℝ) : ℝ :=
  min ((1 - Int.fract θ) / 12) ((5 : ℝ) ^ (-100 * θ))

/-- Definitional unfolding of `arcOmega`. -/
theorem arcOmega_def (θ : ℝ) :
    arcOmega θ = min ((1 - Int.fract θ) / 12) ((5 : ℝ) ^ (-100 * θ)) := by rfl

/-- Positivity $0 < \omega(\theta)$ of `arcOmega` for every real $\theta$. -/
theorem arcOmega_pos (θ : ℝ) : 0 < arcOmega θ := by
  rw [arcOmega_def, lt_min_iff]
  have hlt : Int.fract θ < 1 := Int.fract_lt_one θ
  exact ⟨by linarith, by positivity⟩

/-- Major arc $\mathfrak{M} = \{\alpha \in \mathbb{R} : |\alpha| < P^{-\theta + \delta_0}\}$. -/
def majorArc (θ P : ℝ) : Set ℝ :=
  {α : ℝ | |α| < P ^ (-θ + arcDelta0 θ)}

/-- Definitional unfolding of `majorArc`. -/
theorem majorArc_def (θ P : ℝ) :
    majorArc θ P = {α : ℝ | |α| < P ^ (-θ + arcDelta0 θ)} := by rfl

/-- Minor arcs
$\mathfrak{m} = \{\alpha \in \mathbb{R} : P^{-\theta + \delta_0} \le |\alpha| < P^\omega\}$. -/
def minorArcs (θ P : ℝ) : Set ℝ :=
  {α : ℝ | P ^ (-θ + arcDelta0 θ) ≤ |α| ∧ |α| < P ^ (arcOmega θ)}

/-- Definitional unfolding of `minorArcs`. -/
theorem minorArcs_def (θ P : ℝ) :
    minorArcs θ P = {α : ℝ | P ^ (-θ + arcDelta0 θ) ≤ |α| ∧ |α| < P ^ (arcOmega θ)} := by rfl

/-- Positive minor arc $\mathfrak{m}^+ = [P^{-\theta + \delta_0}, P^\omega)$. -/
noncomputable def minorArcsPos (θ P : ℝ) : Set ℝ :=
  Set.Ico (P ^ (-θ + arcDelta0 θ)) (P ^ (arcOmega θ))

/-- Definitional unfolding of `minorArcsPos`. -/
theorem minorArcsPos_def (θ P : ℝ) :
    minorArcsPos θ P = Set.Ico (P ^ (-θ + arcDelta0 θ)) (P ^ (arcOmega θ)) := by rfl

/-- Negative minor arc $\mathfrak{m}^- = (-P^\omega, -P^{-\theta + \delta_0}]$. -/
noncomputable def minorArcsNeg (θ P : ℝ) : Set ℝ :=
  Set.Ioc (-(P ^ (arcOmega θ))) (-(P ^ (-θ + arcDelta0 θ)))

/-- Definitional unfolding of `minorArcsNeg`. -/
theorem minorArcsNeg_def (θ P : ℝ) :
    minorArcsNeg θ P = Set.Ioc (-(P ^ (arcOmega θ))) (-(P ^ (-θ + arcDelta0 θ))) := by rfl

/-- Trivial arcs $\mathfrak{t} = \{\alpha \in \mathbb{R} : P^\omega \le |\alpha|\}$. -/
def trivialArcs (θ P : ℝ) : Set ℝ :=
  {α : ℝ | P ^ (arcOmega θ) ≤ |α|}

/-- Definitional unfolding of `trivialArcs`. -/
theorem trivialArcs_def (θ P : ℝ) :
    trivialArcs θ P = {α : ℝ | P ^ (arcOmega θ) ≤ |α|} := by rfl

/-- Positive trivial arc $\mathfrak{t}^+ = [P^\omega, \infty)$. -/
noncomputable def trivialArcsPos (θ P : ℝ) : Set ℝ :=
  Set.Ici (P ^ (arcOmega θ))

/-- Definitional unfolding of `trivialArcsPos`. -/
theorem trivialArcsPos_def (θ P : ℝ) :
    trivialArcsPos θ P = Set.Ici (P ^ (arcOmega θ)) := by rfl

/-- Negative trivial arc $\mathfrak{t}^- = (-\infty, -P^\omega]$. -/
noncomputable def trivialArcsNeg (θ P : ℝ) : Set ℝ :=
  Set.Iic (-(P ^ (arcOmega θ)))

/-- Definitional unfolding of `trivialArcsNeg`. -/
theorem trivialArcsNeg_def (θ P : ℝ) :
    trivialArcsNeg θ P = Set.Iic (-(P ^ (arcOmega θ))) := by rfl

/-- Decomposition $\mathfrak{m} = \mathfrak{m}^+ \cup \mathfrak{m}^-$ for $P > 0$. -/
theorem minorArcs_eq_union {θ P : ℝ} (hP : 0 < P) :
    minorArcs θ P = minorArcsPos θ P ∪ minorArcsNeg θ P := by
  ext α
  simp only [minorArcs_def, minorArcsPos_def, minorArcsNeg_def, mem_ofPred_eq, mem_union, mem_Ico,
    mem_Ioc]
  have hpos : 0 < P ^ (-θ + arcDelta0 θ) := Real.rpow_pos_of_pos hP _
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg hα]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨_, h2⟩ ↦ absurd h2 (by linarith)⟩
  · rw [abs_of_neg hα]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩,
      fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd h1 (by linarith))
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Decomposition $\mathfrak{t} = \mathfrak{t}^+ \cup \mathfrak{t}^-$ for $P > 0$. -/
theorem trivialArcs_eq_union {θ P : ℝ} (hP : 0 < P) :
    trivialArcs θ P = trivialArcsPos θ P ∪ trivialArcsNeg θ P := by
  ext α
  simp only [trivialArcs_def, trivialArcsPos_def, trivialArcsNeg_def, mem_ofPred_eq, mem_union,
    mem_Ici, mem_Iic]
  have hpos : 0 < P ^ (arcOmega θ) := Real.rpow_pos_of_pos hP _
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg hα]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h2 ↦ absurd h2 (by linarith)⟩
  · rw [abs_of_neg hα]
    exact ⟨fun h ↦ Or.inr (by linarith),
      fun h ↦ h.elim (fun h1 ↦ absurd h1 (by linarith)) fun h2 ↦ by linarith⟩

/-- Exhaustion $\mathfrak{M} \cup \mathfrak{m} \cup \mathfrak{t} = \mathbb{R}$. -/
theorem majorArc_union_minorArcs_union_trivialArcs (θ P : ℝ) :
    majorArc θ P ∪ minorArcs θ P ∪ trivialArcs θ P = Set.univ := by
  ext α
  simp only [majorArc_def, minorArcs_def, trivialArcs_def, mem_union, mem_ofPred_eq, mem_univ,
    iff_true]
  rcases lt_or_ge |α| (P ^ (-θ + arcDelta0 θ)) with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_ge |α| (P ^ (arcOmega θ)) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2

/-! ### Watt fractional-difference counts and Arkhipov–Zhitkov Taylor linear forms -/

/-- Exponential sum $H(\alpha; I) = \sum_{x \in I} e(\alpha x^\theta)$ over a finite set of
integers $I \subset \mathbb{Z}$. -/
noncomputable def setFracExpSum (θ : ℝ) (I : Finset ℤ) (α : ℝ) : ℂ :=
  ∑ x ∈ I, CircleMethod.stdExp (α * (x : ℝ) ^ θ)

/-- Definitional unfolding of `setFracExpSum`. -/
theorem setFracExpSum_def (θ : ℝ) (I : Finset ℤ) (α : ℝ) :
    setFracExpSum θ I α = ∑ x ∈ I, CircleMethod.stdExp (α * (x : ℝ) ^ θ) := by rfl

/-- Paired exponential sum $H_{\mathcal{S}}(\alpha) = \sum_{(x, y) \in \mathcal{S}}
e(\alpha (x^\theta - y^\theta))$ over a finite lattice set $\mathcal{S} \subset \mathbb{Z}^2$. -/
noncomputable def pairFracExpSum (θ : ℝ) (S : Finset (ℤ × ℤ)) (α : ℝ) : ℂ :=
  ∑ p ∈ S, CircleMethod.stdExp (α * ((p.1 : ℝ) ^ θ - (p.2 : ℝ) ^ θ))

/-- Definitional unfolding of `pairFracExpSum`. -/
theorem pairFracExpSum_def (θ : ℝ) (S : Finset (ℤ × ℤ)) (α : ℝ) :
    pairFracExpSum θ S α =
      ∑ p ∈ S, CircleMethod.stdExp (α * ((p.1 : ℝ) ^ θ - (p.2 : ℝ) ^ θ)) := by rfl

/-- Watt fractional-difference solution count $V_t(I_1, I_2; \delta)$: the number of tuples
$(x_1, \dots, x_t, y_1, \dots, y_t) \in \mathbb{Z}^t \times \mathbb{Z}^t$ with $x_1, y_1 \in I_1$,
$x_i, y_i \in I_2$ for $i \ge 2$, and $|\sum_{i=1}^t (x_i^\theta - y_i^\theta)| < \delta$. -/
noncomputable def fracDiffCount (t : ℕ) (θ : ℝ) (I₁ I₂ : Finset ℤ) (δ : ℝ) : ℕ :=
  (((I₁ ×ˢ I₁) ×ˢ
      ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
        (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))).filter
    fun q ↦
      |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
          ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < δ).card

/-- Definitional unfolding of `fracDiffCount`. -/
theorem fracDiffCount_def (t : ℕ) (θ : ℝ) (I₁ I₂ : Finset ℤ) (δ : ℝ) :
    fracDiffCount t θ I₁ I₂ δ =
      (((I₁ ×ˢ I₁) ×ˢ
          ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
            (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))).filter
        fun q ↦
          |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
              ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < δ).card := by rfl

/-- Paired fractional-difference solution count $V_t(\mathcal{S}, I_2; \delta)$: the number of
tuples $((x_1, y_1), (x_2, \dots, x_t), (y_2, \dots, y_t))$ with $(x_1, y_1) \in \mathcal{S}$,
$x_i, y_i \in I_2$ for $i \ge 2$, and
$|x_1^\theta - y_1^\theta + \sum_{i=2}^t (x_i^\theta - y_i^\theta)| < \delta$. -/
noncomputable def pairFracDiffCount (t : ℕ) (θ : ℝ) (S : Finset (ℤ × ℤ)) (I₂ : Finset ℤ)
    (δ : ℝ) : ℕ :=
  ((S ×ˢ
      ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
        (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))).filter
    fun q ↦
      |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
          ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < δ).card

/-- Definitional unfolding of `pairFracDiffCount`. -/
theorem pairFracDiffCount_def (t : ℕ) (θ : ℝ) (S : Finset (ℤ × ℤ)) (I₂ : Finset ℤ) (δ : ℝ) :
    pairFracDiffCount t θ S I₂ δ =
      ((S ×ˢ
          ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
            (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))).filter
        fun q ↦
          |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
              ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < δ).card := by rfl

@[simp, grind =]
theorem pairFracDiffCount_product (t : ℕ) (θ : ℝ) (I₁ I₂ : Finset ℤ) (δ : ℝ) :
    pairFracDiffCount t θ (I₁ ×ˢ I₁) I₂ δ = fracDiffCount t θ I₁ I₂ δ := by rfl

/-- Generalized binomial coefficient $\binom{\theta}{j} =
\frac{\theta (\theta - 1) \cdots (\theta - j + 1)}{j!}$. -/
noncomputable def genBinom (θ : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (θ - (i : ℝ))) / (j.factorial : ℝ)

/-- Definitional unfolding of `genBinom`. -/
theorem genBinom_def (θ : ℝ) (j : ℕ) :
    genBinom θ j = (∏ i ∈ Finset.range j, (θ - (i : ℝ))) / (j.factorial : ℝ) := by rfl

@[simp, grind =]
theorem genBinom_zero (θ : ℝ) : genBinom θ 0 = 1 := by simp [genBinom_def]

@[simp, grind =]
theorem genBinom_one (θ : ℝ) : genBinom θ 1 = θ := by simp [genBinom_def]

/-- Arkhipov–Zhitkov Taylor linear form
$\mathcal{H}(h_1, \dots, h_k) = \sum_{j=1}^k \binom{\theta}{j} P^{\theta - j} h_j$. -/
noncomputable def linearTaylorForm (θ P : ℝ) (k : ℕ) (h : Fin k → ℤ) : ℝ :=
  ∑ j : Fin k, genBinom θ (j.val + 1) * P ^ (θ - ((j.val + 1 : ℕ) : ℝ)) * (h j : ℝ)

/-- Definitional unfolding of `linearTaylorForm`. -/
theorem linearTaylorForm_def (θ P : ℝ) (k : ℕ) (h : Fin k → ℤ) :
    linearTaylorForm θ P k h =
      ∑ j : Fin k, genBinom θ (j.val + 1) * P ^ (θ - ((j.val + 1 : ℕ) : ℝ)) * (h j : ℝ) := by rfl

/-- Arkhipov–Zhitkov box solution count $T(P)$: the number of integer tuples
$\mathbf{h} \in \mathbb{Z}^k$ satisfying $|h_j| \le t P^{j/2}$ for $1 \le j \le k$ and
$|\mathcal{H}(\mathbf{h})| \le 2t$. -/
noncomputable def linearTaylorBoxCount (θ P : ℝ) (k t : ℕ) : ℕ :=
  ((Fintype.piFinset fun j : Fin k ↦
      Finset.Icc (-⌊(t : ℝ) * P ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋)
        ⌊(t : ℝ) * P ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋).filter
    fun h ↦ |linearTaylorForm θ P k h| ≤ 2 * (t : ℝ)).card

/-- Definitional unfolding of `linearTaylorBoxCount`. -/
theorem linearTaylorBoxCount_def (θ P : ℝ) (k t : ℕ) :
    linearTaylorBoxCount θ P k t =
      ((Fintype.piFinset fun j : Fin k ↦
          Finset.Icc (-⌊(t : ℝ) * P ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋)
            ⌊(t : ℝ) * P ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋).filter
        fun h ↦ |linearTaylorForm θ P k h| ≤ 2 * (t : ℝ)).card := by rfl

/-! ### Singular slice domain, slice integrals, and singular constants -/

/-- Normalized sign $\sigma(x) = x / |x| \in \{\pm 1\}$ for nonzero real $x$. -/
noncomputable def signCoeff (x : ℝ) : ℝ :=
  x / |x|

/-- Definitional unfolding of `signCoeff`. -/
theorem signCoeff_def (x : ℝ) : signCoeff x = x / |x| := by rfl

@[simp, grind =]
theorem signCoeff_of_pos {x : ℝ} (hx : 0 < x) : signCoeff x = 1 := by
  rw [signCoeff_def, abs_of_pos hx, div_self hx.ne']

@[simp, grind =]
theorem signCoeff_of_neg {x : ℝ} (hx : x < 0) : signCoeff x = -1 := by
  rw [signCoeff_def, abs_of_neg hx]; field_simp [hx.ne]

/-- Unit-square identity $\sigma(x)^2 = 1$ for $x \ne 0$. -/
theorem signCoeff_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : signCoeff x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h]
  · simp [h]

/-- Unit absolute value $|\sigma(x)| = 1$ for $x \ne 0$. -/
theorem abs_signCoeff_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |signCoeff x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h]
  · simp [h]

/-- Polar decomposition $\sigma(x) |x| = x$ for every real $x$. -/
theorem signCoeff_mul_abs (x : ℝ) : signCoeff x * |x| = x := by
  by_cases hx : x = 0
  · simp [hx, signCoeff_def]
  · rw [signCoeff_def, div_mul_cancel₀ _ (abs_ne_zero.mpr hx)]

/-- Singular slice domain $\mathcal{U}(\widetilde{\beta}; \boldsymbol{\lambda}) \subseteq
\mathbb{R}^{s-1}$ consisting of $\boldsymbol{\beta} \in \prod_{i=1}^{s-1} [0, |\lambda_i|]$ such
that $\widetilde{\beta} - \sum_{i=1}^{s-1} \sigma_s \sigma_i \beta_i \in [0, |\lambda_s|]$. -/
def singularSliceDomain {s : ℕ} (lam : Fin s → ℝ) (βtilde : ℝ) : Set (Fin (s - 1) → ℝ) :=
  if hs : 1 ≤ s then
    let last : Fin s := ⟨s - 1, by omega⟩
    {β : Fin (s - 1) → ℝ |
      (∀ i : Fin (s - 1), β i ∈ Set.Icc 0 |lam ⟨i.val, by omega⟩|) ∧
      βtilde - ∑ i : Fin (s - 1),
          signCoeff (lam last) * signCoeff (lam ⟨i.val, by omega⟩) * β i ∈
        Set.Icc 0 |lam last|}
  else ∅

/-- Definitional unfolding of `singularSliceDomain` when `1 ≤ s`. -/
theorem singularSliceDomain_of_one_le {s : ℕ} (hs : 1 ≤ s) (lam : Fin s → ℝ) (βtilde : ℝ) :
    singularSliceDomain lam βtilde =
      {β : Fin (s - 1) → ℝ |
        (∀ i : Fin (s - 1), β i ∈ Set.Icc 0 |lam ⟨i.val, by omega⟩|) ∧
        βtilde - ∑ i : Fin (s - 1),
            signCoeff (lam ⟨s - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i ∈
          Set.Icc 0 |lam ⟨s - 1, by omega⟩|} := by
  simp [singularSliceDomain, hs]

/-- Integrand of the singular slice integral $\Psi_0(\widetilde{\beta})$. -/
noncomputable def singularSliceIntegrand {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (βtilde : ℝ)
    (β : Fin (s - 1) → ℝ) : ℝ :=
  if hs : 1 ≤ s then
    (βtilde - ∑ i : Fin (s - 1),
        signCoeff (lam ⟨s - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i) ^
      (1 / θ - 1) *
      (∏ i : Fin (s - 1), β i) ^ (1 / θ - 1)
  else 0

/-- Definitional unfolding of `singularSliceIntegrand` when `1 ≤ s`. -/
theorem singularSliceIntegrand_of_one_le {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (lam : Fin s → ℝ)
    (βtilde : ℝ) (β : Fin (s - 1) → ℝ) :
    singularSliceIntegrand θ lam βtilde β =
      (βtilde - ∑ i : Fin (s - 1),
          signCoeff (lam ⟨s - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i) ^
        (1 / θ - 1) *
        (∏ i : Fin (s - 1), β i) ^ (1 / θ - 1) := by
  simp [singularSliceIntegrand, hs]

/-- Untruncated singular slice integral $\Psi_0(\widetilde{\beta}) =
\int_{\mathcal{U}(\widetilde{\beta})}
(\widetilde{\beta} - \sum_{i=1}^{s-1} \sigma_s \sigma_i \beta_i)^{1/\theta - 1}
(\beta_1 \cdots \beta_{s-1})^{1/\theta - 1}\,d\boldsymbol{\beta}$. -/
noncomputable def singularSliceIntegral {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (βtilde : ℝ) : ℝ :=
  ∫ β in singularSliceDomain lam βtilde, singularSliceIntegrand θ lam βtilde β

/-- Definitional unfolding of `singularSliceIntegral`. -/
theorem singularSliceIntegral_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (βtilde : ℝ) :
    singularSliceIntegral θ lam βtilde =
      ∫ β in singularSliceDomain lam βtilde, singularSliceIntegrand θ lam βtilde β := by rfl

/-- Literally `[0, |\lambda_s|]`-truncated slice function $\Psi(\widetilde{\beta})$ as written in
equation `(6.9)` of `arXiv:2107.14536v1`. -/
noncomputable def truncatedSingularSlice {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (βtilde : ℝ) : ℝ :=
  if hs : 1 ≤ s then
    if βtilde ∈ Set.Icc 0 |lam ⟨s - 1, by omega⟩| then
      singularSliceIntegral θ lam βtilde
    else 0
  else 0

/-- Definitional unfolding of `truncatedSingularSlice` when `1 ≤ s`. -/
theorem truncatedSingularSlice_of_one_le {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (lam : Fin s → ℝ)
    (βtilde : ℝ) :
    truncatedSingularSlice θ lam βtilde =
      if βtilde ∈ Set.Icc 0 |lam ⟨s - 1, by omega⟩| then
        singularSliceIntegral θ lam βtilde
      else 0 := by
  simp [truncatedSingularSlice, hs]

/-- Singular integral constant $C(s, \theta; \boldsymbol{\lambda}) = \Psi_0(0)$. -/
noncomputable def singularConstC {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) : ℝ :=
  singularSliceIntegral θ lam 0

/-- Definitional unfolding of `singularConstC`. -/
theorem singularConstC_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) :
    singularConstC θ lam = singularSliceIntegral θ lam 0 := by rfl

/-- Leading singular integral factor $\Omega(s, \theta; \boldsymbol{\lambda}) =
(1/\theta)^s |\lambda_1 \cdots \lambda_s|^{-1/\theta} C(s, \theta; \boldsymbol{\lambda})$. -/
noncomputable def singularIntegralFactor {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) : ℝ :=
  (1 / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ)) * singularConstC θ lam

/-- Definitional unfolding of `singularIntegralFactor`. -/
theorem singularIntegralFactor_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) :
    singularIntegralFactor θ lam =
      (1 / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ)) * singularConstC θ lam := by rfl

end Papers.arxiv_2107_14536
