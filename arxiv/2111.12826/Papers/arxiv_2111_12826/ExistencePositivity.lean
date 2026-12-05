module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Pham Huy Dien, Dang Quang
   Long, "Numerical solution of a nonlinear functional integro-differential equation",
   arXiv:2111.12826, https://arxiv.org/abs/2111.12826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Numerical solution of a nonlinear functional integro-differential equation
- Authors: Dang Quang A, Pham Huy Dien, Dang Quang Long
- Source: arXiv:2111.12826 (arXiv:2111.12826v1), https://arxiv.org/abs/2111.12826
- Copyright: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0, Section 5).
- Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2111_12826.NavierGreen

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence, Uniqueness, and Positivity for Fourth-Order Functional Integro-Differential Equations

Operator formulation, bounded state-jet domains, Banach contraction fixed-point theory, existence
and uniqueness of classical $C^4([0, 1])$ solutions, and strict interior positivity for the
fourth-order nonlinear functional integro-differential boundary value problem
$$u^{(4)}(x) = f\Bigl(x, u(x), u(\varphi(x)), \int_0^1 k_0(x, t) u(t)\,dt,
  \int_0^1 k_1(x, t) u(\varphi(t))\,dt\Bigr)$$
with Navier boundary conditions $u(0) = u(1) = u''(0) = u''(1) = 0$ (and its non-homogeneous
boundary extension), formalized under standard Lean axioms for `arXiv:2111.12826v1`.

## Main declarations

* `Papers.arxiv_2111_12826.fredholmOp`, `Papers.arxiv_2111_12826.functionalFredholmOp`,
  `Papers.arxiv_2111_12826.kernelMaxNorm`: Fredholm integral operators $\mathcal{K}_0$,
  $\mathcal{K}_1$ and maximum $L^1$-kernel norms $K_0, K_1$, with parametric continuity
  (`continuousOn_fredholmOp`, `continuousOn_functionalFredholmOp`) and supremum bounds
  (`abs_fredholmOp_le`, `abs_functionalFredholmOp_le`, `abs_fredholmOp_navierGreenOp_le`,
  `abs_functionalFredholmOp_navierGreenOp_le`).
* `Papers.arxiv_2111_12826.fideRHS`, `Papers.arxiv_2111_12826.fideOperator`,
  `Papers.arxiv_2111_12826.fideInhomOperator`: nonlinear right-hand side and fixed-point operators
  $A$ on $C([0, 1])$ for homogeneous and non-homogeneous Navier boundary data.
* `Papers.arxiv_2111_12826.IsFIDESolution`, `Papers.arxiv_2111_12826.IsInhomFIDESolution`:
  classical $C^4([0, 1])$ solution predicates and equivalence with fixed points of $A$
  (`isFIDESolution_navierGreenOp_of_fixedPoint`, `eqOn_fideOperator_of_isFIDESolution`,
  `isInhomFIDESolution_navierGreenOp_add_poly_of_fixedPoint`,
  `eqOn_fideInhomOperator_of_isInhomFIDESolution`).
* `Papers.arxiv_2111_12826.domainDM`, `Papers.arxiv_2111_12826.posDomainDM`: compact convex
  state-jet domains $\mathcal{D}_M$ and $\mathcal{D}_M^+$, together with trajectory membership
  lemmas (`jet_mem_domainDM_of_bound`, `jet_navierGreenOp_mem_domainDM_of_bound`,
  `jet_mem_posDomainDM_of_nonneg_bound`, `jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound`).
* `Papers.arxiv_2111_12826.abs_fideOperator_sub_le`,
  `Papers.arxiv_2111_12826.exists_unique_fixedPoint_fideOperator`,
  `Papers.arxiv_2111_12826.fide_existence_uniqueness`,
  `Papers.arxiv_2111_12826.fide_positivity_existence_uniqueness`: operator contraction estimates,
  unique fixed points in $B[0, M]$ and $S_M$, existence and uniqueness of bounded classical
  solutions, and existence, uniqueness, and strict interior positivity of positive solutions.
* `Papers.arxiv_2111_12826.literalPosDomainDM`,
  `Papers.arxiv_2111_12826.literalPosDomainDM_counterexample`: formalization of the literal
  index-shifted domain from `\eqref{eq:A10}` and a Lean-verified counterexample refuting positivity
  on that literal domain.

## Source correspondence

* `ADL2Archive.tex`, Section 1:
  * `\eqref{eq3}` (lines 127–133): `IsFIDESolution`.
* `ADL2Archive.tex`, Section 2:
  * Lines 163–194 (`\mathcal{K}_0, \mathcal{K}_1`, `\eqref{eq4}`, `\eqref{eq8}`): `fredholmOp`,
    `functionalFredholmOp`, `fideRHS`, `fideOperator`.
  * Lines 197–205 (`\eqref{eq9}`, equivalence between fixed points of $A$ and BVP solutions):
    `isFIDESolution_navierGreenOp_of_fixedPoint`, `eqOn_fideOperator_of_isFIDESolution`.
  * `\eqref{eq10}` (lines 209–215): `kernelMaxNorm`, `integral_abs_le_kernelMaxNorm`.
  * `\eqref{eq12}` (lines 221–226): `domainDM`, `isCompact_domainDM`, `convex_domainDM`.
  * `\label{thm1}` (lines 232–258): `abs_fideOperator_le_of_bound`, `abs_fideOperator_sub_le`,
    `exists_unique_fixedPoint_fideOperator`, `fide_existence_uniqueness`.
  * `\eqref{eq:A10}` and `\label{thm2}` (lines 260–280): `posDomainDM`,
    `exists_unique_nonneg_fixedPoint_fideOperator`, `fide_positivity_existence_uniqueness`.
* `ADL2Archive.tex`, Section 3:
  * Remark 1 (lines 354–382, non-homogeneous Navier boundary conditions): `IsInhomFIDESolution`,
    `fideInhomOperator`, `isInhomFIDESolution_navierGreenOp_add_poly_of_fixedPoint`,
    `eqOn_fideInhomOperator_of_isInhomFIDESolution`.

## Formalization Notes

* In `\label{thm1}` condition `(ii)` (`ADL2Archive.tex`, line 237), the displayed Lipschitz
  inequality varies the first coordinate across two points (`x_1, x_2`) without an `|x_2 - x_1|`
  term on the right-hand side (and prints a stray bar `|L_3`), which if read literally would force
  $f$ to be independent of $x$. Both the proof of `\label{thm1}` (lines 253–256) and all examples
  in Section 4 evaluate $f$ at a common point $x \in [0, 1]$; requiring the Lipschitz inequality at
  each fixed $x$ strictly weakens the hypothesis (`fide_existence_uniqueness` therefore generalizes
  the literal two-point hypothesis).
* In `\eqref{eq:A10}` (`ADL2Archive.tex`, lines 263–264), $\mathcal{D}_M^+$ is printed with shifted
  kernel-norm indices $|v| \le M_0 K_1 M$ and $|z| \le M_0 K_2 M$ ($K_2$ is undefined in the
  preprint) rather than $|v| \le M_0 K_0 M$ and $|z| \le M_0 K_1 M$. With the literal domain
  (`literalPosDomainDM`), every hypothesis of `\label{thm2}` holds for $k_0 = 1$, $k_1 = k_2 = 0$,
  $\varphi = \mathrm{id}$, $M = 1$, $L_0 = L_1 = L_2 = L_3 = 0$, and $f(x, u, y, v, z) = 1 + 240 v$,
  yet no nonnegative classical solution exists because the unique solution satisfies
  $u(1 / 2) = -5 / 384 < 0$ (`not_exists_nonneg_isFIDESolution_of_literalPosDomainDM`,
  `literalPosDomainDM_counterexample`). `posDomainDM` uses the intended kernel bounds $K_0, K_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_12826

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal

/-! ### Part 1: Fredholm integral operators, kernel norms, and the nonlinear operator `A` -/

/-- Standard Fredholm integral operator `(𝒦₀ u)(x) = ∫ t in 0..1, k₀ (x, t) * u t`. -/
def fredholmOp (k₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, k₀ (x, t) * u t

theorem fredholmOp_def (k₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fredholmOp k₀ u x = ∫ t in (0 : ℝ)..1, k₀ (x, t) * u t := by rfl

@[simp, grind =] theorem fredholmOp_zero (k₀ : ℝ × ℝ → ℝ) (x : ℝ) :
    fredholmOp k₀ 0 x = 0 := by
  simp [fredholmOp_def]

@[simp, grind =] theorem fredholmOp_zero_kernel (u : ℝ → ℝ) (x : ℝ) :
    fredholmOp 0 u x = 0 := by
  simp [fredholmOp_def]

@[simp, grind =] theorem fredholmOp_smul (k₀ : ℝ × ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fredholmOp k₀ (c • u) x = c * fredholmOp k₀ u x := by
  simp only [fredholmOp_def, Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

@[simp, grind =] theorem fredholmOp_neg (k₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fredholmOp k₀ (-u) x = -fredholmOp k₀ u x := by
  simpa using fredholmOp_smul k₀ (-1 : ℝ) u x

/-- Congruence of `fredholmOp` under equality of input functions on `[0, 1]`. -/
theorem fredholmOp_congr_eqOn {k₀ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : EqOn u₁ u₂ (Icc 0 1)) (x : ℝ) :
    fredholmOp k₀ u₁ x = fredholmOp k₀ u₂ x := by
  rw [fredholmOp_def, fredholmOp_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [hu ht]

private lemma continuousOn_slice_right {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ContinuousOn (fun t ↦ k (x, t)) (Icc 0 1) :=
  hk.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht⟩

private lemma intervalIntegrable_kernel_mul {k : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    IntervalIntegrable (fun t ↦ k (x, t) * u t) volume 0 1 :=
  (((continuousOn_slice_right hk hx).mul hu).mono
    (uIcc_of_le zero_le_one).subset).intervalIntegrable

/-- Linearity of `fredholmOp` under addition for kernels and inputs continuous on `[0, 1]`. -/
theorem fredholmOp_add {k₀ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (h₁ : ContinuousOn u₁ (Icc 0 1)) (h₂ : ContinuousOn u₂ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    fredholmOp k₀ (u₁ + u₂) x = fredholmOp k₀ u₁ x + fredholmOp k₀ u₂ x := by
  simp only [fredholmOp_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_kernel_mul hk₀ h₁ hx)
    (intervalIntegrable_kernel_mul hk₀ h₂ hx)

/-- Linearity of `fredholmOp` under subtraction for kernels and inputs continuous on `[0, 1]`. -/
theorem fredholmOp_sub {k₀ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (h₁ : ContinuousOn u₁ (Icc 0 1)) (h₂ : ContinuousOn u₂ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    fredholmOp k₀ (u₁ - u₂) x = fredholmOp k₀ u₁ x - fredholmOp k₀ u₂ x := by
  simp only [fredholmOp_def, Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_kernel_mul hk₀ h₁ hx)
    (intervalIntegrable_kernel_mul hk₀ h₂ hx)

/-- Parametric continuity of `fredholmOp k₀ u` on `[0, 1]` when `k₀` is continuous on
`[0, 1] × [0, 1]` and `u` is continuous on `[0, 1]`. -/
theorem continuousOn_fredholmOp {k₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1)) (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (fredholmOp k₀ u) (Icc 0 1) := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let F : ℝ × ℝ → ℝ := fun p ↦ k₀ p * u p.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_cont : ContinuousOn F K := hk₀.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hF_unif : UniformContinuousOn F K := hK.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq, fredholmOp_def, fredholmOp_def,
    ← intervalIntegral.integral_sub (intervalIntegrable_kernel_mul hk₀ hu hx')
      (intervalIntegrable_kernel_mul hk₀ hu hx)]
  have hslice_sub : ContinuousOn (fun t ↦ k₀ (x', t) * u t - k₀ (x, t) * u t) (Icc 0 1) :=
    ((continuousOn_slice_right hk₀ hx').mul hu).sub ((continuousOn_slice_right hk₀ hx).mul hu)
  have habs_int : |∫ t in (0 : ℝ)..1, (k₀ (x', t) * u t - k₀ (x, t) * u t)| ≤
      ∫ t in (0 : ℝ)..1, |k₀ (x', t) * u t - k₀ (x, t) * u t| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun t ↦ k₀ (x', t) * u t - k₀ (x, t) * u t) zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, |k₀ (x', t) * u t - k₀ (x, t) * u t|) ≤
      ∫ _ in (0 : ℝ)..1, (ε / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hslice_sub.abs.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
      intervalIntegrable_const fun t ht ↦ ?_
    have hpt_dist : dist (x', t) (x, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    exact (hδ (x', t) ⟨hx', ht⟩ (x, t) ⟨hx, ht⟩ hpt_dist).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Functional Fredholm integral operator `(𝒦₁ u)(x) = ∫ t in 0..1, k₁ (x, t) * u (φ t)`. -/
def functionalFredholmOp (k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, k₁ (x, t) * u (φ t)

theorem functionalFredholmOp_def (k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) (x : ℝ) :
    functionalFredholmOp k₁ φ u x = ∫ t in (0 : ℝ)..1, k₁ (x, t) * u (φ t) := by rfl

/-- Composition identity expressing `functionalFredholmOp` via `fredholmOp` applied to `u ∘ φ`. -/
theorem functionalFredholmOp_eq_fredholmOp_comp (k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) :
    functionalFredholmOp k₁ φ u = fredholmOp k₁ (u ∘ φ) := by rfl

@[simp, grind =] theorem functionalFredholmOp_zero (k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    functionalFredholmOp k₁ φ 0 x = 0 := by
  simp [functionalFredholmOp_def]

@[simp, grind =] theorem functionalFredholmOp_zero_kernel (φ u : ℝ → ℝ) (x : ℝ) :
    functionalFredholmOp 0 φ u x = 0 := by
  simp [functionalFredholmOp_def]

@[simp, grind =] theorem functionalFredholmOp_smul (k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (u : ℝ → ℝ) (x : ℝ) :
    functionalFredholmOp k₁ φ (c • u) x = c * functionalFredholmOp k₁ φ u x := by
  rw [functionalFredholmOp_eq_fredholmOp_comp]
  exact fredholmOp_smul k₁ c (u ∘ φ) x

@[simp, grind =] theorem functionalFredholmOp_neg (k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) (x : ℝ) :
    functionalFredholmOp k₁ φ (-u) x = -functionalFredholmOp k₁ φ u x := by
  simpa using functionalFredholmOp_smul k₁ φ (-1 : ℝ) u x

/-- Congruence of `functionalFredholmOp` when `φ` maps `[0, 1]` into `[0, 1]` and `u₁, u₂` agree
on `[0, 1]`. -/
theorem functionalFredholmOp_congr_eqOn {k₁ : ℝ × ℝ → ℝ} {φ u₁ u₂ : ℝ → ℝ}
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hu : EqOn u₁ u₂ (Icc 0 1)) (x : ℝ) :
    functionalFredholmOp k₁ φ u₁ x = functionalFredholmOp k₁ φ u₂ x :=
  fredholmOp_congr_eqOn (fun _ ht ↦ hu (hφ_maps ht)) x

/-- Linearity of `functionalFredholmOp` under addition on `[0, 1]`. -/
theorem functionalFredholmOp_add {k₁ : ℝ × ℝ → ℝ} {φ u₁ u₂ : ℝ → ℝ}
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (h₁ : ContinuousOn u₁ (Icc 0 1)) (h₂ : ContinuousOn u₂ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    functionalFredholmOp k₁ φ (u₁ + u₂) x =
      functionalFredholmOp k₁ φ u₁ x + functionalFredholmOp k₁ φ u₂ x :=
  fredholmOp_add hk₁ (h₁.comp hφ_cont hφ_maps) (h₂.comp hφ_cont hφ_maps) hx

/-- Linearity of `functionalFredholmOp` under subtraction on `[0, 1]`. -/
theorem functionalFredholmOp_sub {k₁ : ℝ × ℝ → ℝ} {φ u₁ u₂ : ℝ → ℝ}
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (h₁ : ContinuousOn u₁ (Icc 0 1)) (h₂ : ContinuousOn u₂ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    functionalFredholmOp k₁ φ (u₁ - u₂) x =
      functionalFredholmOp k₁ φ u₁ x - functionalFredholmOp k₁ φ u₂ x :=
  fredholmOp_sub hk₁ (h₁.comp hφ_cont hφ_maps) (h₂.comp hφ_cont hφ_maps) hx

/-- Parametric continuity of `functionalFredholmOp k₁ φ u` on `[0, 1]`. -/
theorem continuousOn_functionalFredholmOp {k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (functionalFredholmOp k₁ φ u) (Icc 0 1) :=
  continuousOn_fredholmOp hk₁ (hu.comp hφ_cont hφ_maps)

/-- Maximum `L¹`-kernel norm `K = sup_{x ∈ [0, 1]} ∫ s in 0..1, |k (x, s)|`. -/
def kernelMaxNorm (k : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ ∫ s in (0 : ℝ)..1, |k (x, s)|) '' Icc 0 1)

theorem kernelMaxNorm_def (k : ℝ × ℝ → ℝ) :
    kernelMaxNorm k = sSup ((fun x ↦ ∫ s in (0 : ℝ)..1, |k (x, s)|) '' Icc 0 1) := by rfl

@[simp, grind =] theorem kernelMaxNorm_zero : kernelMaxNorm 0 = 0 := by
  rw [kernelMaxNorm_def]
  have himg : ((fun x ↦ ∫ s in (0 : ℝ)..1, |(0 : ℝ × ℝ → ℝ) (x, s)|) '' Icc 0 1) = {0} := by
    ext y
    simp only [mem_image, Pi.zero_apply, abs_zero, intervalIntegral.integral_zero,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Nonnegativity `0 ≤ kernelMaxNorm k` for any kernel `k`. -/
theorem kernelMaxNorm_nonneg (k : ℝ × ℝ → ℝ) : 0 ≤ kernelMaxNorm k := by
  rw [kernelMaxNorm_def]
  by_cases hbdd : BddAbove ((fun x ↦ ∫ s in (0 : ℝ)..1, |k (x, s)|) '' Icc 0 1)
  · have h0_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |k (0, s)| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    exact h0_nn.trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise `L¹`-kernel bound `∫ s in 0..1, |k (x, s)| ≤ kernelMaxNorm k` for continuous `k` on
`[0, 1] × [0, 1]` and `x ∈ [0, 1]`. -/
theorem integral_abs_le_kernelMaxNorm {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..1, |k (x, s)|) ≤ kernelMaxNorm k := by
  rw [kernelMaxNorm_def]
  have hcont : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..1, |k (y, s)|) (Icc 0 1) := by
    have heq : (fun y ↦ ∫ s in (0 : ℝ)..1, |k (y, s)|) =
        fredholmOp (fun p ↦ |k p|) (fun _ ↦ 1) := by
      ext y; simp [fredholmOp_def]
    rw [heq]
    exact continuousOn_fredholmOp hk.abs continuousOn_const
  have hbdd : BddAbove ((fun y ↦ ∫ s in (0 : ℝ)..1, |k (y, s)|) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Supremum-norm bound `|fredholmOp k₀ u x| ≤ kernelMaxNorm k₀ * B` when `|u| ≤ B` on `[0, 1]`. -/
theorem abs_fredholmOp_le {k₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {B : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    (hB : ∀ t ∈ Icc 0 1, |u t| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |fredholmOp k₀ u x| ≤ kernelMaxNorm k₀ * B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (u 0)).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hslice : ContinuousOn (fun t ↦ k₀ (x, t)) (Icc 0 1) := continuousOn_slice_right hk₀ hx
  rw [fredholmOp_def]
  have habs_int : |∫ t in (0 : ℝ)..1, k₀ (x, t) * u t| ≤
      ∫ t in (0 : ℝ)..1, |k₀ (x, t) * u t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ k₀ (x, t) * u t) zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, |k₀ (x, t) * u t|) ≤
      ∫ t in (0 : ℝ)..1, |k₀ (x, t)| * B := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hslice.mul hu).abs.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable)
      ((hslice.abs.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable.mul_const B)
      fun t ht ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB t ht) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hmono
  calc |∫ t in (0 : ℝ)..1, k₀ (x, t) * u t|
      ≤ (∫ t in (0 : ℝ)..1, |k₀ (x, t)|) * B := habs_int.trans hmono
    _ ≤ kernelMaxNorm k₀ * B :=
      mul_le_mul_of_nonneg_right (integral_abs_le_kernelMaxNorm hk₀ hx) hB_nn

/-- Supremum-norm bound `|functionalFredholmOp k₁ φ u x| ≤ kernelMaxNorm k₁ * B` when `φ` maps
`[0, 1]` into `[0, 1]` and `|u| ≤ B` on `[0, 1]`. -/
theorem abs_functionalFredholmOp_le {k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} {B : ℝ}
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : ContinuousOn u (Icc 0 1))
    (hB : ∀ t ∈ Icc 0 1, |u t| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |functionalFredholmOp k₁ φ u x| ≤ kernelMaxNorm k₁ * B :=
  abs_fredholmOp_le hk₁ (hu.comp hφ_cont hφ_maps) (fun t ht ↦ hB (φ t) (hφ_maps ht)) hx

/-- Composite operator bound `|fredholmOp k₀ (navierGreenOp ψ) x| ≤ M₀ * K₀ * B` for `|ψ| ≤ B` on
`[0, 1]`. -/
theorem abs_fredholmOp_navierGreenOp_le {k₀ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {B : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1)) (hψ : ContinuousOn ψ (Icc 0 1))
    (hB : ∀ s ∈ Icc 0 1, |ψ s| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |fredholmOp k₀ (navierGreenOp ψ) x| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * B := by
  have hle := abs_fredholmOp_le hk₀ (continuousOn_navierGreenOp hψ)
    (fun t ht ↦ abs_navierGreenOp_le hψ hB ht) hx
  linarith

/-- Composite operator bound `|functionalFredholmOp k₁ φ (navierGreenOp ψ) x| ≤ M₀ * K₁ * B` for
`|ψ| ≤ B` on `[0, 1]`. -/
theorem abs_functionalFredholmOp_navierGreenOp_le {k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {B : ℝ}
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hψ : ContinuousOn ψ (Icc 0 1)) (hB : ∀ s ∈ Icc 0 1, |ψ s| ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |functionalFredholmOp k₁ φ (navierGreenOp ψ) x| ≤
      navierGreenMaxNorm * kernelMaxNorm k₁ * B := by
  have hle := abs_functionalFredholmOp_le hk₁ hφ_cont hφ_maps (continuousOn_navierGreenOp hψ)
    (fun t ht ↦ abs_navierGreenOp_le hψ hB ht) hx
  linarith

/-- Nonlinear functional integro-differential right-hand side
`f (x, u x, u (φ x), (𝒦₀ u) x, (𝒦₁ u) x)`. -/
def fideRHS (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x, u x, u (φ x), fredholmOp k₀ u x, functionalFredholmOp k₁ φ u x)

theorem fideRHS_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ u : ℝ → ℝ) (x : ℝ) :
    fideRHS f k₀ k₁ φ u x =
      f (x, u x, u (φ x), fredholmOp k₀ u x, functionalFredholmOp k₁ φ u x) := by rfl

@[simp, grind =] theorem fideRHS_zero (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) :
    fideRHS f k₀ k₁ φ 0 x = f (x, 0, 0, 0, 0) := by
  simp [fideRHS_def]

/-- Congruence of `fideRHS` on `[0, 1]` when `φ` maps `[0, 1]` into `[0, 1]` and `u₁, u₂` agree on
`[0, 1]`. -/
theorem fideRHS_congr_eqOn {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ}
    {φ u₁ u₂ : ℝ → ℝ} (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hu : EqOn u₁ u₂ (Icc 0 1)) :
    EqOn (fideRHS f k₀ k₁ φ u₁) (fideRHS f k₀ k₁ φ u₂) (Icc 0 1) := fun x hx ↦ by
  rw [fideRHS_def, fideRHS_def, hu hx, hu (hφ_maps hx), fredholmOp_congr_eqOn hu x,
    functionalFredholmOp_congr_eqOn hφ_maps hu x]

/-- Fixed-point operator `(A ψ)(x) = fideRHS f k₀ k₁ φ (navierGreenOp ψ) x` associated with the
homogeneous Navier functional integro-differential boundary value problem. -/
def fideOperator (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  fideRHS f k₀ k₁ φ (navierGreenOp ψ) x

theorem fideOperator_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ ψ : ℝ → ℝ) (x : ℝ) :
    fideOperator f k₀ k₁ φ ψ x = fideRHS f k₀ k₁ φ (navierGreenOp ψ) x := by rfl

@[simp, grind =] theorem fideOperator_zero (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) :
    fideOperator f k₀ k₁ φ 0 x = f (x, 0, 0, 0, 0) := by
  have hzero : navierGreenOp 0 = 0 := funext navierGreenOp_zero
  rw [fideOperator_def, hzero, fideRHS_zero]

/-- Congruence of `fideOperator` under equality of load functions `ψ₁, ψ₂` on `[0, 1]`. -/
theorem fideOperator_congr_eqOn {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ}
    {φ ψ₁ ψ₂ : ℝ → ℝ} (hψ : EqOn ψ₁ ψ₂ (Icc 0 1)) (x : ℝ) :
    fideOperator f k₀ k₁ φ ψ₁ x = fideOperator f k₀ k₁ φ ψ₂ x := by
  have hu : navierGreenOp ψ₁ = navierGreenOp ψ₂ := funext (navierGreenOp_congr_eqOn hψ)
  rw [fideOperator_def, fideOperator_def, hu]

/-- Fixed-point operator associated with the non-homogeneous Navier functional
integro-differential boundary value problem via `navierBoundaryPoly c₁ c₂ c₃ c₄`. -/
def fideInhomOperator (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  fideRHS f k₀ k₁ φ (fun t ↦ navierGreenOp ψ t + navierBoundaryPoly c₁ c₂ c₃ c₄ t) x

theorem fideInhomOperator_def (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ) :
    fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ ψ x =
      fideRHS f k₀ k₁ φ (fun t ↦ navierGreenOp ψ t + navierBoundaryPoly c₁ c₂ c₃ c₄ t) x := by
  rfl

@[simp, grind =] theorem fideInhomOperator_zero_params (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ) :
    fideInhomOperator 0 0 0 0 f k₀ k₁ φ ψ x = fideOperator f k₀ k₁ φ ψ x := by
  simp [fideInhomOperator_def, fideOperator_def]

/-- Congruence of `fideInhomOperator` under equality of load functions `ψ₁, ψ₂` on `[0, 1]`. -/
theorem fideInhomOperator_congr_eqOn {c₁ c₂ c₃ c₄ : ℝ} {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} (hψ : EqOn ψ₁ ψ₂ (Icc 0 1)) (x : ℝ) :
    fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ ψ₁ x =
      fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ ψ₂ x := by
  have hu : navierGreenOp ψ₁ = navierGreenOp ψ₂ := funext (navierGreenOp_congr_eqOn hψ)
  rw [fideInhomOperator_def, fideInhomOperator_def, hu]

/-! ### Part 2: Classical FIDE BVP predicates and operator fixed-point equivalence -/

/-- Classical `C⁴([0, 1])` solution predicate for the homogeneous Navier functional
integro-differential boundary value problem `u⁽⁴⁾(x) = fideRHS f k₀ k₁ φ u x` on `[0, 1]` with
`u(0) = u(1) = u''(0) = u''(1) = 0`. -/
def IsFIDESolution (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧
    u 0 = 0 ∧ u 1 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
    ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = fideRHS f k₀ k₁ φ u x

@[simp, grind =] theorem isFIDESolution_iff {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} :
    IsFIDESolution f k₀ k₁ φ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧
        u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = fideRHS f k₀ k₁ φ u x := by rfl

/-- Reformulation of `IsFIDESolution` via `IsLinearNavierSolution` with load `fideRHS`. -/
theorem isFIDESolution_iff_isLinearNavierSolution {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} :
    IsFIDESolution f k₀ k₁ φ u ↔ IsLinearNavierSolution (fideRHS f k₀ k₁ φ u) u := by
  rw [isFIDESolution_iff, isLinearNavierSolution_iff]

/-- Transfer of `IsFIDESolution` across functions agreeing on `[0, 1]`. -/
theorem IsFIDESolution.congr_eqOn {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ}
    {φ u₁ u₂ : ℝ → ℝ} (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : EqOn u₁ u₂ (Icc 0 1)) (h : IsFIDESolution f k₀ k₁ φ u₁) :
    IsFIDESolution f k₀ k₁ φ u₂ := by
  rw [isFIDESolution_iff_isLinearNavierSolution] at h ⊢
  exact h.congr_eqOn (fideRHS_congr_eqOn hφ_maps hu) hu

/-- Classical `C⁴([0, 1])` solution predicate for the non-homogeneous Navier functional
integro-differential boundary value problem `u⁽⁴⁾(x) = fideRHS f k₀ k₁ φ u x` on `[0, 1]` with
`u(0) = c₁`, `u(1) = c₂`, `u''(0) = c₃`, `u''(1) = c₄`. -/
def IsInhomFIDESolution (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧
    u 0 = c₁ ∧ u 1 = c₂ ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = c₃ ∧
    iteratedDerivWithin 2 u (Icc 0 1) 1 = c₄ ∧
    ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = fideRHS f k₀ k₁ φ u x

@[simp, grind =] theorem isInhomFIDESolution_iff {c₁ c₂ c₃ c₄ : ℝ}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} :
    IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧
        u 0 = c₁ ∧ u 1 = c₂ ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = c₃ ∧
        iteratedDerivWithin 2 u (Icc 0 1) 1 = c₄ ∧
        ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = fideRHS f k₀ k₁ φ u x := by rfl

/-- With zero boundary values, `IsInhomFIDESolution` reduces to `IsFIDESolution`. -/
theorem isInhomFIDESolution_zero_iff {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} :
    IsInhomFIDESolution 0 0 0 0 f k₀ k₁ φ u ↔ IsFIDESolution f k₀ k₁ φ u := by rfl

/-- Reformulation of `IsInhomFIDESolution` via `IsInhomLinearNavierSolution`. -/
theorem isInhomFIDESolution_iff_isInhomLinearNavierSolution {c₁ c₂ c₃ c₄ : ℝ}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} :
    IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ u ↔
      IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ (fideRHS f k₀ k₁ φ u) u := by
  rw [isInhomFIDESolution_iff, isInhomLinearNavierSolution_iff]

/-- Transfer of `IsInhomFIDESolution` across functions agreeing on `[0, 1]`. -/
theorem IsInhomFIDESolution.congr_eqOn {c₁ c₂ c₃ c₄ : ℝ}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u₁ u₂ : ℝ → ℝ}
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hu : EqOn u₁ u₂ (Icc 0 1))
    (h : IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ u₁) :
    IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ u₂ := by
  rw [isInhomFIDESolution_iff_isInhomLinearNavierSolution] at h ⊢
  exact h.congr_eqOn (fideRHS_congr_eqOn hφ_maps hu) hu

/-- Forward fixed-point reduction: if `ψ` is continuous on `[0, 1]` and satisfies `A ψ = ψ` on
`[0, 1]`, then `navierGreenOp ψ` solves `IsFIDESolution f k₀ k₁ φ`. -/
theorem isFIDESolution_navierGreenOp_of_fixedPoint
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1))
    (hfp : EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1)) :
    IsFIDESolution f k₀ k₁ φ (navierGreenOp ψ) := by
  rw [isFIDESolution_iff_isLinearNavierSolution]
  exact (isLinearNavierSolution_navierGreenOp hψ).congr_eqOn hfp.symm (eqOn_refl _ _)

/-- Converse fixed-point reduction: if `φ` maps `[0, 1]` into `[0, 1]` and `u` solves
`IsFIDESolution f k₀ k₁ φ u`, then `ψ := fideRHS f k₀ k₁ φ u` is continuous on `[0, 1]`,
`u` agrees with `navierGreenOp ψ` on `[0, 1]`, and `A ψ = ψ` on `[0, 1]`. -/
theorem eqOn_fideOperator_of_isFIDESolution
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : IsFIDESolution f k₀ k₁ φ u) :
    ContinuousOn (fideRHS f k₀ k₁ φ u) (Icc 0 1) ∧
      EqOn u (navierGreenOp (fideRHS f k₀ k₁ φ u)) (Icc 0 1) ∧
      EqOn (fideOperator f k₀ k₁ φ (fideRHS f k₀ k₁ φ u)) (fideRHS f k₀ k₁ φ u) (Icc 0 1) := by
  have hlin : IsLinearNavierSolution (fideRHS f k₀ k₁ φ u) u :=
    isFIDESolution_iff_isLinearNavierSolution.mp hu
  rw [isFIDESolution_iff] at hu
  rcases hu with ⟨hu_cd, -, -, -, -, hd4⟩
  have hψ_cont : ContinuousOn (fideRHS f k₀ k₁ φ u) (Icc 0 1) :=
    (hu_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).congr
      fun x hx ↦ (hd4 x hx).symm
  have hu_eq : EqOn u (navierGreenOp (fideRHS f k₀ k₁ φ u)) (Icc 0 1) :=
    hlin.eqOn_navierGreenOp hψ_cont
  refine ⟨hψ_cont, hu_eq, fun x hx ↦ ?_⟩
  rw [fideOperator_def]
  exact fideRHS_congr_eqOn hφ_maps hu_eq.symm hx

/-- Forward fixed-point reduction for non-homogeneous Navier boundary conditions: if `ψ` is
continuous on `[0, 1]` and satisfies `fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ ψ = ψ` on `[0, 1]`,
then `x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x` solves
`IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ`. -/
theorem isInhomFIDESolution_navierGreenOp_add_poly_of_fixedPoint
    {c₁ c₂ c₃ c₄ : ℝ} {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1))
    (hfp : EqOn (fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ ψ) ψ (Icc 0 1)) :
    IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ
      (fun x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x) := by
  rw [isInhomFIDESolution_iff_isInhomLinearNavierSolution]
  exact (isInhomLinearNavierSolution_navierGreenOp_add_poly c₁ c₂ c₃ c₄ hψ).congr_eqOn
    hfp.symm (eqOn_refl _ _)

/-- Converse fixed-point reduction for non-homogeneous Navier boundary conditions. -/
theorem eqOn_fideInhomOperator_of_isInhomFIDESolution
    {c₁ c₂ c₃ c₄ : ℝ} {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : IsInhomFIDESolution c₁ c₂ c₃ c₄ f k₀ k₁ φ u) :
    ContinuousOn (fideRHS f k₀ k₁ φ u) (Icc 0 1) ∧
      EqOn u (fun x ↦ navierGreenOp (fideRHS f k₀ k₁ φ u) x +
        navierBoundaryPoly c₁ c₂ c₃ c₄ x) (Icc 0 1) ∧
      EqOn (fideInhomOperator c₁ c₂ c₃ c₄ f k₀ k₁ φ (fideRHS f k₀ k₁ φ u))
        (fideRHS f k₀ k₁ φ u) (Icc 0 1) := by
  have hlin : IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ (fideRHS f k₀ k₁ φ u) u :=
    isInhomFIDESolution_iff_isInhomLinearNavierSolution.mp hu
  rw [isInhomFIDESolution_iff] at hu
  rcases hu with ⟨hu_cd, -, -, -, -, hd4⟩
  have hψ_cont : ContinuousOn (fideRHS f k₀ k₁ φ u) (Icc 0 1) :=
    (hu_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).congr
      fun x hx ↦ (hd4 x hx).symm
  have hu_eq := hlin.eqOn_navierGreenOp_add_poly hψ_cont
  refine ⟨hψ_cont, hu_eq, fun x hx ↦ ?_⟩
  rw [fideInhomOperator_def]
  exact fideRHS_congr_eqOn hφ_maps hu_eq.symm hx

/-! ### Part 3: Bounded state-jet domains `𝒟_M` and `𝒟_M⁺` -/

/-- Bounded state-jet domain `𝒟_M ⊆ ℝ⁵` where `x ∈ [0, 1]`, `|u| ≤ M₀ * M`, `|y| ≤ M₀ * M`,
`|v| ≤ M₀ * K₀ * M`, and `|z| ≤ M₀ * K₁ * M`. -/
def domainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧
    |p.2.1| ≤ navierGreenMaxNorm * M ∧
    |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
    |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
    |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M}

theorem domainDM_def (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) :
    domainDM k₀ k₁ M =
      {p | p.1 ∈ Icc 0 1 ∧
        |p.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M} := by rfl

@[simp, grind =] theorem mem_domainDM_iff {k₀ k₁ : ℝ × ℝ → ℝ} {M : ℝ}
    {p : ℝ × ℝ × ℝ × ℝ × ℝ} :
    p ∈ domainDM k₀ k₁ M ↔
      p.1 ∈ Icc 0 1 ∧
        |p.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M := by rfl

private lemma domainDM_eq_prod (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) :
    domainDM k₀ k₁ M =
      Icc 0 1 ×ˢ
        (Icc (-(navierGreenMaxNorm * M)) (navierGreenMaxNorm * M) ×ˢ
          (Icc (-(navierGreenMaxNorm * M)) (navierGreenMaxNorm * M) ×ˢ
            (Icc (-(navierGreenMaxNorm * kernelMaxNorm k₀ * M))
                (navierGreenMaxNorm * kernelMaxNorm k₀ * M) ×ˢ
              Icc (-(navierGreenMaxNorm * kernelMaxNorm k₁ * M))
                (navierGreenMaxNorm * kernelMaxNorm k₁ * M)))) := by
  ext ⟨x, u, y, v, z⟩
  simp only [mem_domainDM_iff, mem_prod, mem_Icc, abs_le]

/-- Compactness of `domainDM k₀ k₁ M` in `ℝ⁵`. -/
theorem isCompact_domainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : IsCompact (domainDM k₀ k₁ M) := by
  rw [domainDM_eq_prod]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))

/-- Convexity of `domainDM k₀ k₁ M` in `ℝ⁵`. -/
theorem convex_domainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : Convex ℝ (domainDM k₀ k₁ M) := by
  rw [domainDM_eq_prod]
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))))

/-- Zero-state membership `(x, 0, 0, 0, 0) ∈ domainDM k₀ k₁ M` for `0 ≤ M` and `x ∈ [0, 1]`. -/
theorem zero_mem_domainDM {k₀ k₁ : ℝ × ℝ → ℝ} {M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Icc 0 1) :
    (x, 0, 0, 0, 0) ∈ domainDM k₀ k₁ M := by
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  rw [mem_domainDM_iff]
  refine ⟨hx, ?_, ?_, ?_, ?_⟩ <;> simp only [abs_zero] <;> positivity

/-- Nonnegative state-jet domain `𝒟_M⁺ ⊆ ℝ⁵` where `x ∈ [0, 1]`, `0 ≤ u ≤ M₀ * M`, `|y| ≤ M₀ * M`,
`|v| ≤ M₀ * K₀ * M`, and `|z| ≤ M₀ * K₁ * M`. -/
def posDomainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧
    0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
    |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
    |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
    |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M}

theorem posDomainDM_def (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) :
    posDomainDM k₀ k₁ M =
      {p | p.1 ∈ Icc 0 1 ∧
        0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M} := by rfl

@[simp, grind =] theorem mem_posDomainDM_iff {k₀ k₁ : ℝ × ℝ → ℝ} {M : ℝ}
    {p : ℝ × ℝ × ℝ × ℝ × ℝ} :
    p ∈ posDomainDM k₀ k₁ M ↔
      p.1 ∈ Icc 0 1 ∧
        0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M := by rfl

/-- Inclusion `posDomainDM k₀ k₁ M ⊆ domainDM k₀ k₁ M`. -/
theorem posDomainDM_subset_domainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) :
    posDomainDM k₀ k₁ M ⊆ domainDM k₀ k₁ M := by
  rintro ⟨x, u, y, v, z⟩ ⟨hx, hu0, huM, hy, hv, hz⟩
  exact ⟨hx, abs_le.mpr ⟨by linarith, huM⟩, hy, hv, hz⟩

private lemma posDomainDM_eq_prod (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) :
    posDomainDM k₀ k₁ M =
      Icc 0 1 ×ˢ
        (Icc 0 (navierGreenMaxNorm * M) ×ˢ
          (Icc (-(navierGreenMaxNorm * M)) (navierGreenMaxNorm * M) ×ˢ
            (Icc (-(navierGreenMaxNorm * kernelMaxNorm k₀ * M))
                (navierGreenMaxNorm * kernelMaxNorm k₀ * M) ×ˢ
              Icc (-(navierGreenMaxNorm * kernelMaxNorm k₁ * M))
                (navierGreenMaxNorm * kernelMaxNorm k₁ * M)))) := by
  ext ⟨x, u, y, v, z⟩
  simp only [mem_posDomainDM_iff, mem_prod, mem_Icc, abs_le, and_assoc]

/-- Compactness of `posDomainDM k₀ k₁ M` in `ℝ⁵`. -/
theorem isCompact_posDomainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : IsCompact (posDomainDM k₀ k₁ M) := by
  rw [posDomainDM_eq_prod]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))

/-- Convexity of `posDomainDM k₀ k₁ M` in `ℝ⁵`. -/
theorem convex_posDomainDM (k₀ k₁ : ℝ × ℝ → ℝ) (M : ℝ) : Convex ℝ (posDomainDM k₀ k₁ M) := by
  rw [posDomainDM_eq_prod]
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))))

/-- Zero-state membership `(x, 0, 0, 0, 0) ∈ posDomainDM k₀ k₁ M` for `0 ≤ M` and `x ∈ [0, 1]`. -/
theorem zero_mem_posDomainDM {k₀ k₁ : ℝ × ℝ → ℝ} {M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Icc 0 1) :
    (x, 0, 0, 0, 0) ∈ posDomainDM k₀ k₁ M := by
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  rw [mem_posDomainDM_iff]
  refine ⟨hx, le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [abs_zero] <;> positivity

/-- State-trajectory membership in `domainDM` for any continuous `u` satisfying
`|u t| ≤ navierGreenMaxNorm * M` across `[0, 1]`. -/
theorem jet_mem_domainDM_of_bound {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu_cont : ContinuousOn u (Icc 0 1))
    (hu_bound : ∀ t ∈ Icc 0 1, |u t| ≤ navierGreenMaxNorm * M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x, u x, u (φ x), fredholmOp k₀ u x, functionalFredholmOp k₁ φ u x) ∈ domainDM k₀ k₁ M := by
  rw [mem_domainDM_iff]
  refine ⟨hx, hu_bound x hx, hu_bound (φ x) (hφ_maps hx), ?_, ?_⟩
  · have h₀ := abs_fredholmOp_le hk₀ hu_cont hu_bound hx
    linarith
  · have h₁ := abs_functionalFredholmOp_le hk₁ hφ_cont hφ_maps hu_cont hu_bound hx
    linarith

/-- State-trajectory membership in `domainDM` for `u = navierGreenOp ψ` when `|ψ| ≤ M` on
`[0, 1]`. -/
theorem jet_navierGreenOp_mem_domainDM_of_bound {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hψ_bound : ∀ s ∈ Icc 0 1, |ψ s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x, navierGreenOp ψ x, navierGreenOp ψ (φ x),
      fredholmOp k₀ (navierGreenOp ψ) x,
      functionalFredholmOp k₁ φ (navierGreenOp ψ) x) ∈ domainDM k₀ k₁ M :=
  jet_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps (continuousOn_navierGreenOp hψ_cont)
    (fun _ ht ↦ abs_navierGreenOp_le hψ_cont hψ_bound ht) hx

/-- State-trajectory membership in `posDomainDM` for any continuous `u` satisfying
`0 ≤ u t ≤ navierGreenMaxNorm * M` across `[0, 1]`. -/
theorem jet_mem_posDomainDM_of_nonneg_bound {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu_cont : ContinuousOn u (Icc 0 1))
    (hu_bounds : ∀ t ∈ Icc 0 1, 0 ≤ u t ∧ u t ≤ navierGreenMaxNorm * M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x, u x, u (φ x), fredholmOp k₀ u x, functionalFredholmOp k₁ φ u x) ∈ posDomainDM k₀ k₁ M := by
  have habs : ∀ t ∈ Icc 0 1, |u t| ≤ navierGreenMaxNorm * M := fun t ht ↦ by
    rw [abs_of_nonneg (hu_bounds t ht).1]
    exact (hu_bounds t ht).2
  have hmem := jet_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hu_cont habs hx
  rw [mem_domainDM_iff] at hmem
  rw [mem_posDomainDM_iff]
  exact ⟨hx, (hu_bounds x hx).1, (hu_bounds x hx).2, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2⟩

/-- State-trajectory membership in `posDomainDM` for `u = navierGreenOp ψ` when `0 ≤ ψ ≤ M` on
`[0, 1]`. -/
theorem jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound
    {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hψ_bounds : ∀ s ∈ Icc 0 1, 0 ≤ ψ s ∧ ψ s ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x, navierGreenOp ψ x, navierGreenOp ψ (φ x),
      fredholmOp k₀ (navierGreenOp ψ) x,
      functionalFredholmOp k₁ φ (navierGreenOp ψ) x) ∈ posDomainDM k₀ k₁ M :=
  jet_mem_posDomainDM_of_nonneg_bound hk₀ hk₁ hφ_cont hφ_maps (continuousOn_navierGreenOp hψ_cont)
    (fun t ht ↦ ⟨navierGreenOp_nonneg hψ_cont (fun s hs ↦ (hψ_bounds s hs).1) ht,
      (le_abs_self _).trans (abs_navierGreenOp_le hψ_cont
        (fun s hs ↦ by rw [abs_of_nonneg (hψ_bounds s hs).1]; exact (hψ_bounds s hs).2) ht)⟩) hx

/-! ### Part 4: Contraction estimates, existence, uniqueness, and positivity -/

private lemma continuousOn_fideOperator_of_mapsTo_domain {D : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hf_cont : ContinuousOn f D) (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hmem : ∀ x ∈ Icc 0 1,
      (x, navierGreenOp ψ x, navierGreenOp ψ (φ x),
        fredholmOp k₀ (navierGreenOp ψ) x,
        functionalFredholmOp k₁ φ (navierGreenOp ψ) x) ∈ D) :
    ContinuousOn (fideOperator f k₀ k₁ φ ψ) (Icc 0 1) := by
  have hu : ContinuousOn (navierGreenOp ψ) (Icc 0 1) := continuousOn_navierGreenOp hψ_cont
  have hy : ContinuousOn (fun x ↦ navierGreenOp ψ (φ x)) (Icc 0 1) := hu.comp hφ_cont hφ_maps
  have hv : ContinuousOn (fredholmOp k₀ (navierGreenOp ψ)) (Icc 0 1) :=
    continuousOn_fredholmOp hk₀ hu
  have hz : ContinuousOn (functionalFredholmOp k₁ φ (navierGreenOp ψ)) (Icc 0 1) :=
    continuousOn_functionalFredholmOp hk₁ hφ_cont hφ_maps hu
  exact hf_cont.comp
    (continuousOn_id.prodMk (hu.prodMk (hy.prodMk (hv.prodMk hz)))) hmem

/-- Continuity of `fideOperator f k₀ k₁ φ ψ` on `[0, 1]` when `ψ ∈ B[0, M]`. -/
theorem continuousOn_fideOperator_of_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bound : ∀ s ∈ Icc 0 1, |ψ s| ≤ M) :
    ContinuousOn (fideOperator f k₀ k₁ φ ψ) (Icc 0 1) :=
  continuousOn_fideOperator_of_mapsTo_domain hk₀ hk₁ hφ_cont hφ_maps hf_cont hψ_cont
    fun _ hx ↦ jet_navierGreenOp_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hψ_cont hψ_bound hx

/-- Continuity of `fideOperator f k₀ k₁ φ ψ` on `[0, 1]` when `ψ ∈ S_M` (`0 ≤ ψ ≤ M`). -/
theorem continuousOn_fideOperator_of_nonneg_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hf_cont : ContinuousOn f (posDomainDM k₀ k₁ M))
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bounds : ∀ s ∈ Icc 0 1, 0 ≤ ψ s ∧ ψ s ≤ M) :
    ContinuousOn (fideOperator f k₀ k₁ φ ψ) (Icc 0 1) :=
  continuousOn_fideOperator_of_mapsTo_domain hk₀ hk₁ hφ_cont hφ_maps hf_cont hψ_cont
    fun _ hx ↦ jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound
      hk₀ hk₁ hφ_cont hφ_maps hψ_cont hψ_bounds hx

/-- Ball invariance of `fideOperator`: if `|f| ≤ M` on `domainDM k₀ k₁ M` and `|ψ| ≤ M` on `[0, 1]`,
then `|fideOperator f k₀ k₁ φ ψ x| ≤ M` for all `x ∈ [0, 1]`. -/
theorem abs_fideOperator_le_of_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bound : ∀ s ∈ Icc 0 1, |ψ s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |fideOperator f k₀ k₁ φ ψ x| ≤ M :=
  hf_bound _ (jet_navierGreenOp_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hψ_cont hψ_bound hx)

/-- Order-interval invariance of `fideOperator` on `S_M`: if `0 ≤ f ≤ M` on `posDomainDM k₀ k₁ M`
and `0 ≤ ψ ≤ M` on `[0, 1]`, then `0 ≤ fideOperator f k₀ k₁ φ ψ x ≤ M` for all `x ∈ [0, 1]`. -/
theorem fideOperator_nonneg_and_le_of_nonneg_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hf_bounds : ∀ p ∈ posDomainDM k₀ k₁ M, 0 ≤ f p ∧ f p ≤ M)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bounds : ∀ s ∈ Icc 0 1, 0 ≤ ψ s ∧ ψ s ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ fideOperator f k₀ k₁ φ ψ x ∧ fideOperator f k₀ k₁ φ ψ x ≤ M :=
  hf_bounds _ (jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound
    hk₀ hk₁ hφ_cont hφ_maps hψ_cont hψ_bounds hx)

private lemma abs_fideOperator_sub_le_of_mem {D : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    {L₀ L₁ L₂ L₃ B : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ D → (x, u₂, y₂, v₂, z₂) ∈ D →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 1)) (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 1))
    (hdiff : ∀ s ∈ Icc 0 1, |ψ₂ s - ψ₁ s| ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (hmem₁ : (x, navierGreenOp ψ₁ x, navierGreenOp ψ₁ (φ x),
      fredholmOp k₀ (navierGreenOp ψ₁) x,
      functionalFredholmOp k₁ φ (navierGreenOp ψ₁) x) ∈ D)
    (hmem₂ : (x, navierGreenOp ψ₂ x, navierGreenOp ψ₂ (φ x),
      fredholmOp k₀ (navierGreenOp ψ₂) x,
      functionalFredholmOp k₁ φ (navierGreenOp ψ₂) x) ∈ D) :
    |fideOperator f k₀ k₁ φ ψ₂ x - fideOperator f k₀ k₁ φ ψ₁ x| ≤
      (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm * B := by
  have hd_cont : ContinuousOn (ψ₂ - ψ₁) (Icc 0 1) := hψ₂_cont.sub hψ₁_cont
  have hu₁_cont : ContinuousOn (navierGreenOp ψ₁) (Icc 0 1) := continuousOn_navierGreenOp hψ₁_cont
  have hu₂_cont : ContinuousOn (navierGreenOp ψ₂) (Icc 0 1) := continuousOn_navierGreenOp hψ₂_cont
  have hu_diff_eq : navierGreenOp ψ₂ - navierGreenOp ψ₁ = navierGreenOp (ψ₂ - ψ₁) :=
    funext fun t ↦ (navierGreenOp_sub hψ₂_cont hψ₁_cont t).symm
  have hu_le : |navierGreenOp ψ₂ x - navierGreenOp ψ₁ x| ≤ navierGreenMaxNorm * B := by
    rw [← Pi.sub_apply, hu_diff_eq]
    exact abs_navierGreenOp_le hd_cont hdiff hx
  have hy_le : |navierGreenOp ψ₂ (φ x) - navierGreenOp ψ₁ (φ x)| ≤ navierGreenMaxNorm * B := by
    rw [← Pi.sub_apply, hu_diff_eq]
    exact abs_navierGreenOp_le hd_cont hdiff (hφ_maps hx)
  have hv_le : |fredholmOp k₀ (navierGreenOp ψ₂) x - fredholmOp k₀ (navierGreenOp ψ₁) x| ≤
      navierGreenMaxNorm * kernelMaxNorm k₀ * B := by
    rw [← fredholmOp_sub hk₀ hu₂_cont hu₁_cont hx, hu_diff_eq]
    exact abs_fredholmOp_navierGreenOp_le hk₀ hd_cont hdiff hx
  have hz_le : |functionalFredholmOp k₁ φ (navierGreenOp ψ₂) x -
      functionalFredholmOp k₁ φ (navierGreenOp ψ₁) x| ≤
      navierGreenMaxNorm * kernelMaxNorm k₁ * B := by
    rw [← functionalFredholmOp_sub hk₁ hφ_cont hφ_maps hu₂_cont hu₁_cont hx, hu_diff_eq]
    exact abs_functionalFredholmOp_navierGreenOp_le hk₁ hφ_cont hφ_maps hd_cont hdiff hx
  have hlip := hf_lip x _ _ _ _ _ _ _ _ hmem₁ hmem₂
  calc |fideOperator f k₀ k₁ φ ψ₂ x - fideOperator f k₀ k₁ φ ψ₁ x|
      ≤ L₀ * |navierGreenOp ψ₂ x - navierGreenOp ψ₁ x| +
          L₁ * |navierGreenOp ψ₂ (φ x) - navierGreenOp ψ₁ (φ x)| +
          L₂ * |fredholmOp k₀ (navierGreenOp ψ₂) x - fredholmOp k₀ (navierGreenOp ψ₁) x| +
          L₃ * |functionalFredholmOp k₁ φ (navierGreenOp ψ₂) x -
            functionalFredholmOp k₁ φ (navierGreenOp ψ₁) x| := hlip
    _ ≤ L₀ * (navierGreenMaxNorm * B) + L₁ * (navierGreenMaxNorm * B) +
          L₂ * (navierGreenMaxNorm * kernelMaxNorm k₀ * B) +
          L₃ * (navierGreenMaxNorm * kernelMaxNorm k₁ * B) := by
        gcongr
    _ = (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm * B := by
        ring

/-- Pointwise Lipschitz contraction estimate for `fideOperator` on `B[0, M]`: if `ψ₁, ψ₂` satisfy
`|ψᵢ| ≤ M` and `|ψ₂ - ψ₁| ≤ B` on `[0, 1]`, then
`|A ψ₂ x - A ψ₁ x| ≤ (L₀ + L₁ + L₂ K₀ + L₃ K₁) M₀ B` for all `x ∈ [0, 1]`. -/
theorem abs_fideOperator_sub_le
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ B : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 1)) (hψ₁_bound : ∀ s ∈ Icc 0 1, |ψ₁ s| ≤ M)
    (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 1)) (hψ₂_bound : ∀ s ∈ Icc 0 1, |ψ₂ s| ≤ M)
    (hdiff : ∀ s ∈ Icc 0 1, |ψ₂ s - ψ₁ s| ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |fideOperator f k₀ k₁ φ ψ₂ x - fideOperator f k₀ k₁ φ ψ₁ x| ≤
      (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm * B :=
  abs_fideOperator_sub_le_of_mem hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
    hψ₁_cont hψ₂_cont hdiff hx
    (jet_navierGreenOp_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hψ₁_cont hψ₁_bound hx)
    (jet_navierGreenOp_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hψ₂_cont hψ₂_bound hx)

/-- Pointwise Lipschitz contraction estimate for `fideOperator` on `S_M` (`0 ≤ ψᵢ ≤ M`). -/
theorem abs_fideOperator_sub_le_of_nonneg_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ B : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ posDomainDM k₀ k₁ M →
      (x, u₂, y₂, v₂, z₂) ∈ posDomainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 1)) (hψ₁_bounds : ∀ s ∈ Icc 0 1, 0 ≤ ψ₁ s ∧ ψ₁ s ≤ M)
    (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 1)) (hψ₂_bounds : ∀ s ∈ Icc 0 1, 0 ≤ ψ₂ s ∧ ψ₂ s ≤ M)
    (hdiff : ∀ s ∈ Icc 0 1, |ψ₂ s - ψ₁ s| ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |fideOperator f k₀ k₁ φ ψ₂ x - fideOperator f k₀ k₁ φ ψ₁ x| ≤
      (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm * B :=
  abs_fideOperator_sub_le_of_mem hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
    hψ₁_cont hψ₂_cont hdiff hx
    (jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound
      hk₀ hk₁ hφ_cont hφ_maps hψ₁_cont hψ₁_bounds hx)
    (jet_navierGreenOp_mem_posDomainDM_of_nonneg_bound
      hk₀ hk₁ hφ_cont hφ_maps hψ₂_cont hψ₂_bounds hx)

/-! #### Banach contraction fixed points in `C([0, 1], ℝ)` -/

private def extIcc01 (g : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  g (projIcc 0 1 zero_le_one x)

private lemma continuous_extIcc01 (g : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (extIcc01 g) :=
  g.continuous.comp continuous_projIcc

private lemma extIcc01_of_mem (g : C(Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    extIcc01 g x = g ⟨x, hx⟩ := by
  simp [extIcc01, projIcc_of_mem zero_le_one hx]

private lemma exists_unique_fixedPoint_on_closed_subset
    {P : ℝ → Prop} {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {q : ℝ}
    (hP_closed : IsClosed {y : ℝ | P y}) (hP_zero : P 0)
    (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hA_cont : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) → (∀ s ∈ Icc 0 1, P (ψ s)) →
      ContinuousOn (fideOperator f k₀ k₁ φ ψ) (Icc 0 1))
    (hA_maps : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) → (∀ s ∈ Icc 0 1, P (ψ s)) →
      ∀ x ∈ Icc 0 1, P (fideOperator f k₀ k₁ φ ψ x))
    (hA_lip : ∀ ψ₁ ψ₂ : ℝ → ℝ, ∀ B : ℝ,
      ContinuousOn ψ₁ (Icc 0 1) → (∀ s ∈ Icc 0 1, P (ψ₁ s)) →
      ContinuousOn ψ₂ (Icc 0 1) → (∀ s ∈ Icc 0 1, P (ψ₂ s)) →
      (∀ s ∈ Icc 0 1, |ψ₂ s - ψ₁ s| ≤ B) →
      ∀ x ∈ Icc 0 1, |fideOperator f k₀ k₁ φ ψ₂ x - fideOperator f k₀ k₁ φ ψ₁ x| ≤ q * B) :
    ∃ ψ : ℝ → ℝ,
      ContinuousOn ψ (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, P (ψ x)) ∧
      EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1) ∧
      ∀ ψ' : ℝ → ℝ, ContinuousOn ψ' (Icc 0 1) → (∀ x ∈ Icc 0 1, P (ψ' x)) →
        EqOn (fideOperator f k₀ k₁ φ ψ') ψ' (Icc 0 1) → EqOn ψ' ψ (Icc 0 1) := by
  let S : Set C(Icc (0 : ℝ) 1, ℝ) := {g | ∀ x : Icc (0 : ℝ) 1, P (g x)}
  have hS_eq : S = ⋂ x : Icc (0 : ℝ) 1, (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g x) ⁻¹' {y | P y} := by
    ext g; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_iInter fun x ↦ hP_closed.preimage (continuous_eval_const x)
  have hS_complete : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  have hS_nonempty : Nonempty S := ⟨⟨0, fun _ ↦ hP_zero⟩⟩
  let T : S → S := fun g ↦
    ⟨⟨(Icc (0 : ℝ) 1).domRestrict (fideOperator f k₀ k₁ φ (extIcc01 g.1)),
      continuousOn_iff_continuous_domRestrict.mp
        (hA_cont (extIcc01 g.1) (continuous_extIcc01 g.1).continuousOn
          fun s hs ↦ by rw [extIcc01_of_mem g.1 hs]; exact g.2 ⟨s, hs⟩)⟩,
      fun x ↦ hA_maps (extIcc01 g.1) (continuous_extIcc01 g.1).continuousOn
        (fun s hs ↦ by rw [extIcc01_of_mem g.1 hs]; exact g.2 ⟨s, hs⟩) x.1 x.2⟩
  let K : ℝ≥0 := ⟨q, hq_nn⟩
  have hK_nn : (0 : ℝ) ≤ K := hq_nn
  have hK_lt : K < 1 := Subtype.mk_lt_mk.mpr hq_lt
  have hT_lip : LipschitzWith K T := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro g₁ g₂
    change dist (T g₁).1 (T g₂).1 ≤ (K : ℝ) * dist g₁.1 g₂.1
    rw [ContinuousMap.dist_le (mul_nonneg hK_nn dist_nonneg)]
    intro x
    rw [Real.dist_eq, dist_comm g₁.1 g₂.1, abs_sub_comm]
    exact hA_lip (extIcc01 g₁.1) (extIcc01 g₂.1) (dist g₂.1 g₁.1)
      (continuous_extIcc01 g₁.1).continuousOn
      (fun s hs ↦ by rw [extIcc01_of_mem g₁.1 hs]; exact g₁.2 ⟨s, hs⟩)
      (continuous_extIcc01 g₂.1).continuousOn
      (fun s hs ↦ by rw [extIcc01_of_mem g₂.1 hs]; exact g₂.2 ⟨s, hs⟩)
      (fun s hs ↦ by
        rw [extIcc01_of_mem g₁.1 hs, extIcc01_of_mem g₂.1 hs, ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc (0 : ℝ) 1))
      x.1 x.2
  have hT_contract : ContractingWith K T := ⟨hK_lt, hT_lip⟩
  let gStar : S := ContractingWith.fixedPoint T hT_contract
  have hgStar_fp : T gStar = gStar := hT_contract.fixedPoint_isFixedPt
  refine ⟨extIcc01 gStar.1, (continuous_extIcc01 gStar.1).continuousOn,
    fun x hx ↦ by rw [extIcc01_of_mem gStar.1 hx]; exact gStar.2 ⟨x, hx⟩,
    fun x hx ↦ ?_, fun ψ' hψ'_cont hψ'_P hψ'_fp x hx ↦ ?_⟩
  · have heval := congrArg (fun h : S ↦ h.1 ⟨x, hx⟩) hgStar_fp
    change fideOperator f k₀ k₁ φ (extIcc01 gStar.1) x = gStar.1 ⟨x, hx⟩ at heval
    rw [extIcc01_of_mem gStar.1 hx]
    exact heval
  · let g' : S := ⟨⟨(Icc (0 : ℝ) 1).domRestrict ψ',
      continuousOn_iff_continuous_domRestrict.mp hψ'_cont⟩, fun y ↦ hψ'_P y.1 y.2⟩
    have hg'_eqOn : EqOn (extIcc01 g'.1) ψ' (Icc 0 1) := fun y hy ↦ by
      rw [extIcc01_of_mem g'.1 hy]; rfl
    have hg'_fp : T g' = g' := by
      ext y
      change fideOperator f k₀ k₁ φ (extIcc01 g'.1) y.1 = ψ' y.1
      rw [fideOperator_congr_eqOn hg'_eqOn y.1]
      exact hψ'_fp y.2
    have hge : g' = gStar := hT_contract.fixedPoint_unique hg'_fp
    have heval := congrArg (fun h : S ↦ h.1 ⟨x, hx⟩) hge
    change ψ' x = gStar.1 ⟨x, hx⟩ at heval
    rw [extIcc01_of_mem gStar.1 hx]
    exact heval

/-- Existence and uniqueness of a fixed point `ψ` of `fideOperator f k₀ k₁ φ` inside the closed
ball `B[0, M]` of `C([0, 1])`. -/
theorem exists_unique_fixedPoint_fideOperator
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1) :
    ∃ ψ : ℝ → ℝ,
      ContinuousOn ψ (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, |ψ x| ≤ M) ∧
      EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1) ∧
      ∀ ψ' : ℝ → ℝ, ContinuousOn ψ' (Icc 0 1) → (∀ x ∈ Icc 0 1, |ψ' x| ≤ M) →
        EqOn (fideOperator f k₀ k₁ φ ψ') ψ' (Icc 0 1) → EqOn ψ' ψ (Icc 0 1) := by
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  have hq_nn : 0 ≤ (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm := by positivity
  have hclosed : IsClosed {y : ℝ | |y| ≤ M} := isClosed_le continuous_abs continuous_const
  exact exists_unique_fixedPoint_on_closed_subset hclosed (by simp [hM.le]) hq_nn hq
    (fun ψ hψ hB ↦ continuousOn_fideOperator_of_bound hk₀ hk₁ hφ_cont hφ_maps hf_cont hψ hB)
    (fun ψ hψ hB _ hx ↦ abs_fideOperator_le_of_bound hk₀ hk₁ hφ_cont hφ_maps hf_bound hψ hB hx)
    (fun ψ₁ ψ₂ B h₁ hb₁ h₂ hb₂ hdiff _ hx ↦
      abs_fideOperator_sub_le hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
        h₁ hb₁ h₂ hb₂ hdiff hx)

/-- Companion representation and uniqueness bridge: if `ψ` is any fixed point of `fideOperator` in
`B[0, M]` and `v` is any classical solution of `IsFIDESolution f k₀ k₁ φ v` with
`|v x| ≤ navierGreenMaxNorm * M` on `[0, 1]`, then `fideRHS f k₀ k₁ φ v` agrees with `ψ` on `[0, 1]`
and `v` agrees with `navierGreenOp ψ` on `[0, 1]`. -/
theorem eqOn_navierGreenOp_of_isFIDESolution_of_fixedPoint
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ v : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bound : ∀ x ∈ Icc 0 1, |ψ x| ≤ M)
    (hψ_fp : EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1))
    (hv_sol : IsFIDESolution f k₀ k₁ φ v)
    (hv_bound : ∀ x ∈ Icc 0 1, |v x| ≤ navierGreenMaxNorm * M) :
    EqOn (fideRHS f k₀ k₁ φ v) ψ (Icc 0 1) ∧ EqOn v (navierGreenOp ψ) (Icc 0 1) := by
  obtain ⟨hψv_cont, hv_eq, hψv_fp⟩ := eqOn_fideOperator_of_isFIDESolution hφ_maps hv_sol
  have hv_cd : ContDiffOn ℝ 4 v (Icc 0 1) := (isFIDESolution_iff.mp hv_sol).1
  have hψv_bound : ∀ x ∈ Icc 0 1, |fideRHS f k₀ k₁ φ v x| ≤ M := fun x hx ↦
    hf_bound _ (jet_mem_domainDM_of_bound hk₀ hk₁ hφ_cont hφ_maps hv_cd.continuousOn hv_bound hx)
  let d : ℝ → ℝ := fun x ↦ |fideRHS f k₀ k₁ φ v x - ψ x|
  have hd_cont : ContinuousOn d (Icc 0 1) := (hψv_cont.sub hψ_cont).abs
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hd_cont
  have hd_x₀_nn : 0 ≤ d x₀ := abs_nonneg _
  have hd_contract : d x₀ ≤
      (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm * d x₀ := by
    calc d x₀
        = |fideOperator f k₀ k₁ φ (fideRHS f k₀ k₁ φ v) x₀ -
            fideOperator f k₀ k₁ φ ψ x₀| := by
          dsimp only [d]; rw [hψv_fp hx₀, hψ_fp hx₀]
      _ ≤ (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
            navierGreenMaxNorm * d x₀ :=
          abs_fideOperator_sub_le hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
            hψ_cont hψ_bound hψv_cont hψv_bound (fun s hs ↦ hx₀_max hs) hx₀
  have hd_zero : d x₀ = 0 := by nlinarith
  have hψ_eqOn : EqOn (fideRHS f k₀ k₁ φ v) ψ (Icc 0 1) := fun x hx ↦ by
    have hle : |fideRHS f k₀ k₁ φ v x - ψ x| ≤ 0 := (hx₀_max hx).trans hd_zero.le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  exact ⟨hψ_eqOn, fun x hx ↦ (hv_eq hx).trans (navierGreenOp_congr_eqOn hψ_eqOn x)⟩

/-- Existence and uniqueness of a bounded classical `C⁴([0, 1])` solution `u` to the homogeneous
Navier functional integro-differential boundary value problem satisfying
`|u(x)| ≤ navierGreenMaxNorm * M` on `[0, 1]`. -/
theorem fide_existence_uniqueness
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M →
      (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1) :
    ∃ u : ℝ → ℝ,
      IsFIDESolution f k₀ k₁ φ u ∧
      (∀ x ∈ Icc 0 1, |u x| ≤ navierGreenMaxNorm * M) ∧
      ∀ v : ℝ → ℝ, IsFIDESolution f k₀ k₁ φ v →
        (∀ x ∈ Icc 0 1, |v x| ≤ navierGreenMaxNorm * M) →
        EqOn v u (Icc 0 1) := by
  obtain ⟨ψ, hψ_cont, hψ_bound, hψ_fp, -⟩ :=
    exists_unique_fixedPoint_fideOperator hk₀ hk₁ hφ_cont hφ_maps hM
      hL₀ hL₁ hL₂ hL₃ hf_cont hf_bound hf_lip hq
  refine ⟨navierGreenOp ψ, isFIDESolution_navierGreenOp_of_fixedPoint hψ_cont hψ_fp,
    fun _ hx ↦ abs_navierGreenOp_le hψ_cont hψ_bound hx, fun v hv_sol hv_bound ↦ ?_⟩
  exact (eqOn_navierGreenOp_of_isFIDESolution_of_fixedPoint hk₀ hk₁ hφ_cont hφ_maps
    hL₀ hL₁ hL₂ hL₃ hf_bound hf_lip hq hψ_cont hψ_bound hψ_fp hv_sol hv_bound).2

/-- Existence and uniqueness of a fixed point `ψ` of `fideOperator f k₀ k₁ φ` inside the closed
positive order-interval `S_M = {ψ ∈ C([0, 1]) | 0 ≤ ψ ≤ M}`. -/
theorem exists_unique_nonneg_fixedPoint_fideOperator
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (posDomainDM k₀ k₁ M))
    (hf_bounds : ∀ p ∈ posDomainDM k₀ k₁ M, 0 ≤ f p ∧ f p ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ posDomainDM k₀ k₁ M →
      (x, u₂, y₂, v₂, z₂) ∈ posDomainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1) :
    ∃ ψ : ℝ → ℝ,
      ContinuousOn ψ (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, 0 ≤ ψ x ∧ ψ x ≤ M) ∧
      EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1) ∧
      ∀ ψ' : ℝ → ℝ, ContinuousOn ψ' (Icc 0 1) → (∀ x ∈ Icc 0 1, 0 ≤ ψ' x ∧ ψ' x ≤ M) →
        EqOn (fideOperator f k₀ k₁ φ ψ') ψ' (Icc 0 1) → EqOn ψ' ψ (Icc 0 1) := by
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  have hq_nn : 0 ≤ (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm := by positivity
  have hclosed : IsClosed {y : ℝ | 0 ≤ y ∧ y ≤ M} := isClosed_Icc
  exact exists_unique_fixedPoint_on_closed_subset hclosed ⟨le_rfl, hM.le⟩ hq_nn hq
    (fun ψ hψ hB ↦ continuousOn_fideOperator_of_nonneg_bound hk₀ hk₁ hφ_cont hφ_maps hf_cont hψ hB)
    (fun ψ hψ hB _ hx ↦ fideOperator_nonneg_and_le_of_nonneg_bound
      hk₀ hk₁ hφ_cont hφ_maps hf_bounds hψ hB hx)
    (fun ψ₁ ψ₂ B h₁ hb₁ h₂ hb₂ hdiff _ hx ↦
      abs_fideOperator_sub_le_of_nonneg_bound hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
        h₁ hb₁ h₂ hb₂ hdiff hx)

/-- Existence, uniqueness, and strict interior positivity of a classical `C⁴([0, 1])` solution `u`
to the homogeneous Navier functional integro-differential boundary value problem satisfying
`0 ≤ u(x) ≤ navierGreenMaxNorm * M` on `[0, 1]` and `0 < u(x)` on `(0, 1)`. -/
theorem fide_positivity_existence_uniqueness
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (posDomainDM k₀ k₁ M))
    (hf_bounds : ∀ p ∈ posDomainDM k₀ k₁ M, 0 ≤ f p ∧ f p ≤ M)
    (hf_ne_zero : ∃ x ∈ Icc 0 1, f (x, 0, 0, 0, 0) ≠ 0)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ posDomainDM k₀ k₁ M →
      (x, u₂, y₂, v₂, z₂) ∈ posDomainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1) :
    ∃ u : ℝ → ℝ,
      IsFIDESolution f k₀ k₁ φ u ∧
      (∀ x ∈ Icc 0 1, 0 ≤ u x ∧ u x ≤ navierGreenMaxNorm * M) ∧
      (∀ x ∈ Ioo 0 1, 0 < u x) ∧
      ∀ v : ℝ → ℝ, IsFIDESolution f k₀ k₁ φ v →
        (∀ x ∈ Icc 0 1, 0 ≤ v x ∧ v x ≤ navierGreenMaxNorm * M) →
        EqOn v u (Icc 0 1) := by
  obtain ⟨ψ, hψ_cont, hψ_bounds, hψ_fp, hψ_uniq⟩ :=
    exists_unique_nonneg_fixedPoint_fideOperator hk₀ hk₁ hφ_cont hφ_maps hM
      hL₀ hL₁ hL₂ hL₃ hf_cont hf_bounds hf_lip hq
  have hψ_abs : ∀ s ∈ Icc 0 1, |ψ s| ≤ M := fun s hs ↦ by
    rw [abs_of_nonneg (hψ_bounds s hs).1]
    exact (hψ_bounds s hs).2
  have hψ_ne_zero : ∃ s ∈ Icc 0 1, ψ s ≠ 0 := by
    by_contra! hall
    obtain ⟨x₀, hx₀, hfx₀⟩ := hf_ne_zero
    have hfp0 : fideOperator f k₀ k₁ φ ψ x₀ = f (x₀, 0, 0, 0, 0) := by
      rw [fideOperator_congr_eqOn (ψ₂ := 0) hall x₀, fideOperator_zero]
    have hx₀_eq : f (x₀, 0, 0, 0, 0) = 0 := by
      rw [← hfp0, hψ_fp hx₀, hall x₀ hx₀]
    exact hfx₀ hx₀_eq
  refine ⟨navierGreenOp ψ, isFIDESolution_navierGreenOp_of_fixedPoint hψ_cont hψ_fp,
    fun x hx ↦ ⟨navierGreenOp_nonneg hψ_cont (fun s hs ↦ (hψ_bounds s hs).1) hx,
      (le_abs_self _).trans (abs_navierGreenOp_le hψ_cont hψ_abs hx)⟩,
    fun _ hx ↦ navierGreenOp_pos_of_ne_zero hψ_cont (fun s hs ↦ (hψ_bounds s hs).1) hψ_ne_zero hx,
    fun v hv_sol hv_bounds ↦ ?_⟩
  obtain ⟨hψv_cont, hv_eq, hψv_fp⟩ := eqOn_fideOperator_of_isFIDESolution hφ_maps hv_sol
  have hv_cd : ContDiffOn ℝ 4 v (Icc 0 1) := (isFIDESolution_iff.mp hv_sol).1
  have hψv_bounds : ∀ x ∈ Icc 0 1, 0 ≤ fideRHS f k₀ k₁ φ v x ∧ fideRHS f k₀ k₁ φ v x ≤ M :=
    fun x hx ↦ hf_bounds _ (jet_mem_posDomainDM_of_nonneg_bound
      hk₀ hk₁ hφ_cont hφ_maps hv_cd.continuousOn hv_bounds hx)
  have hψv_eq_ψ : EqOn (fideRHS f k₀ k₁ φ v) ψ (Icc 0 1) :=
    hψ_uniq _ hψv_cont hψv_bounds hψv_fp
  exact fun x hx ↦ (hv_eq hx).trans (navierGreenOp_congr_eqOn hψv_eq_ψ x)

/-! ### Part 5: Counterexample to positivity under the literal index-shifted domain -/

/-- Literal positive state-jet domain printed in the source preprint with shifted kernel norms
`K₁` and `K₂`: `|v| ≤ M₀ * K₁ * M` and `|z| ≤ M₀ * K₂ * M`. -/
def literalPosDomainDM (k₁ k₂ : ℝ × ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧
    0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
    |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
    |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M ∧
    |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₂ * M}

theorem literalPosDomainDM_def (k₁ k₂ : ℝ × ℝ → ℝ) (M : ℝ) :
    literalPosDomainDM k₁ k₂ M =
      {p | p.1 ∈ Icc 0 1 ∧
        0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₂ * M} := by rfl

@[simp, grind =] theorem mem_literalPosDomainDM_iff {k₁ k₂ : ℝ × ℝ → ℝ} {M : ℝ}
    {p : ℝ × ℝ × ℝ × ℝ × ℝ} :
    p ∈ literalPosDomainDM k₁ k₂ M ↔
      p.1 ∈ Icc 0 1 ∧
        0 ≤ p.2.1 ∧ p.2.1 ≤ navierGreenMaxNorm * M ∧
        |p.2.2.1| ≤ navierGreenMaxNorm * M ∧
        |p.2.2.2.1| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * M ∧
        |p.2.2.2.2| ≤ navierGreenMaxNorm * kernelMaxNorm k₂ * M := by rfl

private lemma integral_euler_beam_poly :
    (∫ t in (0 : ℝ)..1, (t ^ 4 - 2 * t ^ 3 + t) / 24) = 1 / 120 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s ^ 5 / 5 - s ^ 4 / 2 + s ^ 2 / 2) / 24)
        ((t ^ 4 - 2 * t ^ 3 + t) / 24) t := fun t _ ↦ by
    have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
      refine ((hasDerivAt_pow 5 t).div_const 5).congr_deriv ?_; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 2) (2 * t ^ 3) t := by
      refine ((hasDerivAt_pow 4 t).div_const 2).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_; ring
    exact ((h5.sub h4).add h2).div_const 24
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 4 - 2 * t ^ 3 + t) / 24) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 4 - 2 * t ^ 3 + t) / 24).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Nonexistence of any nonnegative classical solution for `k₀ = 1`, `k₁ = 0`, `φ = id`, and
`f (x, u, y, v, z) = 1 + 240 * v`: every classical solution satisfies `u (1 / 2) = -5 / 384 < 0`. -/
theorem not_exists_nonneg_isFIDESolution_of_literalPosDomainDM :
    ¬ ∃ u : ℝ → ℝ,
      IsFIDESolution (fun p ↦ 1 + 240 * p.2.2.2.1) (fun _ ↦ 1) 0 id u ∧
      ∀ x ∈ Icc 0 1, 0 ≤ u x := by
  rintro ⟨u, hu_sol, hu_nn⟩
  let I : ℝ := ∫ t in (0 : ℝ)..1, u t
  let c : ℝ := 1 + 240 * I
  have hrhs : ∀ x, fideRHS (fun p ↦ 1 + 240 * p.2.2.2.1) (fun _ ↦ 1) 0 id u x = c := fun x ↦ by
    simp [fideRHS_def, fredholmOp_def, c, I]
  have hlin_c : IsLinearNavierSolution (fun _ ↦ c) u :=
    (isFIDESolution_iff_isLinearNavierSolution.mp hu_sol).congr_eqOn
      (fun x _ ↦ hrhs x) (eqOn_refl _ _)
  have hu_eq : ∀ x ∈ Icc 0 1, u x = c * ((x ^ 4 - 2 * x ^ 3 + x) / 24) := fun x hx ↦ by
    have heq := hlin_c.eqOn_navierGreenOp continuousOn_const hx
    rw [heq, navierGreenOp_def]
    have hmul : (∫ s in (0 : ℝ)..1, navierGreen x s * c) =
        c * ∫ s in (0 : ℝ)..1, navierGreen x s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hmul, integral_navierGreen hx]
  have hI_eq : I = c / 120 := by
    have hcongr : (∫ t in (0 : ℝ)..1, u t) =
        ∫ t in (0 : ℝ)..1, c * ((t ^ 4 - 2 * t ^ 3 + t) / 24) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact hu_eq t ht
    dsimp only [I]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_euler_beam_poly]
    ring
  have hc_eq : c = -1 := by
    have hc_def : c = 1 + 240 * I := rfl
    linarith
  have hu_half_nn : 0 ≤ u (1 / 2) := hu_nn (1 / 2) (by norm_num)
  have hu_half_val : u (1 / 2) = -(5 / 384) := by
    rw [hu_eq (1 / 2) (by norm_num), hc_eq]
    norm_num
  linarith

/-- Complete counterexample showing that replacing `posDomainDM` by the index-shifted domain
`literalPosDomainDM` invalidates positivity: for `k₀ = 1`, `k₁ = k₂ = 0`, `φ = id`, `M = 1`,
`L₀ = L₁ = L₂ = L₃ = 0`, and `f (x, u, y, v, z) = 1 + 240 * v`, every hypothesis holds on
`literalPosDomainDM 0 0 1` (with contraction factor `q = 0 < 1`), yet no nonnegative classical
solution exists. -/
theorem literalPosDomainDM_counterexample :
    let k₀ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let k₁ : ℝ × ℝ → ℝ := 0
    let k₂ : ℝ × ℝ → ℝ := 0
    let φ : ℝ → ℝ := id
    let f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ 1 + 240 * p.2.2.2.1
    ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn f (literalPosDomainDM k₁ k₂ 1) ∧
      (∀ p ∈ literalPosDomainDM k₁ k₂ 1, 0 ≤ f p ∧ f p ≤ 1) ∧
      (∃ x ∈ Icc 0 1, f (x, 0, 0, 0, 0) ≠ 0) ∧
      (∀ p₁ ∈ literalPosDomainDM k₁ k₂ 1, ∀ p₂ ∈ literalPosDomainDM k₁ k₂ 1,
        |f p₂ - f p₁| ≤ 0) ∧
      ((0 + 0 + 0 * kernelMaxNorm k₀ + 0 * kernelMaxNorm k₁) * navierGreenMaxNorm < 1) ∧
      ¬ ∃ u : ℝ → ℝ, IsFIDESolution f k₀ k₁ φ u ∧ ∀ x ∈ Icc 0 1, 0 ≤ u x := by
  dsimp only
  have hv_zero : ∀ p ∈ literalPosDomainDM (0 : ℝ × ℝ → ℝ) 0 1, p.2.2.2.1 = 0 := fun p hp ↦ by
    have hv := (mem_literalPosDomainDM_iff.mp hp).2.2.2.2.1
    rw [kernelMaxNorm_zero, mul_zero, zero_mul] at hv
    exact abs_nonpos_iff.mp hv
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_id, mapsTo_id _,
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ 1 + 240 * p.2.2.2.1).continuousOn,
    fun p hp ↦ ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩,
    fun p₁ hp₁ p₂ hp₂ ↦ ?_, by norm_num,
    not_exists_nonneg_isFIDESolution_of_literalPosDomainDM⟩
  · rw [hv_zero p hp]
    norm_num
  · rw [hv_zero p₁ hp₁, hv_zero p₂ hp₂]
    norm_num

end Papers.arxiv_2111_12826

end
