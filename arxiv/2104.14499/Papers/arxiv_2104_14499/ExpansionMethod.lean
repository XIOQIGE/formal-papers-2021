module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Erdoğan Mehmet Özkan, "On exact solutions of some important nonlinear conformable
time-fractional differential equations", arXiv:2104.14499 (v1),
https://arxiv.org/abs/2104.14499.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The `(G'/G^2)`-Expansion Method and Autonomous Riccati Profiles

Formalization of the `(G'/G^2)`-expansion framework from Section 3 of Özkan
(`arXiv:2104.14499v1`), establishing the differential ratio `G'/G^2`, its autonomous Riccati
equation `(G'/G^2)' = μ + λ (G'/G^2)^2`, real-analytic bootstrapping, homogeneous balancing
degrees, degree-two Laurent expansions and second derivatives, and explicit trigonometric,
hyperbolic, and rational solutions together with explicit antiderivative-based generating
functions `G = -H⁻¹`.

## Main declarations

* `Papers.arxiv_2104_14499.invSqDerivRatio`, `Papers.arxiv_2104_14499.invSqDerivRatio_def`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_apply`,
  `Papers.arxiv_2104_14499.hasDerivAt_neg_inv_of_hasDerivAt`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_neg_inv`: the `(G'/G^2)` differential ratio and its
  recovery from antiderivatives `H` via `G = -H⁻¹`.
* `Papers.arxiv_2104_14499.IsRiccatiSolOn.hasDerivAt_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.deriv_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.contDiffOn_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.contDiffAt_const`: pointwise derivative laws and
  real-analytic `C^ω` bootstrapping for autonomous Riccati solutions on open sets.
* `Papers.arxiv_2104_14499.balanceDerivDeg`, `Papers.arxiv_2104_14499.balanceMonomialDeg`,
  `Papers.arxiv_2104_14499.balance_quad_secondOrder_iff`: homogeneous balancing degree calculus
  showing `M = 2` for quadratic second-order ODEs.
* `Papers.arxiv_2104_14499.laurentExpansion`, `Papers.arxiv_2104_14499.laurentDegTwo`,
  `Papers.arxiv_2104_14499.laurentExpansion_two_eq_laurentDegTwo`,
  `Papers.arxiv_2104_14499.contDiffAt_laurentDegTwo`,
  `Papers.arxiv_2104_14499.iteratedDeriv_two_laurentDegTwo`,
  `Papers.arxiv_2104_14499.sq_laurentDegTwo`,
  `Papers.arxiv_2104_14499.sq_laurentDegTwo_of_b_zero`: finite Laurent ansatz, smoothness,
  second-derivative expansion, and quadratic power expansion.
* `Papers.arxiv_2104_14499.riccatiTrigNum`, `Papers.arxiv_2104_14499.riccatiTrigDenom`,
  `Papers.arxiv_2104_14499.riccatiTrigRatio`, `Papers.arxiv_2104_14499.riccatiTrigRatioSigned`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatio`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatioSigned`,
  `Papers.arxiv_2104_14499.isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned`,
  `Papers.arxiv_2104_14499.isOpen_and_isRiccatiSolOn_riccatiTrigBipole`,
  `Papers.arxiv_2104_14499.hasDerivAt_riccatiTrigRatio_neg_one_neg_two`,
  `Papers.arxiv_2104_14499.not_hasDerivAt_riccatiTrigRatio_neg_one_neg_two`,
  `Papers.arxiv_2104_14499.not_isRiccatiSolOn_riccatiTrigRatio_neg`,
  `Papers.arxiv_2104_14499.riccatiTrigRatio_sq_eq_signed`,
  `Papers.arxiv_2104_14499.riccatiTrigRatio_inv_sq_eq_signed`,
  `Papers.arxiv_2104_14499.riccatiTrigRatio_zpow_neg_two_eq_signed`,
  `Papers.arxiv_2104_14499.laurentDegTwo_riccatiTrigRatio_eq_signed`,
  `Papers.arxiv_2104_14499.riccatiTrigRatioSigned_ne_zero`,
  `Papers.arxiv_2104_14499.riccatiTrigRatio_ne_zero`,
  `Papers.arxiv_2104_14499.exists_riccatiTrigBipoleDom`,
  `Papers.arxiv_2104_14499.exists_riccatiTrigDom`,
  `Papers.arxiv_2104_14499.riccatiTrigAntideriv`, `Papers.arxiv_2104_14499.riccatiTrigGen`,
  `Papers.arxiv_2104_14499.isOpen_and_nonempty_riccatiTrigGenDom`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_riccatiTrigGen_signed`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_riccatiTrigGen`,
  `Papers.arxiv_2104_14499.riccatiTrigGen_zero_witness`: trigonometric Riccati profile, sign
  analysis, even-power agreement, and generating function.
* `Papers.arxiv_2104_14499.riccatiHypNum`, `Papers.arxiv_2104_14499.riccatiHypDenom`,
  `Papers.arxiv_2104_14499.riccatiHypRatio`, `Papers.arxiv_2104_14499.riccatiHypNum_eq_exp`,
  `Papers.arxiv_2104_14499.riccatiHypDenom_eq_exp`,
  `Papers.arxiv_2104_14499.isOpen_riccatiHypDom`,
  `Papers.arxiv_2104_14499.isOpen_riccatiHypBipoleDom`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiHypRatio`,
  `Papers.arxiv_2104_14499.riccatiHypRatio_ne_zero`,
  `Papers.arxiv_2104_14499.exists_riccatiHypBipoleDom`,
  `Papers.arxiv_2104_14499.riccatiHypAntideriv`, `Papers.arxiv_2104_14499.riccatiHypGen`,
  `Papers.arxiv_2104_14499.isOpen_and_nonempty_riccatiHypGenDom`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_riccatiHypGen`,
  `Papers.arxiv_2104_14499.exists_riccatiHypGenDom`,
  `Papers.arxiv_2104_14499.riccatiHypGen_one_witness`: hyperbolic Riccati profile and
  generating function.
* `Papers.arxiv_2104_14499.riccatiRatRatio`, `Papers.arxiv_2104_14499.isOpen_riccatiRatDom`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiRatRatio`,
  `Papers.arxiv_2104_14499.riccatiRatRatio_ne_zero`,
  `Papers.arxiv_2104_14499.exists_riccatiRatDom`,
  `Papers.arxiv_2104_14499.riccatiRatAntideriv`, `Papers.arxiv_2104_14499.riccatiRatGen`,
  `Papers.arxiv_2104_14499.isOpen_riccatiRatGenDom`,
  `Papers.arxiv_2104_14499.invSqDerivRatio_riccatiRatGen`,
  `Papers.arxiv_2104_14499.exists_riccatiRatGenDom`,
  `Papers.arxiv_2104_14499.riccatiRatGen_zero_witness`: rational Riccati profile and generating
  function.

## Source correspondence

- Paper: Erdoğan Mehmet Özkan, *On exact solutions of some important nonlinear conformable
  time-fractional differential equations*, `arXiv:2104.14499v1`.
- `` (Section 3, Step 2): `Papers.arxiv_2104_14499.laurentExpansion`,
  `Papers.arxiv_2104_14499.laurentDegTwo`,
  `Papers.arxiv_2104_14499.laurentExpansion_two_eq_laurentDegTwo`.
- `` (Section 3, Step 2): `ODE.IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S` and
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.hasDerivAt_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.deriv_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.contDiffOn_const`,
  `Papers.arxiv_2104_14499.IsRiccatiSolOn.contDiffAt_const`.
- Step 3 balancing equations & Sections 4.1–4.2 (``, ``, ``,
  ``): `Papers.arxiv_2104_14499.balanceDerivDeg`,
  `Papers.arxiv_2104_14499.balanceMonomialDeg`,
  `Papers.arxiv_2104_14499.balance_quad_secondOrder_iff`,
  `Papers.arxiv_2104_14499.iteratedDeriv_two_laurentDegTwo`,
  `Papers.arxiv_2104_14499.sq_laurentDegTwo`,
  `Papers.arxiv_2104_14499.sq_laurentDegTwo_of_b_zero`.
- `` (Section 3, Step 4, Case 1): `Papers.arxiv_2104_14499.riccatiTrigRatio`,
  `Papers.arxiv_2104_14499.riccatiTrigRatioSigned`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatio`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatioSigned`,
  `Papers.arxiv_2104_14499.riccatiTrigGen`.
- `` (Section 3, Step 4, Case 2): `Papers.arxiv_2104_14499.riccatiHypRatio`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiHypRatio`,
  `Papers.arxiv_2104_14499.riccatiHypGen`.
- `` (Section 3, Step 4, Case 3): `Papers.arxiv_2104_14499.riccatiRatRatio`,
  `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiRatRatio`,
  `Papers.arxiv_2104_14499.riccatiRatGen`.

## Formalization Notes

In Section 3 (``), Case 1 assumes `λ * μ > 0` without restricting the individual
signs of `λ` and `μ`, and writes `G'/G^2 = √(μ / λ) * ((C cos(√(μ λ) ε) + D sin(√(μ λ) ε)) /
(D cos(√(μ λ) ε) - C sin(√(μ λ) ε)))` (`Papers.arxiv_2104_14499.riccatiTrigRatio`). When
`λ > 0` and `μ > 0`, this ratio solves `(G'/G^2)' = μ + λ (G'/G^2)^2`
(`Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatio`). When `λ < 0` and `μ < 0` (so
`λ * μ > 0` still holds), the positive square root `√(μ / λ)` gives a solution to the negated
equation `w' = -μ - λ w^2` instead; this sign discrepancy is witnessed at
`(λ, μ, C, D, ε) = (-1, -2, 1, 1, 0)` by
`Papers.arxiv_2104_14499.not_hasDerivAt_riccatiTrigRatio_neg_one_neg_two` and
`Papers.arxiv_2104_14499.not_isRiccatiSolOn_riccatiTrigRatio_neg`. Replacing `√(μ / λ)` by
`√(μ * λ) / λ` (`Papers.arxiv_2104_14499.riccatiTrigRatioSigned`) resolves the discrepancy for
all `λ * μ > 0` (`Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatioSigned`), while
agreeing with `Papers.arxiv_2104_14499.riccatiTrigRatio` up to sign and therefore matching
identically on all even powers (`Papers.arxiv_2104_14499.riccatiTrigRatio_sq_eq_signed`,
`Papers.arxiv_2104_14499.laurentDegTwo_riccatiTrigRatio_eq_signed`).
-/

public section

namespace Papers.arxiv_2104_14499

open Filter Set Topology ODE

/-! ### 1. Differential Ratio `(G'/G^2)` and Generating Functions -/

/-- The differential ratio `G'(ε) / (G(ε)) ^ 2` of a real function `G` at `ε`. -/
noncomputable def invSqDerivRatio (G : ℝ → ℝ) (ε : ℝ) : ℝ :=
  deriv G ε / (G ε) ^ 2

/-- Explicit defining formula for `Papers.arxiv_2104_14499.invSqDerivRatio`. -/
theorem invSqDerivRatio_def (G : ℝ → ℝ) (ε : ℝ) :
    invSqDerivRatio G ε = deriv G ε / (G ε) ^ 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2104_14499.invSqDerivRatio`. -/
@[simp, grind =]
theorem invSqDerivRatio_apply (G : ℝ → ℝ) (ε : ℝ) :
    invSqDerivRatio G ε = deriv G ε / (G ε) ^ 2 := by rfl

/-- If `H` has derivative `w'` at `ε` and `H ε ≠ 0`, then `G(s) = -(H s)⁻¹` has derivative
`w' / (H ε) ^ 2` at `ε`. -/
theorem hasDerivAt_neg_inv_of_hasDerivAt {H : ℝ → ℝ} {w' ε : ℝ}
    (hH : HasDerivAt H w' ε) (hH0 : H ε ≠ 0) :
    HasDerivAt (fun s ↦ -(H s)⁻¹) (w' / (H ε) ^ 2) ε := by
  refine (hH.inv hH0).neg.congr_deriv ?_
  ring

/-- If `H` has derivative `w'` at `ε` and `H ε ≠ 0`, then `G(s) = -(H s)⁻¹` satisfies
`invSqDerivRatio G ε = w'`. -/
theorem invSqDerivRatio_neg_inv {H : ℝ → ℝ} {w' ε : ℝ}
    (hH : HasDerivAt H w' ε) (hH0 : H ε ≠ 0) :
    invSqDerivRatio (fun s ↦ -(H s)⁻¹) ε = w' := by
  rw [invSqDerivRatio_apply, (hasDerivAt_neg_inv_of_hasDerivAt hH hH0).deriv]
  field_simp [hH0]

/-! ### 2. Autonomous Riccati Equation and Real-Analytic Bootstrapping -/

/-- On an open set `S`, a solution `w` to the constant-coefficient Riccati equation
`w' = μ + λ w ^ 2` is differentiable at every `ε ∈ S` with derivative `μ + λ (w ε) ^ 2`. -/
theorem IsRiccatiSolOn.hasDerivAt_const {mu lam : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {ε : ℝ} (hε : ε ∈ S) :
    HasDerivAt w (mu + lam * w ε ^ 2) ε := by
  refine (((isRiccatiSolOn_iff.mp hw ε hε).hasDerivAt (hS.mem_nhds hε))).congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]

/-- Pointwise `deriv` formula for a constant-coefficient Riccati solution on an open set `S`. -/
theorem IsRiccatiSolOn.deriv_const {mu lam : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {ε : ℝ} (hε : ε ∈ S) :
    deriv w ε = mu + lam * w ε ^ 2 :=
  (IsRiccatiSolOn.hasDerivAt_const hS hw hε).deriv

private lemma analyticAt_of_isRiccatiSolOn_const {mu lam : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {ε : ℝ} (hε : ε ∈ S) :
    AnalyticAt ℝ w ε := by
  let P : ℝ → ℝ := fun z ↦ mu + lam * z ^ 2
  have hP : ∀ z : ℝ, AnalyticAt ℝ P z := fun z ↦
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  obtain ⟨Z, hZ_an, hZ_eq, hZ_ode, _⟩ :=
    exists_unique_analyticAt_autonomous_ode_cauchy (t₀ := ε) (hP (w ε))
  have hw_ev : ∀ᶠ s in 𝓝 ε, HasDerivAt w (P (w s)) s := by
    filter_upwards [hS.mem_nhds hε] with s hs
    exact IsRiccatiSolOn.hasDerivAt_const hS hw hs
  have h_ev : w =ᶠ[𝓝 ε] Z :=
    eventuallyEq_of_hasDerivAt_autonomous_ode hZ_eq.symm (hP (w ε)) hw_ev hZ_ode
  exact hZ_an.congr h_ev.symm

/-- Every constant-coefficient Riccati solution on an open set `S` is real-analytic (`C^ω`) on
`S`. -/
theorem IsRiccatiSolOn.contDiffOn_const {mu lam : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S) :
    ContDiffOn ℝ ⊤ w S :=
  AnalyticOnNhd.contDiffOn_of_completeSpace fun _ hε ↦
    analyticAt_of_isRiccatiSolOn_const hS hw hε

/-- Every constant-coefficient Riccati solution on an open set `S` is `C^n` at every `ε ∈ S` for
every regularity index `n : WithTop ℕ∞`. -/
theorem IsRiccatiSolOn.contDiffAt_const {mu lam : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {n : WithTop ℕ∞} {ε : ℝ} (hε : ε ∈ S) :
    ContDiffAt ℝ n w ε :=
  (analyticAt_of_isRiccatiSolOn_const hS hw hε).contDiffAt

/-! ### 3. Homogeneous Balancing Degree and Degree-Two Laurent Expansion -/

/-- Homogeneous balancing degree `M + q` of the `q`-th derivative of an order-`M` Laurent
ansatz. -/
def balanceDerivDeg (M q : ℕ) : ℕ := M + q

/-- Explicit defining formula for `Papers.arxiv_2104_14499.balanceDerivDeg`. -/
theorem balanceDerivDeg_def (M q : ℕ) : balanceDerivDeg M q = M + q := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.balanceDerivDeg`. -/
@[simp, grind =]
theorem balanceDerivDeg_apply (M q : ℕ) : balanceDerivDeg M q = M + q := by rfl

/-- Homogeneous balancing degree `M * r + s * (q + M)` of a nonlinear differential monomial
`U^r (d^q U / dε^q)^s`. -/
def balanceMonomialDeg (M r q s : ℕ) : ℕ := M * r + s * (q + M)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.balanceMonomialDeg`. -/
theorem balanceMonomialDeg_def (M r q s : ℕ) :
    balanceMonomialDeg M r q s = M * r + s * (q + M) := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.balanceMonomialDeg`. -/
@[simp, grind =]
theorem balanceMonomialDeg_apply (M r q s : ℕ) :
    balanceMonomialDeg M r q s = M * r + s * (q + M) := by rfl

/-- Balancing a quadratic nonlinearity `U^2` against a second-order derivative `U''` selects
balancing degree `M = 2`. -/
theorem balance_quad_secondOrder_iff (M : ℕ) :
    balanceMonomialDeg M 2 0 0 = balanceDerivDeg M 2 ↔ M = 2 := by
  simp only [balanceMonomialDeg_apply, balanceDerivDeg_apply]
  omega

/-- Finite Laurent expansion `a₀ + ∑ i ∈ [1, M], (a i * (w ε)^i + b i * ((w ε)^i)⁻¹)` of
order `M` in a profile `w`. -/
noncomputable def laurentExpansion (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (w : ℝ → ℝ) (ε : ℝ) : ℝ :=
  a₀ + ∑ i ∈ Finset.Icc 1 M, (a i * (w ε) ^ i + b i * ((w ε) ^ i)⁻¹)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.laurentExpansion`. -/
theorem laurentExpansion_def (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    laurentExpansion M a₀ a b w ε =
      a₀ + ∑ i ∈ Finset.Icc 1 M, (a i * (w ε) ^ i + b i * ((w ε) ^ i)⁻¹) := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.laurentExpansion`. -/
@[simp]
theorem laurentExpansion_apply (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    laurentExpansion M a₀ a b w ε =
      a₀ + ∑ i ∈ Finset.Icc 1 M, (a i * (w ε) ^ i + b i * ((w ε) ^ i)⁻¹) := by rfl

/-- Degree-two Laurent expansion `a₀ + a₁ w + a₂ w^2 + b₁ w⁻¹ + b₂ (w^2)⁻¹`. -/
noncomputable def laurentDegTwo (a₀ a₁ a₂ b₁ b₂ : ℝ) (w : ℝ → ℝ) (ε : ℝ) : ℝ :=
  a₀ + a₁ * w ε + a₂ * (w ε) ^ 2 + b₁ * (w ε)⁻¹ + b₂ * ((w ε) ^ 2)⁻¹

/-- Explicit defining formula for `Papers.arxiv_2104_14499.laurentDegTwo`. -/
theorem laurentDegTwo_def (a₀ a₁ a₂ b₁ b₂ : ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    laurentDegTwo a₀ a₁ a₂ b₁ b₂ w ε =
      a₀ + a₁ * w ε + a₂ * (w ε) ^ 2 + b₁ * (w ε)⁻¹ + b₂ * ((w ε) ^ 2)⁻¹ := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.laurentDegTwo`. -/
@[simp, grind =]
theorem laurentDegTwo_apply (a₀ a₁ a₂ b₁ b₂ : ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    laurentDegTwo a₀ a₁ a₂ b₁ b₂ w ε =
      a₀ + a₁ * w ε + a₂ * (w ε) ^ 2 + b₁ * (w ε)⁻¹ + b₂ * ((w ε) ^ 2)⁻¹ := by rfl

/-- For `M = 2` , `Papers.arxiv_2104_14499.laurentExpansion` coincides pointwise with
`Papers.arxiv_2104_14499.laurentDegTwo` . -/
theorem laurentExpansion_two_eq_laurentDegTwo (a₀ : ℝ) (a b : ℕ → ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    laurentExpansion 2 a₀ a b w ε =
      laurentDegTwo a₀ (a 1) (a 2) (b 1) (b 2) w ε := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [laurentExpansion_def, hIcc, Finset.sum_pair (by decide), laurentDegTwo_def]
  simp only [pow_one]
  ring

/-- Regularity of the degree-two Laurent ansatz `Papers.arxiv_2104_14499.laurentDegTwo` : at any
`ε` in an open domain `S` of an autonomous Riccati solution `w` , if either `b₁ = b₂ = 0` or
`w ε ≠ 0` , then `laurentDegTwo a₀ a₁ a₂ b₁ b₂ w` is real-analytic (`C^ω`) at `ε` . -/
theorem contDiffAt_laurentDegTwo {mu lam a₀ a₁ a₂ b₁ b₂ : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {ε : ℝ} (hε : ε ∈ S) (hb : (b₁ = 0 ∧ b₂ = 0) ∨ w ε ≠ 0) :
    ContDiffAt ℝ ⊤ (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) ε := by
  have hw_an : AnalyticAt ℝ w ε := analyticAt_of_isRiccatiSolOn_const hS hw hε
  have hpoly : AnalyticAt ℝ (fun s ↦ a₀ + a₁ * w s + a₂ * (w s) ^ 2) ε :=
    (analyticAt_const.add (analyticAt_const.mul hw_an)).add
      (analyticAt_const.mul (hw_an.pow 2))
  rcases hb with ⟨rfl, rfl⟩ | hw0
  · have hfun : laurentDegTwo a₀ a₁ a₂ 0 0 w = fun s ↦ a₀ + a₁ * w s + a₂ * (w s) ^ 2 := by
      ext s
      simp only [laurentDegTwo_apply, zero_mul, add_zero]
    rw [hfun]
    exact hpoly.contDiffAt
  · have hinv₁ : AnalyticAt ℝ (fun s ↦ b₁ * (w s)⁻¹) ε :=
      analyticAt_const.mul (hw_an.inv hw0)
    have hinv₂ : AnalyticAt ℝ (fun s ↦ b₂ * ((w s) ^ 2)⁻¹) ε :=
      analyticAt_const.mul ((hw_an.pow 2).inv (pow_ne_zero 2 hw0))
    have hfun : laurentDegTwo a₀ a₁ a₂ b₁ b₂ w =
        fun s ↦ a₀ + a₁ * w s + a₂ * (w s) ^ 2 + b₁ * (w s)⁻¹ + b₂ * ((w s) ^ 2)⁻¹ := by
      ext s
      exact laurentDegTwo_def a₀ a₁ a₂ b₁ b₂ w s
    rw [hfun]
    exact ((hpoly.add hinv₁).add hinv₂).contDiffAt

/-- Second iterated derivative of `Papers.arxiv_2104_14499.laurentDegTwo` along a solution of
`w' = μ + λ w ^ 2` on an open set `S` , whenever either `b₁ = b₂ = 0` or `w ε ≠ 0` . -/
theorem iteratedDeriv_two_laurentDegTwo {mu lam a₀ a₁ a₂ b₁ b₂ : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    {ε : ℝ} (hε : ε ∈ S) (hb : (b₁ = 0 ∧ b₂ = 0) ∨ w ε ≠ 0) :
    iteratedDeriv 2 (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) ε =
      6 * mu ^ 2 * b₂ * ((w ε) ^ 4)⁻¹ +
      2 * mu ^ 2 * b₁ * ((w ε) ^ 3)⁻¹ +
      8 * mu * lam * b₂ * ((w ε) ^ 2)⁻¹ +
      2 * mu * lam * b₁ * (w ε)⁻¹ +
      (2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂) +
      2 * mu * lam * a₁ * w ε +
      8 * mu * lam * a₂ * (w ε) ^ 2 +
      2 * lam ^ 2 * a₁ * (w ε) ^ 3 +
      6 * lam ^ 2 * a₂ * (w ε) ^ 4 := by
  have hd_w : ∀ s ∈ S, HasDerivAt w (mu + lam * (w s) ^ 2) s :=
    fun s hs ↦ IsRiccatiSolOn.hasDerivAt_const hS hw hs
  have hiter : iteratedDeriv 2 (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) ε =
      deriv (deriv (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w)) ε := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rcases hb with ⟨rfl, rfl⟩ | hw0
  · let f' : ℝ → ℝ := fun s ↦ (a₁ + 2 * a₂ * w s) * (mu + lam * (w s) ^ 2)
    have hderiv_f : ∀ s ∈ S, HasDerivAt (laurentDegTwo a₀ a₁ a₂ 0 0 w) (f' s) s := by
      intro s hs
      have hfn : laurentDegTwo a₀ a₁ a₂ 0 0 w =
          fun t ↦ a₀ + a₁ * w t + a₂ * (w t) ^ 2 := by
        ext t
        simp only [laurentDegTwo_apply, zero_mul, add_zero]
      rw [hfn]
      have h1 := ((hasDerivAt_const s a₀).add ((hd_w s hs).const_mul a₁)).add
        (((hd_w s hs).pow 2).const_mul a₂)
      refine h1.congr_deriv ?_
      dsimp [f']
      ring
    have hev : deriv (laurentDegTwo a₀ a₁ a₂ 0 0 w) =ᶠ[𝓝 ε] f' := by
      filter_upwards [hS.mem_nhds hε] with s hs
      exact (hderiv_f s hs).deriv
    rw [hiter, hev.deriv_eq]
    have hd_ε := hd_w ε hε
    have hd_lin : HasDerivAt (fun s ↦ a₁ + 2 * a₂ * w s)
        (2 * a₂ * (mu + lam * (w ε) ^ 2)) ε :=
      ((hasDerivAt_const ε a₁).fun_add (hd_ε.const_mul (2 * a₂))).congr_deriv (by ring)
    have hd_quad : HasDerivAt (fun s ↦ mu + lam * (w s) ^ 2)
        (lam * (2 * w ε * (mu + lam * (w ε) ^ 2))) ε :=
      ((hasDerivAt_const ε mu).fun_add ((hd_ε.pow 2).const_mul lam)).congr_deriv (by ring)
    have hd_f' : HasDerivAt f'
        (2 * a₂ * (mu + lam * (w ε) ^ 2) * (mu + lam * (w ε) ^ 2) +
          (a₁ + 2 * a₂ * w ε) * (lam * (2 * w ε * (mu + lam * (w ε) ^ 2)))) ε :=
      hd_lin.fun_mul hd_quad
    rw [hd_f'.deriv]
    ring
  · let f' : ℝ → ℝ := fun s ↦
      (a₁ + 2 * a₂ * w s - b₁ * ((w s) ^ 2)⁻¹ - 2 * b₂ * ((w s) ^ 3)⁻¹) *
        (mu + lam * (w s) ^ 2)
    have hderiv_f : ∀ s ∈ S, w s ≠ 0 →
        HasDerivAt (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) (f' s) s := by
      intro s hs hws0
      have hds := hd_w s hs
      have hfn : laurentDegTwo a₀ a₁ a₂ b₁ b₂ w = fun t ↦
          a₀ + a₁ * w t + a₂ * (w t) ^ 2 + b₁ * (w t)⁻¹ + b₂ * ((w t) ^ 2)⁻¹ := by
        ext t
        exact laurentDegTwo_def a₀ a₁ a₂ b₁ b₂ w t
      rw [hfn]
      have hpoly := ((hasDerivAt_const s a₀).fun_add (hds.const_mul a₁)).fun_add
        ((hds.pow 2).const_mul a₂)
      have hinv1 := (hds.inv hws0).const_mul b₁
      have hinv2 := ((hds.pow 2).inv (pow_ne_zero 2 hws0)).const_mul b₂
      refine ((hpoly.fun_add hinv1).fun_add hinv2).congr_deriv ?_
      dsimp [f']
      field_simp [hws0]
      ring
    have hev : deriv (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) =ᶠ[𝓝 ε] f' := by
      have hcont : ContinuousAt w ε := (hd_w ε hε).continuousAt
      filter_upwards [hS.mem_nhds hε, hcont.eventually_ne hw0] with s hs hws0
      exact (hderiv_f s hs hws0).deriv
    rw [hiter, hev.deriv_eq]
    have hd_ε := hd_w ε hε
    have hd_lin : HasDerivAt (fun s ↦ a₁ + 2 * a₂ * w s)
        (2 * a₂ * (mu + lam * (w ε) ^ 2)) ε :=
      ((hasDerivAt_const ε a₁).fun_add (hd_ε.const_mul (2 * a₂))).congr_deriv (by ring)
    have hd_inv2 : HasDerivAt (fun s ↦ b₁ * ((w s) ^ 2)⁻¹)
        (b₁ * (-(2 * w ε * (mu + lam * (w ε) ^ 2)) / ((w ε) ^ 2) ^ 2)) ε :=
      (((hd_ε.pow 2).inv (pow_ne_zero 2 hw0)).const_mul b₁).congr_deriv
        (by simp only [Pi.pow_apply]; ring)
    have hd_inv3 : HasDerivAt (fun s ↦ 2 * b₂ * ((w s) ^ 3)⁻¹)
        (2 * b₂ * (-(3 * (w ε) ^ 2 * (mu + lam * (w ε) ^ 2)) / ((w ε) ^ 3) ^ 2)) ε :=
      (((hd_ε.pow 3).inv (pow_ne_zero 3 hw0)).const_mul (2 * b₂)).congr_deriv
        (by simp only [Pi.pow_apply]; ring)
    have hd_quad : HasDerivAt (fun s ↦ mu + lam * (w s) ^ 2)
        (lam * (2 * w ε * (mu + lam * (w ε) ^ 2))) ε :=
      ((hasDerivAt_const ε mu).fun_add ((hd_ε.pow 2).const_mul lam)).congr_deriv (by ring)
    have hd_f' : HasDerivAt f'
        ((2 * a₂ * (mu + lam * (w ε) ^ 2) -
          b₁ * (-(2 * w ε * (mu + lam * (w ε) ^ 2)) / ((w ε) ^ 2) ^ 2) -
          2 * b₂ * (-(3 * (w ε) ^ 2 * (mu + lam * (w ε) ^ 2)) / ((w ε) ^ 3) ^ 2)) *
          (mu + lam * (w ε) ^ 2) +
          (a₁ + 2 * a₂ * w ε - b₁ * ((w ε) ^ 2)⁻¹ - 2 * b₂ * ((w ε) ^ 3)⁻¹) *
            (lam * (2 * w ε * (mu + lam * (w ε) ^ 2)))) ε :=
      ((hd_lin.fun_sub hd_inv2).fun_sub hd_inv3).fun_mul hd_quad
    rw [hd_f'.deriv]
    field_simp [hw0]
    ring

/-- Expansion of `(laurentDegTwo a₀ a₁ a₂ b₁ b₂ w ε) ^ 2` into Laurent powers when `w ε ≠ 0`. -/
theorem sq_laurentDegTwo {a₀ a₁ a₂ b₁ b₂ : ℝ} {w : ℝ → ℝ} {ε : ℝ} (hw0 : w ε ≠ 0) :
    (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w ε) ^ 2 =
      b₂ ^ 2 * ((w ε) ^ 4)⁻¹ +
      2 * b₁ * b₂ * ((w ε) ^ 3)⁻¹ +
      (b₁ ^ 2 + 2 * a₀ * b₂) * ((w ε) ^ 2)⁻¹ +
      (2 * a₀ * b₁ + 2 * a₁ * b₂) * (w ε)⁻¹ +
      (a₀ ^ 2 + 2 * a₁ * b₁ + 2 * a₂ * b₂) +
      (2 * a₀ * a₁ + 2 * a₂ * b₁) * w ε +
      (a₁ ^ 2 + 2 * a₀ * a₂) * (w ε) ^ 2 +
      2 * a₁ * a₂ * (w ε) ^ 3 +
      a₂ ^ 2 * (w ε) ^ 4 := by
  rw [laurentDegTwo_def]
  field_simp [hw0]
  ring

/-- Polynomial expansion of `(laurentDegTwo a₀ a₁ a₂ 0 0 w ε) ^ 2` with no nonvanishing hypothesis
on `w ε`. -/
theorem sq_laurentDegTwo_of_b_zero (a₀ a₁ a₂ : ℝ) (w : ℝ → ℝ) (ε : ℝ) :
    (laurentDegTwo a₀ a₁ a₂ 0 0 w ε) ^ 2 =
      a₀ ^ 2 + 2 * a₀ * a₁ * w ε + (a₁ ^ 2 + 2 * a₀ * a₂) * (w ε) ^ 2 +
      2 * a₁ * a₂ * (w ε) ^ 3 + a₂ ^ 2 * (w ε) ^ 4 := by
  rw [laurentDegTwo_def]
  ring

/-! ### 4. Open Domain Helpers and Explicit Riccati Profiles -/

private lemma isOpen_ne_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsOpen {ε : ℝ | f ε ≠ 0} :=
  isOpen_ne.preimage hf

private lemma isOpen_sep_ne_zero_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) : IsOpen {ε : ℝ | ε ∈ U ∧ f ε ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro ε hε
  have hmem : U ∈ 𝓝 ε := hU.mem_nhds hε.1
  exact Filter.inter_mem hmem ((hf.continuousAt hmem).eventually_ne hε.2)

/-! #### 4.1 Trigonometric Profile (`λ * μ > 0`) -/

/-- Numerator `C cos(√(μ λ) ε) + D sin(√(μ λ) ε)` of the trigonometric Riccati profile. -/
noncomputable def riccatiTrigNum (lam mu C D ε : ℝ) : ℝ :=
  C * Real.cos (Real.sqrt (mu * lam) * ε) + D * Real.sin (Real.sqrt (mu * lam) * ε)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigNum`. -/
theorem riccatiTrigNum_def (lam mu C D ε : ℝ) :
    riccatiTrigNum lam mu C D ε =
      C * Real.cos (Real.sqrt (mu * lam) * ε) + D * Real.sin (Real.sqrt (mu * lam) * ε) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigNum`. -/
@[simp, grind =]
theorem riccatiTrigNum_apply (lam mu C D ε : ℝ) :
    riccatiTrigNum lam mu C D ε =
      C * Real.cos (Real.sqrt (mu * lam) * ε) + D * Real.sin (Real.sqrt (mu * lam) * ε) := by
  rfl

/-- Denominator `D cos(√(μ λ) ε) - C sin(√(μ λ) ε)` of the trigonometric Riccati profile. -/
noncomputable def riccatiTrigDenom (lam mu C D ε : ℝ) : ℝ :=
  D * Real.cos (Real.sqrt (mu * lam) * ε) - C * Real.sin (Real.sqrt (mu * lam) * ε)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigDenom`. -/
theorem riccatiTrigDenom_def (lam mu C D ε : ℝ) :
    riccatiTrigDenom lam mu C D ε =
      D * Real.cos (Real.sqrt (mu * lam) * ε) - C * Real.sin (Real.sqrt (mu * lam) * ε) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigDenom`. -/
@[simp, grind =]
theorem riccatiTrigDenom_apply (lam mu C D ε : ℝ) :
    riccatiTrigDenom lam mu C D ε =
      D * Real.cos (Real.sqrt (mu * lam) * ε) - C * Real.sin (Real.sqrt (mu * lam) * ε) := by
  rfl

/-- Trigonometric Riccati profile with positive prefactor `√(μ / λ)`. -/
noncomputable def riccatiTrigRatio (lam mu C D ε : ℝ) : ℝ :=
  Real.sqrt (mu / lam) * (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigRatio`. -/
theorem riccatiTrigRatio_def (lam mu C D ε : ℝ) :
    riccatiTrigRatio lam mu C D ε =
      Real.sqrt (mu / lam) * (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigRatio`. -/
@[simp, grind =]
theorem riccatiTrigRatio_apply (lam mu C D ε : ℝ) :
    riccatiTrigRatio lam mu C D ε =
      Real.sqrt (mu / lam) * (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε) := by
  rfl

/-- Signed trigonometric Riccati profile with prefactor `√(μ * λ) / λ`. -/
noncomputable def riccatiTrigRatioSigned (lam mu C D ε : ℝ) : ℝ :=
  (Real.sqrt (mu * lam) / lam) * (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigRatioSigned`. -/
theorem riccatiTrigRatioSigned_def (lam mu C D ε : ℝ) :
    riccatiTrigRatioSigned lam mu C D ε =
      (Real.sqrt (mu * lam) / lam) *
        (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigRatioSigned`. -/
@[simp, grind =]
theorem riccatiTrigRatioSigned_apply (lam mu C D ε : ℝ) :
    riccatiTrigRatioSigned lam mu C D ε =
      (Real.sqrt (mu * lam) / lam) *
        (riccatiTrigNum lam mu C D ε / riccatiTrigDenom lam mu C D ε) := by
  rfl

private lemma continuous_riccatiTrigNum (lam mu C D : ℝ) :
    Continuous (riccatiTrigNum lam mu C D) := by
  have hfn : riccatiTrigNum lam mu C D = fun ε ↦
      C * Real.cos (Real.sqrt (mu * lam) * ε) + D * Real.sin (Real.sqrt (mu * lam) * ε) :=
    funext (riccatiTrigNum_def lam mu C D)
  rw [hfn]
  fun_prop

private lemma continuous_riccatiTrigDenom (lam mu C D : ℝ) :
    Continuous (riccatiTrigDenom lam mu C D) := by
  have hfn : riccatiTrigDenom lam mu C D = fun ε ↦
      D * Real.cos (Real.sqrt (mu * lam) * ε) - C * Real.sin (Real.sqrt (mu * lam) * ε) :=
    funext (riccatiTrigDenom_def lam mu C D)
  rw [hfn]
  fun_prop

private lemma isOpen_riccatiTrigDom (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0} :=
  isOpen_ne_zero_of_continuous (continuous_riccatiTrigDenom lam mu C D)

private lemma isOpen_riccatiTrigBipoleDom (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0} :=
  (isOpen_riccatiTrigDom lam mu C D).inter
    (isOpen_ne_zero_of_continuous (continuous_riccatiTrigNum lam mu C D))

private lemma hasDerivAt_riccatiTrigNum (lam mu C D ε : ℝ) :
    HasDerivAt (riccatiTrigNum lam mu C D)
      (Real.sqrt (mu * lam) * riccatiTrigDenom lam mu C D ε) ε := by
  have hfn : riccatiTrigNum lam mu C D = fun s ↦
      C * Real.cos (Real.sqrt (mu * lam) * s) + D * Real.sin (Real.sqrt (mu * lam) * s) :=
    funext (riccatiTrigNum_def lam mu C D)
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ Real.sqrt (mu * lam) * s) (Real.sqrt (mu * lam)) ε := by
    simpa using (hasDerivAt_id ε).const_mul (Real.sqrt (mu * lam))
  have hcos := ((Real.hasDerivAt_cos _).comp ε hlin).const_mul C
  have hsin := ((Real.hasDerivAt_sin _).comp ε hlin).const_mul D
  refine (hcos.add hsin).congr_deriv ?_
  rw [riccatiTrigDenom_apply]
  ring

private lemma hasDerivAt_riccatiTrigDenom (lam mu C D ε : ℝ) :
    HasDerivAt (riccatiTrigDenom lam mu C D)
      (-Real.sqrt (mu * lam) * riccatiTrigNum lam mu C D ε) ε := by
  have hfn : riccatiTrigDenom lam mu C D = fun s ↦
      D * Real.cos (Real.sqrt (mu * lam) * s) - C * Real.sin (Real.sqrt (mu * lam) * s) :=
    funext (riccatiTrigDenom_def lam mu C D)
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ Real.sqrt (mu * lam) * s) (Real.sqrt (mu * lam)) ε := by
    simpa using (hasDerivAt_id ε).const_mul (Real.sqrt (mu * lam))
  have hcos := ((Real.hasDerivAt_cos _).comp ε hlin).const_mul D
  have hsin := ((Real.hasDerivAt_sin _).comp ε hlin).const_mul C
  refine (hcos.sub hsin).congr_deriv ?_
  rw [riccatiTrigNum_apply]
  ring

/-- For every `λ * μ > 0` , `Papers.arxiv_2104_14499.riccatiTrigRatioSigned` solves
`w' = μ + λ w ^ 2` on its nonvanishing denominator domain. -/
theorem isRiccatiSolOn_riccatiTrigRatioSigned {lam mu : ℝ} (hpos : 0 < lam * mu) (C D : ℝ) :
    IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) (riccatiTrigRatioSigned lam mu C D)
      {ε | riccatiTrigDenom lam mu C D ε ≠ 0} := by
  rw [isRiccatiSolOn_iff]
  intro ε hε
  have hden : riccatiTrigDenom lam mu C D ε ≠ 0 := hε
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hmula : 0 ≤ mu * lam := (mul_comm mu lam ▸ hpos.le)
  have hsq : Real.sqrt (mu * lam) ^ 2 = mu * lam := Real.sq_sqrt hmula
  have hfn : riccatiTrigRatioSigned lam mu C D = fun s ↦
      (Real.sqrt (mu * lam) / lam) *
        (riccatiTrigNum lam mu C D s / riccatiTrigDenom lam mu C D s) :=
    funext (riccatiTrigRatioSigned_def lam mu C D)
  rw [hfn]
  have hdiv := ((hasDerivAt_riccatiTrigNum lam mu C D ε).div
    (hasDerivAt_riccatiTrigDenom lam mu C D ε) hden).const_mul (Real.sqrt (mu * lam) / lam)
  refine hdiv.hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  field_simp [hlam, hden]
  rw [hsq]
  ring

/-- For every `λ * μ > 0` , the denominator domain of
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` is open in `ℝ` and
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` solves `w' = μ + λ w ^ 2` on it. -/
theorem isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned {lam mu : ℝ} (hpos : 0 < lam * mu)
    (C D : ℝ) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0} ∧
      IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) (riccatiTrigRatioSigned lam mu C D)
        {ε | riccatiTrigDenom lam mu C D ε ≠ 0} :=
  ⟨isOpen_riccatiTrigDom lam mu C D, isRiccatiSolOn_riccatiTrigRatioSigned hpos C D⟩

/-- For every `λ * μ > 0`, the joint nonvanishing bipole domain of the trigonometric profile is
open in `ℝ` and `Papers.arxiv_2104_14499.riccatiTrigRatioSigned` solves `w' =
  μ + λ w ^ 2` on it. -/
theorem isOpen_and_isRiccatiSolOn_riccatiTrigBipole {lam mu : ℝ} (hpos : 0 < lam * mu)
    (C D : ℝ) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0} ∧
      IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) (riccatiTrigRatioSigned lam mu C D)
        {ε | riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0} :=
  ⟨isOpen_riccatiTrigBipoleDom lam mu C D,
    (isRiccatiSolOn_riccatiTrigRatioSigned hpos C D).mono fun _ h ↦ h.1⟩

/-- When `0 < λ` and `0 < μ`, `Papers.arxiv_2104_14499.riccatiTrigRatio` agrees everywhere with
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned`. -/
private lemma riccatiTrigRatio_eq_signed_of_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (C D ε : ℝ) :
    riccatiTrigRatio lam mu C D ε = riccatiTrigRatioSigned lam mu C D ε := by
  rw [riccatiTrigRatio_apply, riccatiTrigRatioSigned_apply]
  have hsqrt : Real.sqrt (mu / lam) = Real.sqrt (mu * lam) / lam := by
    calc Real.sqrt (mu / lam)
        = Real.sqrt ((mu * lam) / lam ^ 2) := by
          congr 1
          field_simp [hlam.ne']
      _ = Real.sqrt (mu * lam) / Real.sqrt (lam ^ 2) :=
          Real.sqrt_div (mul_nonneg hmu.le hlam.le) _
      _ = Real.sqrt (mu * lam) / lam := by rw [Real.sqrt_sq hlam.le]
  rw [hsqrt]

/-- When `0 < λ` and `0 < μ` , `Papers.arxiv_2104_14499.riccatiTrigRatio` solves
`w' = μ + λ w ^ 2` on its nonvanishing denominator domain. -/
theorem isRiccatiSolOn_riccatiTrigRatio {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (C D : ℝ) :
    IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) (riccatiTrigRatio lam mu C D)
      {ε | riccatiTrigDenom lam mu C D ε ≠ 0} := by
  have hpos : 0 < lam * mu := mul_pos hlam hmu
  refine (isRiccatiSolOn_riccatiTrigRatioSigned hpos C D).congr
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  intro ε _
  exact (riccatiTrigRatio_eq_signed_of_pos hlam hmu C D ε).symm

/-- At `(λ, μ, C, D) = (-1, -2, 1, 1)` , `Papers.arxiv_2104_14499.riccatiTrigRatio` has
derivative `4` at `ε = 0` . -/
theorem hasDerivAt_riccatiTrigRatio_neg_one_neg_two :
    HasDerivAt (riccatiTrigRatio (-1) (-2) 1 1) 4 0 := by
  have hpos : (0 : ℝ) < (-1) * (-2) := by norm_num
  have hsol := isRiccatiSolOn_riccatiTrigRatioSigned hpos 1 1
  have hden0 : riccatiTrigDenom (-1) (-2) 1 1 0 ≠ 0 := by
    simp [riccatiTrigDenom_apply]
  have hd_signed : HasDerivAt (riccatiTrigRatioSigned (-1) (-2) 1 1)
      ((-2 : ℝ) + (-1) * (riccatiTrigRatioSigned (-1) (-2) 1 1 0) ^ 2) 0 :=
    IsRiccatiSolOn.hasDerivAt_const (isOpen_riccatiTrigDom (-1) (-2) 1 1) hsol hden0
  have hneg_fn : riccatiTrigRatio (-1) (-2) 1 1 =
      fun ε ↦ -riccatiTrigRatioSigned (-1) (-2) 1 1 ε := by
    ext ε
    rw [riccatiTrigRatio_apply, riccatiTrigRatioSigned_apply]
    have hpre : Real.sqrt ((-2 : ℝ) / (-1)) = -(Real.sqrt ((-2 : ℝ) * (-1)) / (-1)) := by
      have h1 : (-2 : ℝ) / (-1) = 2 := by norm_num
      have h2 : (-2 : ℝ) * (-1) = 2 := by norm_num
      rw [h1, h2]
      ring
    rw [hpre]
    ring
  rw [hneg_fn]
  refine hd_signed.neg.congr_deriv ?_
  have hval : riccatiTrigRatioSigned (-1) (-2) 1 1 0 = -Real.sqrt 2 := by
    simp only [riccatiTrigRatioSigned_apply, riccatiTrigNum_apply, riccatiTrigDenom_apply,
      mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero, sub_zero, div_one]
    have hmul : (-2 : ℝ) * (-1) = 2 := by norm_num
    rw [hmul]
    ring
  rw [hval]
  norm_num

/-- Counterexample witnessing that at `(λ, μ, C, D) = (-1, -2, 1, 1)` (where `λ * μ = 2 > 0`),
`Papers.arxiv_2104_14499.riccatiTrigRatio` fails to satisfy the Riccati derivative `μ +
  λ w(0)^2` at `ε = 0`. -/
theorem not_hasDerivAt_riccatiTrigRatio_neg_one_neg_two :
    ¬ HasDerivAt (riccatiTrigRatio (-1) (-2) 1 1)
      ((-2 : ℝ) + (-1) * (riccatiTrigRatio (-1) (-2) 1 1 0) ^ 2) 0 := by
  intro hbad
  have heq := hasDerivAt_riccatiTrigRatio_neg_one_neg_two.unique hbad
  have hval : riccatiTrigRatio (-1) (-2) 1 1 0 = Real.sqrt 2 := by
    simp [riccatiTrigRatio_apply, riccatiTrigNum_apply, riccatiTrigDenom_apply]
  rw [hval] at heq
  norm_num at heq

/-- Counterexample witnessing that for negative parameters `(λ, μ) = (-1, -2)` (`λ * μ > 0`),
`Papers.arxiv_2104_14499.riccatiTrigRatio` does not satisfy
`IsRiccatiSolOn (fun _ ↦ -2) 0 (fun _ ↦ -1)` on its regular domain. -/
theorem not_isRiccatiSolOn_riccatiTrigRatio_neg :
    ¬ IsRiccatiSolOn (fun _ ↦ (-2 : ℝ)) 0 (fun _ ↦ (-1 : ℝ))
      (riccatiTrigRatio (-1) (-2) 1 1) {ε | riccatiTrigDenom (-1) (-2) 1 1 ε ≠ 0} := by
  intro hsol
  have hden0 : riccatiTrigDenom (-1) (-2) 1 1 0 ≠ 0 := by
    simp [riccatiTrigDenom_apply]
  exact not_hasDerivAt_riccatiTrigRatio_neg_one_neg_two
    (IsRiccatiSolOn.hasDerivAt_const (isOpen_riccatiTrigDom (-1) (-2) 1 1) hsol hden0)

/-- Concrete witness bundling all negative-parameter counterexample properties at
`(λ, μ, C, D, ε) = (-1, -2, 1, 1, 0)`. -/
theorem riccatiTrigRatio_neg_erratum_witness :
    (0 : ℝ) < (-1) * (-2) ∧
    riccatiTrigDenom (-1) (-2) 1 1 0 = 1 ∧
    HasDerivAt (riccatiTrigRatio (-1) (-2) 1 1) 4 0 ∧
    ¬ IsRiccatiSolOn (fun _ ↦ (-2 : ℝ)) 0 (fun _ ↦ (-1 : ℝ))
      (riccatiTrigRatio (-1) (-2) 1 1) {ε | riccatiTrigDenom (-1) (-2) 1 1 ε ≠ 0} :=
  ⟨by norm_num, by simp [riccatiTrigDenom_apply], hasDerivAt_riccatiTrigRatio_neg_one_neg_two,
    not_isRiccatiSolOn_riccatiTrigRatio_neg⟩

/-- Whenever `0 < λ * μ`, the squares of `Papers.arxiv_2104_14499.riccatiTrigRatio` and
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` agree everywhere. -/
theorem riccatiTrigRatio_sq_eq_signed {lam mu : ℝ} (hpos : 0 < lam * mu) (C D ε : ℝ) :
    (riccatiTrigRatio lam mu C D ε) ^ 2 = (riccatiTrigRatioSigned lam mu C D ε) ^ 2 := by
  rw [riccatiTrigRatio_apply, riccatiTrigRatioSigned_apply, mul_pow, mul_pow]
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hdiv_nonneg : 0 ≤ mu / lam := by
    rcases mul_pos_iff.mp hpos with ⟨hl, hm⟩ | ⟨hl, hm⟩
    · exact div_nonneg hm.le hl.le
    · exact div_nonneg_of_nonpos hm.le hl.le
  have hmul_nonneg : 0 ≤ mu * lam := (mul_comm mu lam ▸ hpos.le)
  have hlhs : (Real.sqrt (mu / lam)) ^ 2 = mu / lam := Real.sq_sqrt hdiv_nonneg
  have hrhs : (Real.sqrt (mu * lam) / lam) ^ 2 = mu * lam / lam ^ 2 := by
    rw [div_pow, Real.sq_sqrt hmul_nonneg]
  rw [hlhs, hrhs]
  field_simp [hlam]

/-- Whenever `0 < λ * μ`, the inverse squares of `Papers.arxiv_2104_14499.riccatiTrigRatio` and
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` agree everywhere. -/
theorem riccatiTrigRatio_inv_sq_eq_signed {lam mu : ℝ} (hpos : 0 < lam * mu) (C D ε : ℝ) :
    ((riccatiTrigRatio lam mu C D ε) ^ 2)⁻¹ =
      ((riccatiTrigRatioSigned lam mu C D ε) ^ 2)⁻¹ := by
  rw [riccatiTrigRatio_sq_eq_signed hpos C D ε]

/-- Whenever `0 < λ * μ` , the `(-2)` integer powers of
`Papers.arxiv_2104_14499.riccatiTrigRatio` and
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` agree everywhere. -/
theorem riccatiTrigRatio_zpow_neg_two_eq_signed {lam mu : ℝ} (hpos : 0 < lam * mu) (C D ε : ℝ) :
    (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) =
      (riccatiTrigRatioSigned lam mu C D ε) ^ (-2 : ℤ) := by
  simp only [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    riccatiTrigRatio_sq_eq_signed hpos C D ε]

/-- Whenever `0 < λ * μ` , an even degree-two Laurent expansion (`a₁ = b₁ = 0`) takes identical
values on `Papers.arxiv_2104_14499.riccatiTrigRatio` and
`Papers.arxiv_2104_14499.riccatiTrigRatioSigned` . -/
theorem laurentDegTwo_riccatiTrigRatio_eq_signed {lam mu : ℝ} (hpos : 0 < lam * mu)
    (a₀ a₂ b₂ C D ε : ℝ) :
    laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatio lam mu C D) ε =
      laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatioSigned lam mu C D) ε := by
  simp only [laurentDegTwo_apply, zero_mul, add_zero, riccatiTrigRatio_sq_eq_signed hpos C D ε]

private lemma div_pos_of_mul_pos {lam mu : ℝ} (hpos : 0 < lam * mu) : 0 < mu / lam := by
  rcases mul_pos_iff.mp hpos with ⟨hl, hm⟩ | ⟨hl, hm⟩
  · exact div_pos hm hl
  · exact div_pos_of_neg_of_neg hm hl

/-- Nonvanishing of `Papers.arxiv_2104_14499.riccatiTrigRatioSigned` when `0 < λ * μ` and both
numerator and denominator are nonzero. -/
theorem riccatiTrigRatioSigned_ne_zero {lam mu : ℝ} (hpos : 0 < lam * mu) {C D ε : ℝ}
    (hden : riccatiTrigDenom lam mu C D ε ≠ 0) (hnum : riccatiTrigNum lam mu C D ε ≠ 0) :
    riccatiTrigRatioSigned lam mu C D ε ≠ 0 := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hsqrt : Real.sqrt (mu * lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_comm mu lam ▸ hpos)).ne'
  rw [riccatiTrigRatioSigned_apply]
  exact mul_ne_zero (div_ne_zero hsqrt hlam) (div_ne_zero hnum hden)

/-- Nonvanishing of `Papers.arxiv_2104_14499.riccatiTrigRatio` when `0 < λ * μ` and both
numerator and denominator are nonzero. -/
theorem riccatiTrigRatio_ne_zero {lam mu : ℝ} (hpos : 0 < lam * mu) {C D ε : ℝ}
    (hden : riccatiTrigDenom lam mu C D ε ≠ 0) (hnum : riccatiTrigNum lam mu C D ε ≠ 0) :
    riccatiTrigRatio lam mu C D ε ≠ 0 := by
  have hsqrt : Real.sqrt (mu / lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos_of_mul_pos hpos)).ne'
  rw [riccatiTrigRatio_apply]
  exact mul_ne_zero hsqrt (div_ne_zero hnum hden)

private lemma riccatiTrigDenom_zero_ne_zero {lam mu C D : ℝ} (hD : D ≠ 0) :
    riccatiTrigDenom lam mu C D 0 ≠ 0 := by
  simpa [riccatiTrigDenom_apply] using hD

private lemma riccatiTrigNum_zero_ne_zero {lam mu C D : ℝ} (hC : C ≠ 0) :
    riccatiTrigNum lam mu C D 0 ≠ 0 := by
  simpa [riccatiTrigNum_apply] using hC

/-- Non-emptiness witness for the joint nonvanishing bipole domain of the trigonometric profile
whenever `0 < λ * μ` and `C ≠ 0 ∨ D ≠ 0`. -/
theorem exists_riccatiTrigBipoleDom {lam mu C D : ℝ} (hpos : 0 < lam * mu)
    (hCD : C ≠ 0 ∨ D ≠ 0) :
    ∃ ε : ℝ, riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0 := by
  set ω := Real.sqrt (mu * lam)
  have hω : 0 < ω := Real.sqrt_pos.mpr (mul_comm lam mu ▸ hpos)
  have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
  have harg : ω * (Real.pi / (4 * ω)) = Real.pi / 4 := by
    field_simp [hω.ne']
  by_cases hC : C = 0
  · have hD : D ≠ 0 := hCD.resolve_left (not_not.mpr hC)
    refine ⟨Real.pi / (4 * ω), ?_, ?_⟩ <;>
      simp [riccatiTrigDenom_apply, riccatiTrigNum_apply, ω, harg, hC,
        Real.cos_pi_div_four, Real.sin_pi_div_four, hD, hs2]
  · by_cases hD : D = 0
    · refine ⟨Real.pi / (4 * ω), ?_, ?_⟩ <;>
        simp [riccatiTrigDenom_apply, riccatiTrigNum_apply, ω, harg, hD,
          Real.cos_pi_div_four, Real.sin_pi_div_four, hC, hs2]
    · exact ⟨0, riccatiTrigDenom_zero_ne_zero hD, riccatiTrigNum_zero_ne_zero hC⟩

/-- Non-emptiness witness for the denominator domain of the trigonometric profile whenever
`0 < λ * μ` and `C ≠ 0 ∨ D ≠ 0`. -/
theorem exists_riccatiTrigDom {lam mu C D : ℝ} (hpos : 0 < lam * mu) (hCD : C ≠ 0 ∨ D ≠ 0) :
    ∃ ε : ℝ, riccatiTrigDenom lam mu C D ε ≠ 0 := by
  obtain ⟨ε, hden, _⟩ := exists_riccatiTrigBipoleDom hpos hCD
  exact ⟨ε, hden⟩

/-- Explicit logarithmic antiderivative `H(ε) = 1 - log |riccatiTrigDenom lam mu C D ε| / λ` for
the signed trigonometric Riccati profile. -/
noncomputable def riccatiTrigAntideriv (lam mu C D ε : ℝ) : ℝ :=
  1 - Real.log |riccatiTrigDenom lam mu C D ε| / lam

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigAntideriv`. -/
theorem riccatiTrigAntideriv_def (lam mu C D ε : ℝ) :
    riccatiTrigAntideriv lam mu C D ε =
      1 - Real.log |riccatiTrigDenom lam mu C D ε| / lam := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigAntideriv`. -/
@[simp, grind =]
theorem riccatiTrigAntideriv_apply (lam mu C D ε : ℝ) :
    riccatiTrigAntideriv lam mu C D ε =
      1 - Real.log |riccatiTrigDenom lam mu C D ε| / lam := by
  rfl

/-- Explicit generating function `G = -H⁻¹` producing the trigonometric `(G'/G^2)` profile. -/
noncomputable def riccatiTrigGen (lam mu C D ε : ℝ) : ℝ :=
  -(riccatiTrigAntideriv lam mu C D ε)⁻¹

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiTrigGen`. -/
theorem riccatiTrigGen_def (lam mu C D ε : ℝ) :
    riccatiTrigGen lam mu C D ε = -(riccatiTrigAntideriv lam mu C D ε)⁻¹ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiTrigGen`. -/
@[simp, grind =]
theorem riccatiTrigGen_apply (lam mu C D ε : ℝ) :
    riccatiTrigGen lam mu C D ε = -(riccatiTrigAntideriv lam mu C D ε)⁻¹ := by
  rfl

private lemma isOpen_riccatiTrigGenDom_aux (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0 ∧
      riccatiTrigAntideriv lam mu C D ε ≠ 0} := by
  have hcont : ContinuousOn (riccatiTrigAntideriv lam mu C D)
      {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0} := by
    have hfn : riccatiTrigAntideriv lam mu C D = fun s ↦
        1 - Real.log (riccatiTrigDenom lam mu C D s) / lam := by
      ext s
      simp only [riccatiTrigAntideriv_apply, Real.log_abs]
    rw [hfn]
    exact continuousOn_const.sub
      (((continuous_riccatiTrigDenom lam mu C D).continuousOn.log fun _ h ↦ h).div_const lam)
  exact isOpen_sep_ne_zero_of_continuousOn (isOpen_riccatiTrigDom lam mu C D) hcont

/-- Derivative of `Papers.arxiv_2104_14499.riccatiTrigAntideriv` wherever `riccatiTrigDenom` is
nonzero and `0 < λ * μ` . -/
theorem hasDerivAt_riccatiTrigAntideriv {lam mu : ℝ} (hpos : 0 < lam * mu) {C D ε : ℝ}
    (hden : riccatiTrigDenom lam mu C D ε ≠ 0) :
    HasDerivAt (riccatiTrigAntideriv lam mu C D) (riccatiTrigRatioSigned lam mu C D ε) ε := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hfn : riccatiTrigAntideriv lam mu C D = fun s ↦
      1 - Real.log (riccatiTrigDenom lam mu C D s) / lam := by
    ext s
    simp only [riccatiTrigAntideriv_apply, Real.log_abs]
  rw [hfn]
  have hd_log := (hasDerivAt_riccatiTrigDenom lam mu C D ε).log hden
  refine ((hasDerivAt_const ε (1 : ℝ)).sub (hd_log.div_const lam)).congr_deriv ?_
  rw [riccatiTrigRatioSigned_apply]
  field_simp [hlam, hden]
  ring

/-- The regular nonvanishing domain of `Papers.arxiv_2104_14499.riccatiTrigGen` is open and
nonempty whenever `0 < λ * μ` and `C ≠ 0 ∨ D ≠ 0` . -/
theorem isOpen_and_nonempty_riccatiTrigGenDom {lam mu C D : ℝ} (hpos : 0 < lam * mu)
    (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {ε : ℝ | riccatiTrigDenom lam mu C D ε ≠ 0 ∧
      riccatiTrigAntideriv lam mu C D ε ≠ 0} ∧
    ∃ ε : ℝ, riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigAntideriv lam mu C D ε ≠ 0 := by
  refine ⟨isOpen_riccatiTrigGenDom_aux lam mu C D, ?_⟩
  obtain ⟨ε₀, hden0, hnum0⟩ := exists_riccatiTrigBipoleDom hpos hCD
  by_cases hanti0 : riccatiTrigAntideriv lam mu C D ε₀ ≠ 0
  · exact ⟨ε₀, hden0, hanti0⟩
  · have hderiv := hasDerivAt_riccatiTrigAntideriv hpos hden0
    have hratio : riccatiTrigRatioSigned lam mu C D ε₀ ≠ 0 :=
      riccatiTrigRatioSigned_ne_zero hpos hden0 hnum0
    by_contra hnone
    push Not at hnone
    have hev : riccatiTrigAntideriv lam mu C D =ᶠ[𝓝 ε₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_riccatiTrigDom lam mu C D).mem_nhds hden0] with s hs
      exact hnone s hs
    have hd0 : HasDerivAt (riccatiTrigAntideriv lam mu C D) 0 ε₀ :=
      (hasDerivAt_const ε₀ (0 : ℝ)).congr_of_eventuallyEq hev
    exact hratio (hderiv.unique hd0)

/-- On its open regular domain, `Papers.arxiv_2104_14499.riccatiTrigGen` is nonvanishing and its
`(G'/G^2)` ratio equals `Papers.arxiv_2104_14499.riccatiTrigRatioSigned` whenever `0 < λ * μ` .
-/
theorem invSqDerivRatio_riccatiTrigGen_signed {lam mu : ℝ} (hpos : 0 < lam * mu) {C D ε : ℝ}
    (hden : riccatiTrigDenom lam mu C D ε ≠ 0)
    (hanti : riccatiTrigAntideriv lam mu C D ε ≠ 0) :
    riccatiTrigGen lam mu C D ε ≠ 0 ∧
      invSqDerivRatio (riccatiTrigGen lam mu C D) ε = riccatiTrigRatioSigned lam mu C D ε := by
  refine ⟨by rw [riccatiTrigGen_apply]; exact neg_ne_zero.mpr (inv_ne_zero hanti), ?_⟩
  have hfn : riccatiTrigGen lam mu C D = fun s ↦ -(riccatiTrigAntideriv lam mu C D s)⁻¹ :=
    funext (riccatiTrigGen_def lam mu C D)
  rw [hfn]
  exact invSqDerivRatio_neg_inv (hasDerivAt_riccatiTrigAntideriv hpos hden) hanti

/-- When `0 < λ` and `0 < μ` , `Papers.arxiv_2104_14499.riccatiTrigGen` is nonvanishing on its
open domain and its `(G'/G^2)` ratio recovers `Papers.arxiv_2104_14499.riccatiTrigRatio` . -/
theorem invSqDerivRatio_riccatiTrigGen {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {C D ε : ℝ} (hden : riccatiTrigDenom lam mu C D ε ≠ 0)
    (hanti : riccatiTrigAntideriv lam mu C D ε ≠ 0) :
    riccatiTrigGen lam mu C D ε ≠ 0 ∧
      invSqDerivRatio (riccatiTrigGen lam mu C D) ε = riccatiTrigRatio lam mu C D ε := by
  obtain ⟨hne, hratio⟩ := invSqDerivRatio_riccatiTrigGen_signed (mul_pos hlam hmu) hden hanti
  exact ⟨hne, hratio.trans (riccatiTrigRatio_eq_signed_of_pos hlam hmu C D ε).symm⟩

/-- Concrete non-emptiness witness for the trigonometric generating function at `ε = 0` when
`0 < λ * μ` and `C = D = 1`. -/
theorem riccatiTrigGen_zero_witness {lam mu : ℝ} (hpos : 0 < lam * mu) :
    riccatiTrigDenom lam mu 1 1 0 ≠ 0 ∧
    riccatiTrigAntideriv lam mu 1 1 0 ≠ 0 ∧
    riccatiTrigGen lam mu 1 1 0 ≠ 0 ∧
    invSqDerivRatio (riccatiTrigGen lam mu 1 1) 0 = riccatiTrigRatioSigned lam mu 1 1 0 := by
  have hden : riccatiTrigDenom lam mu 1 1 0 ≠ 0 := riccatiTrigDenom_zero_ne_zero one_ne_zero
  have hanti : riccatiTrigAntideriv lam mu 1 1 0 ≠ 0 := by
    simp [riccatiTrigAntideriv_apply, riccatiTrigDenom_apply]
  obtain ⟨hne, hratio⟩ := invSqDerivRatio_riccatiTrigGen_signed hpos hden hanti
  exact ⟨hden, hanti, hne, hratio⟩

/-! #### 4.2 Hyperbolic Profile (`λ * μ < 0`) -/

/-- Numerator `C sinh(2√|μ λ| ε) + C cosh(2√|μ λ| ε) + D` of the hyperbolic Riccati
profile. -/
noncomputable def riccatiHypNum (lam mu C D ε : ℝ) : ℝ :=
  C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
    C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) + D

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiHypNum`. -/
theorem riccatiHypNum_def (lam mu C D ε : ℝ) :
    riccatiHypNum lam mu C D ε =
      C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
        C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) + D := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiHypNum`. -/
@[simp, grind =]
theorem riccatiHypNum_apply (lam mu C D ε : ℝ) :
    riccatiHypNum lam mu C D ε =
      C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
        C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) + D := by
  rfl

/-- Denominator `C sinh(2√|μ λ| ε) + C cosh(2√|μ λ| ε) - D` of the hyperbolic Riccati
profile. -/
noncomputable def riccatiHypDenom (lam mu C D ε : ℝ) : ℝ :=
  C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
    C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) - D

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiHypDenom`. -/
theorem riccatiHypDenom_def (lam mu C D ε : ℝ) :
    riccatiHypDenom lam mu C D ε =
      C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
        C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) - D := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiHypDenom`. -/
@[simp, grind =]
theorem riccatiHypDenom_apply (lam mu C D ε : ℝ) :
    riccatiHypDenom lam mu C D ε =
      C * Real.sinh (2 * Real.sqrt |mu * lam| * ε) +
        C * Real.cosh (2 * Real.sqrt |mu * lam| * ε) - D := by
  rfl

/-- Hyperbolic Riccati profile `-(√|μ λ| / λ) * (riccatiHypNum / riccatiHypDenom)`. -/
noncomputable def riccatiHypRatio (lam mu C D ε : ℝ) : ℝ :=
  -(Real.sqrt |mu * lam| / lam) * (riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε)

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiHypRatio`. -/
theorem riccatiHypRatio_def (lam mu C D ε : ℝ) :
    riccatiHypRatio lam mu C D ε =
      -(Real.sqrt |mu * lam| / lam) *
        (riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiHypRatio`. -/
@[simp, grind =]
theorem riccatiHypRatio_apply (lam mu C D ε : ℝ) :
    riccatiHypRatio lam mu C D ε =
      -(Real.sqrt |mu * lam| / lam) *
        (riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε) := by
  rfl

/-- Exponential form `C exp(2√|μ λ| ε) + D` of `Papers.arxiv_2104_14499.riccatiHypNum`. -/
theorem riccatiHypNum_eq_exp (lam mu C D ε : ℝ) :
    riccatiHypNum lam mu C D ε = C * Real.exp (2 * Real.sqrt |mu * lam| * ε) + D := by
  rw [riccatiHypNum_apply, ← Real.cosh_add_sinh]
  ring

/-- Exponential form `C exp(2√|μ λ| ε) - D` of `Papers.arxiv_2104_14499.riccatiHypDenom`. -/
theorem riccatiHypDenom_eq_exp (lam mu C D ε : ℝ) :
    riccatiHypDenom lam mu C D ε = C * Real.exp (2 * Real.sqrt |mu * lam| * ε) - D := by
  rw [riccatiHypDenom_apply, ← Real.cosh_add_sinh]
  ring

private lemma continuous_riccatiHypNum (lam mu C D : ℝ) :
    Continuous (riccatiHypNum lam mu C D) := by
  have hfn : riccatiHypNum lam mu C D = fun ε ↦
      C * Real.exp (2 * Real.sqrt |mu * lam| * ε) + D :=
    funext (riccatiHypNum_eq_exp lam mu C D)
  rw [hfn]
  fun_prop

private lemma continuous_riccatiHypDenom (lam mu C D : ℝ) :
    Continuous (riccatiHypDenom lam mu C D) := by
  have hfn : riccatiHypDenom lam mu C D = fun ε ↦
      C * Real.exp (2 * Real.sqrt |mu * lam| * ε) - D :=
    funext (riccatiHypDenom_eq_exp lam mu C D)
  rw [hfn]
  fun_prop

/-- The nonvanishing denominator domain of `Papers.arxiv_2104_14499.riccatiHypRatio` is open in
`ℝ` . -/
theorem isOpen_riccatiHypDom (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiHypDenom lam mu C D ε ≠ 0} :=
  isOpen_ne_zero_of_continuous (continuous_riccatiHypDenom lam mu C D)

/-- The joint nonvanishing domain where both numerator and denominator of the hyperbolic
profile are nonzero is open in `ℝ`. -/
theorem isOpen_riccatiHypBipoleDom (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypNum lam mu C D ε ≠ 0} :=
  (isOpen_riccatiHypDom lam mu C D).inter
    (isOpen_ne_zero_of_continuous (continuous_riccatiHypNum lam mu C D))

private lemma hasDerivAt_riccatiHypNum (lam mu C D ε : ℝ) :
    HasDerivAt (riccatiHypNum lam mu C D)
      (2 * Real.sqrt |mu * lam| * (C * Real.exp (2 * Real.sqrt |mu * lam| * ε))) ε := by
  have hfn : riccatiHypNum lam mu C D = fun s ↦
      C * Real.exp (2 * Real.sqrt |mu * lam| * s) + D :=
    funext (riccatiHypNum_eq_exp lam mu C D)
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ 2 * Real.sqrt |mu * lam| * s)
      (2 * Real.sqrt |mu * lam|) ε := by
    simpa using (hasDerivAt_id ε).const_mul (2 * Real.sqrt |mu * lam|)
  refine ((hlin.exp.const_mul C).add (hasDerivAt_const ε D)).congr_deriv ?_
  ring

private lemma hasDerivAt_riccatiHypDenom (lam mu C D ε : ℝ) :
    HasDerivAt (riccatiHypDenom lam mu C D)
      (2 * Real.sqrt |mu * lam| * (C * Real.exp (2 * Real.sqrt |mu * lam| * ε))) ε := by
  have hfn : riccatiHypDenom lam mu C D = fun s ↦
      C * Real.exp (2 * Real.sqrt |mu * lam| * s) - D :=
    funext (riccatiHypDenom_eq_exp lam mu C D)
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ 2 * Real.sqrt |mu * lam| * s)
      (2 * Real.sqrt |mu * lam|) ε := by
    simpa using (hasDerivAt_id ε).const_mul (2 * Real.sqrt |mu * lam|)
  refine ((hlin.exp.const_mul C).sub (hasDerivAt_const ε D)).congr_deriv ?_
  ring

/-- For every `λ * μ < 0` , `Papers.arxiv_2104_14499.riccatiHypRatio` solves `w' = μ + λ w ^ 2`
on its nonvanishing denominator domain. -/
theorem isRiccatiSolOn_riccatiHypRatio {lam mu : ℝ} (hneg : lam * mu < 0) (C D : ℝ) :
    IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) (riccatiHypRatio lam mu C D)
      {ε | riccatiHypDenom lam mu C D ε ≠ 0} := by
  rw [isRiccatiSolOn_iff]
  intro ε hε
  have hden : riccatiHypDenom lam mu C D ε ≠ 0 := hε
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hneg.ne
  have hmula : mu * lam < 0 := mul_comm mu lam ▸ hneg
  have hsq : Real.sqrt |mu * lam| ^ 2 = -(mu * lam) := by
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hmula]
  have hfn : riccatiHypRatio lam mu C D = fun s ↦
      -(Real.sqrt |mu * lam| / lam) *
        (riccatiHypNum lam mu C D s / riccatiHypDenom lam mu C D s) :=
    funext (riccatiHypRatio_def lam mu C D)
  rw [hfn]
  have hdiv := ((hasDerivAt_riccatiHypNum lam mu C D ε).div
    (hasDerivAt_riccatiHypDenom lam mu C D ε) hden).const_mul (-(Real.sqrt |mu * lam| / lam))
  refine hdiv.hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero, riccatiHypNum_eq_exp, riccatiHypDenom_eq_exp]
  set E := C * Real.exp (2 * Real.sqrt |mu * lam| * ε)
  have hdenE : E - D ≠ 0 := (riccatiHypDenom_eq_exp lam mu C D ε).symm ▸ hden
  field_simp [hlam, hdenE]
  rw [hsq]
  ring

/-- Nonvanishing of `Papers.arxiv_2104_14499.riccatiHypRatio` when `λ * μ < 0` and both
numerator and denominator are nonzero. -/
theorem riccatiHypRatio_ne_zero {lam mu : ℝ} (hneg : lam * mu < 0) {C D ε : ℝ}
    (hden : riccatiHypDenom lam mu C D ε ≠ 0) (hnum : riccatiHypNum lam mu C D ε ≠ 0) :
    riccatiHypRatio lam mu C D ε ≠ 0 := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hneg.ne
  have hsqrt : Real.sqrt |mu * lam| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (mul_comm mu lam ▸ hneg).ne)).ne'
  rw [riccatiHypRatio_apply]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hsqrt hlam)) (div_ne_zero hnum hden)

/-- Non-emptiness witness for the joint nonvanishing domain of the hyperbolic profile when
`λ * μ < 0` and `C ≠ 0`. -/
theorem exists_riccatiHypBipoleDom {lam mu C D : ℝ} (hneg : lam * mu < 0) (hC : C ≠ 0) :
    ∃ ε : ℝ, riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypNum lam mu C D ε ≠ 0 := by
  set α := Real.sqrt |mu * lam|
  have hα : 0 < α := Real.sqrt_pos.mpr (abs_pos.mpr (mul_comm mu lam ▸ hneg).ne)
  have h2α : 2 * α ≠ 0 := by positivity
  let ε : ℝ := (|D| / |C| + 1) / (2 * α)
  have hexp_arg : 2 * α * ε = |D| / |C| + 1 := by
    dsimp [ε]
    field_simp [h2α]
  have hgt : |D| / |C| < Real.exp (2 * α * ε) := by
    rw [hexp_arg]
    have hle := Real.add_one_le_exp (|D| / |C| + 1)
    linarith
  have hCabs : 0 < |C| := abs_pos.mpr hC
  have hmul : |D| < |C * Real.exp (2 * α * ε)| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |D| = |C| * (|D| / |C|) := by field_simp [hCabs.ne']
      _ < |C| * Real.exp (2 * α * ε) := mul_lt_mul_of_pos_left hgt hCabs
  refine ⟨ε, ?_, ?_⟩
  · rw [riccatiHypDenom_eq_exp]
    intro hzero
    have heq : C * Real.exp (2 * α * ε) = D := sub_eq_zero.mp hzero
    rw [heq] at hmul
    exact lt_irrefl _ hmul
  · rw [riccatiHypNum_eq_exp]
    intro hzero
    have heq : C * Real.exp (2 * α * ε) = -D := eq_neg_of_add_eq_zero_left hzero
    rw [heq, abs_neg] at hmul
    exact lt_irrefl _ hmul

/-- Explicit antiderivative `(√|μ λ| ε - log |riccatiHypDenom lam mu C D ε|) / λ` for the
hyperbolic Riccati profile. -/
noncomputable def riccatiHypAntideriv (lam mu C D ε : ℝ) : ℝ :=
  (Real.sqrt |mu * lam| * ε - Real.log |riccatiHypDenom lam mu C D ε|) / lam

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiHypAntideriv`. -/
theorem riccatiHypAntideriv_def (lam mu C D ε : ℝ) :
    riccatiHypAntideriv lam mu C D ε =
      (Real.sqrt |mu * lam| * ε - Real.log |riccatiHypDenom lam mu C D ε|) / lam := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiHypAntideriv`. -/
@[simp, grind =]
theorem riccatiHypAntideriv_apply (lam mu C D ε : ℝ) :
    riccatiHypAntideriv lam mu C D ε =
      (Real.sqrt |mu * lam| * ε - Real.log |riccatiHypDenom lam mu C D ε|) / lam := by
  rfl

/-- Explicit generating function `G = -H⁻¹` producing the hyperbolic `(G'/G^2)` profile. -/
noncomputable def riccatiHypGen (lam mu C D ε : ℝ) : ℝ :=
  -(riccatiHypAntideriv lam mu C D ε)⁻¹

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiHypGen`. -/
theorem riccatiHypGen_def (lam mu C D ε : ℝ) :
    riccatiHypGen lam mu C D ε = -(riccatiHypAntideriv lam mu C D ε)⁻¹ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiHypGen`. -/
@[simp, grind =]
theorem riccatiHypGen_apply (lam mu C D ε : ℝ) :
    riccatiHypGen lam mu C D ε = -(riccatiHypAntideriv lam mu C D ε)⁻¹ := by
  rfl

private lemma isOpen_riccatiHypGenDom_aux (lam mu C D : ℝ) :
    IsOpen {ε : ℝ | riccatiHypDenom lam mu C D ε ≠ 0 ∧
      riccatiHypAntideriv lam mu C D ε ≠ 0} := by
  have hcont : ContinuousOn (riccatiHypAntideriv lam mu C D)
      {ε : ℝ | riccatiHypDenom lam mu C D ε ≠ 0} := by
    have hfn : riccatiHypAntideriv lam mu C D = fun s ↦
        (Real.sqrt |mu * lam| * s - Real.log (riccatiHypDenom lam mu C D s)) / lam := by
      ext s
      simp only [riccatiHypAntideriv_apply, Real.log_abs]
    rw [hfn]
    exact (((continuous_const.mul continuous_id).continuousOn).sub
      ((continuous_riccatiHypDenom lam mu C D).continuousOn.log fun _ h ↦ h)).div_const lam
  exact isOpen_sep_ne_zero_of_continuousOn (isOpen_riccatiHypDom lam mu C D) hcont

/-- Derivative of `Papers.arxiv_2104_14499.riccatiHypAntideriv` wherever `riccatiHypDenom` is
nonzero and `λ * μ < 0` . -/
theorem hasDerivAt_riccatiHypAntideriv {lam mu : ℝ} (hneg : lam * mu < 0) {C D ε : ℝ}
    (hden : riccatiHypDenom lam mu C D ε ≠ 0) :
    HasDerivAt (riccatiHypAntideriv lam mu C D) (riccatiHypRatio lam mu C D ε) ε := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hneg.ne
  have hfn : riccatiHypAntideriv lam mu C D = fun s ↦
      (Real.sqrt |mu * lam| * s - Real.log (riccatiHypDenom lam mu C D s)) / lam := by
    ext s
    simp only [riccatiHypAntideriv_apply, Real.log_abs]
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ Real.sqrt |mu * lam| * s) (Real.sqrt |mu * lam|) ε := by
    simpa using (hasDerivAt_id ε).const_mul (Real.sqrt |mu * lam|)
  have hd_log := (hasDerivAt_riccatiHypDenom lam mu C D ε).log hden
  refine ((hlin.sub hd_log).div_const lam).congr_deriv ?_
  rw [riccatiHypRatio_apply, riccatiHypNum_eq_exp, riccatiHypDenom_eq_exp]
  set E := C * Real.exp (2 * Real.sqrt |mu * lam| * ε)
  have hdenE : E - D ≠ 0 := (riccatiHypDenom_eq_exp lam mu C D ε).symm ▸ hden
  field_simp [hlam, hdenE]
  ring

/-- On its open regular domain, `Papers.arxiv_2104_14499.riccatiHypGen` is nonvanishing and its
`(G'/G^2)` ratio equals `Papers.arxiv_2104_14499.riccatiHypRatio` whenever `λ * μ < 0` . -/
theorem invSqDerivRatio_riccatiHypGen {lam mu : ℝ} (hneg : lam * mu < 0) {C D ε : ℝ}
    (hden : riccatiHypDenom lam mu C D ε ≠ 0)
    (hanti : riccatiHypAntideriv lam mu C D ε ≠ 0) :
    riccatiHypGen lam mu C D ε ≠ 0 ∧
      invSqDerivRatio (riccatiHypGen lam mu C D) ε = riccatiHypRatio lam mu C D ε := by
  refine ⟨by rw [riccatiHypGen_apply]; exact neg_ne_zero.mpr (inv_ne_zero hanti), ?_⟩
  have hfn : riccatiHypGen lam mu C D = fun s ↦ -(riccatiHypAntideriv lam mu C D s)⁻¹ :=
    funext (riccatiHypGen_def lam mu C D)
  rw [hfn]
  exact invSqDerivRatio_neg_inv (hasDerivAt_riccatiHypAntideriv hneg hden) hanti

/-- Non-emptiness witness for the regular domain of `Papers.arxiv_2104_14499.riccatiHypGen` when
`λ * μ < 0` and `C ≠ 0` . -/
theorem exists_riccatiHypGenDom {lam mu C D : ℝ} (hneg : lam * mu < 0) (hC : C ≠ 0) :
    ∃ ε : ℝ, riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypAntideriv lam mu C D ε ≠ 0 := by
  obtain ⟨ε₀, hden0, hnum0⟩ := exists_riccatiHypBipoleDom hneg hC
  by_cases hanti0 : riccatiHypAntideriv lam mu C D ε₀ ≠ 0
  · exact ⟨ε₀, hden0, hanti0⟩
  · have hderiv := hasDerivAt_riccatiHypAntideriv hneg hden0
    have hratio : riccatiHypRatio lam mu C D ε₀ ≠ 0 :=
      riccatiHypRatio_ne_zero hneg hden0 hnum0
    by_contra hnone
    push Not at hnone
    have hev : riccatiHypAntideriv lam mu C D =ᶠ[𝓝 ε₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_riccatiHypDom lam mu C D).mem_nhds hden0] with s hs
      exact hnone s hs
    have hd0 : HasDerivAt (riccatiHypAntideriv lam mu C D) 0 ε₀ :=
      (hasDerivAt_const ε₀ (0 : ℝ)).congr_of_eventuallyEq hev
    exact hratio (hderiv.unique hd0)

/-- The regular nonvanishing domain of `Papers.arxiv_2104_14499.riccatiHypGen` is open and
nonempty whenever `λ * μ < 0` and `C ≠ 0` . -/
theorem isOpen_and_nonempty_riccatiHypGenDom {lam mu C D : ℝ} (hneg : lam * mu < 0)
    (hC : C ≠ 0) :
    IsOpen {ε : ℝ | riccatiHypDenom lam mu C D ε ≠ 0 ∧
      riccatiHypAntideriv lam mu C D ε ≠ 0} ∧
    ∃ ε : ℝ, riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypAntideriv lam mu C D ε ≠ 0 :=
  ⟨isOpen_riccatiHypGenDom_aux lam mu C D, exists_riccatiHypGenDom hneg hC⟩

/-- Concrete non-emptiness witness for the hyperbolic generating function at
`(λ, μ, C, D, ε) = (1, -1, 1, 1, 1)`. -/
theorem riccatiHypGen_one_witness :
    riccatiHypDenom 1 (-1) 1 1 1 ≠ 0 ∧
    riccatiHypAntideriv 1 (-1) 1 1 1 ≠ 0 ∧
    riccatiHypGen 1 (-1) 1 1 1 ≠ 0 ∧
    invSqDerivRatio (riccatiHypGen 1 (-1) 1 1) 1 = riccatiHypRatio 1 (-1) 1 1 1 := by
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hden_eq : riccatiHypDenom 1 (-1) 1 1 1 = Real.exp 2 - 1 := by
    rw [riccatiHypDenom_eq_exp]
    norm_num
  have hgt_exp1 : Real.exp 1 < Real.exp 2 - 1 := by
    rw [hexp2]
    nlinarith
  have hden : riccatiHypDenom 1 (-1) 1 1 1 ≠ 0 := by
    rw [hden_eq]
    linarith [Real.exp_pos 1]
  have hlog_gt : 1 < Real.log (Real.exp 2 - 1) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hgt_exp1
    rwa [Real.log_exp] at hlt
  have hanti : riccatiHypAntideriv 1 (-1) 1 1 1 ≠ 0 := by
    rw [riccatiHypAntideriv_apply, hden_eq, Real.log_abs]
    norm_num
    linarith
  obtain ⟨hne, hratio⟩ := invSqDerivRatio_riccatiHypGen (by norm_num) hden hanti
  exact ⟨hden, hanti, hne, hratio⟩

/-! #### 4.3 Rational Profile (`λ ≠ 0`, `μ = 0`) -/

/-- Rational Riccati profile `-C / (λ * (C ε + D))`. -/
noncomputable def riccatiRatRatio (lam C D ε : ℝ) : ℝ :=
  -C / (lam * (C * ε + D))

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiRatRatio`. -/
theorem riccatiRatRatio_def (lam C D ε : ℝ) :
    riccatiRatRatio lam C D ε = -C / (lam * (C * ε + D)) := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiRatRatio`. -/
@[simp, grind =]
theorem riccatiRatRatio_apply (lam C D ε : ℝ) :
    riccatiRatRatio lam C D ε = -C / (lam * (C * ε + D)) := by rfl

/-- The nonvanishing denominator domain `{ε | C ε + D ≠ 0}` of
`Papers.arxiv_2104_14499.riccatiRatRatio` is open in `ℝ` . -/
theorem isOpen_riccatiRatDom (C D : ℝ) : IsOpen {ε : ℝ | C * ε + D ≠ 0} :=
  isOpen_ne_zero_of_continuous (by fun_prop)

/-- For `λ ≠ 0` , `Papers.arxiv_2104_14499.riccatiRatRatio` solves `w' = λ w ^ 2` on
`{ε | C ε + D ≠ 0}` . -/
theorem isRiccatiSolOn_riccatiRatRatio {lam : ℝ} (hlam : lam ≠ 0) (C D : ℝ) :
    IsRiccatiSolOn (fun _ ↦ 0) 0 (fun _ ↦ lam) (riccatiRatRatio lam C D)
      {ε | C * ε + D ≠ 0} := by
  rw [isRiccatiSolOn_iff]
  intro ε hε
  have hden : C * ε + D ≠ 0 := hε
  have hfn : riccatiRatRatio lam C D = fun s ↦ -C / (lam * (C * s + D)) :=
    funext (riccatiRatRatio_def lam C D)
  rw [hfn]
  have hd_den : HasDerivAt (fun s ↦ lam * (C * s + D)) (lam * C) ε := by
    have hlin : HasDerivAt (fun s ↦ C * s + D) C ε :=
      (((hasDerivAt_id ε).const_mul C).fun_add (hasDerivAt_const ε D)).congr_deriv (by ring)
    exact hlin.const_mul lam
  have hd := (hasDerivAt_const ε (-C)).div hd_den (mul_ne_zero hlam hden)
  refine hd.hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_add]
  field_simp [hlam, hden]
  ring

/-- Nonvanishing of `Papers.arxiv_2104_14499.riccatiRatRatio` when `λ ≠ 0` , `C ≠ 0` , and
`C ε + D ≠ 0` . -/
theorem riccatiRatRatio_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {C D ε : ℝ} (hC : C ≠ 0)
    (hden : C * ε + D ≠ 0) : riccatiRatRatio lam C D ε ≠ 0 := by
  rw [riccatiRatRatio_apply]
  exact div_ne_zero (neg_ne_zero.mpr hC) (mul_ne_zero hlam hden)

/-- Non-emptiness witness for the denominator domain of the rational profile whenever
`C ≠ 0 ∨ D ≠ 0`. -/
theorem exists_riccatiRatDom {C D : ℝ} (hCD : C ≠ 0 ∨ D ≠ 0) :
    ∃ ε : ℝ, C * ε + D ≠ 0 := by
  rcases hCD with hC | hD
  · refine ⟨(1 - D) / C, ?_⟩
    have h : C * ((1 - D) / C) + D = 1 := by
      field_simp [hC]
      ring
    rw [h]
    exact one_ne_zero
  · exact ⟨0, by simpa using hD⟩

/-- Explicit logarithmic antiderivative `1 - log |C ε + D| / λ` for the rational Riccati
profile. -/
noncomputable def riccatiRatAntideriv (lam C D ε : ℝ) : ℝ :=
  1 - Real.log |C * ε + D| / lam

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiRatAntideriv`. -/
theorem riccatiRatAntideriv_def (lam C D ε : ℝ) :
    riccatiRatAntideriv lam C D ε = 1 - Real.log |C * ε + D| / lam := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiRatAntideriv`. -/
@[simp, grind =]
theorem riccatiRatAntideriv_apply (lam C D ε : ℝ) :
    riccatiRatAntideriv lam C D ε = 1 - Real.log |C * ε + D| / lam := by rfl

/-- Explicit generating function `G = -H⁻¹` producing the rational `(G'/G^2)` profile. -/
noncomputable def riccatiRatGen (lam C D ε : ℝ) : ℝ :=
  -(riccatiRatAntideriv lam C D ε)⁻¹

/-- Explicit defining formula for `Papers.arxiv_2104_14499.riccatiRatGen`. -/
theorem riccatiRatGen_def (lam C D ε : ℝ) :
    riccatiRatGen lam C D ε = -(riccatiRatAntideriv lam C D ε)⁻¹ := by rfl

/-- Evaluation formula for `Papers.arxiv_2104_14499.riccatiRatGen`. -/
@[simp, grind =]
theorem riccatiRatGen_apply (lam C D ε : ℝ) :
    riccatiRatGen lam C D ε = -(riccatiRatAntideriv lam C D ε)⁻¹ := by rfl

/-- The regular nonvanishing domain of `Papers.arxiv_2104_14499.riccatiRatGen` is open in `ℝ` .
-/
theorem isOpen_riccatiRatGenDom (lam C D : ℝ) :
    IsOpen {ε : ℝ | C * ε + D ≠ 0 ∧ riccatiRatAntideriv lam C D ε ≠ 0} := by
  have hcont : ContinuousOn (riccatiRatAntideriv lam C D) {ε : ℝ | C * ε + D ≠ 0} := by
    have hfn : riccatiRatAntideriv lam C D = fun s ↦ 1 - Real.log (C * s + D) / lam := by
      ext s
      simp only [riccatiRatAntideriv_apply, Real.log_abs]
    rw [hfn]
    have hlin : Continuous (fun s : ℝ ↦ C * s + D) := by fun_prop
    exact continuousOn_const.sub ((hlin.continuousOn.log fun _ h ↦ h).div_const lam)
  exact isOpen_sep_ne_zero_of_continuousOn (isOpen_riccatiRatDom C D) hcont

/-- Derivative of `Papers.arxiv_2104_14499.riccatiRatAntideriv` wherever `C ε + D ≠ 0` and
`λ ≠ 0` . -/
theorem hasDerivAt_riccatiRatAntideriv {lam : ℝ} (hlam : lam ≠ 0) {C D ε : ℝ}
    (hden : C * ε + D ≠ 0) :
    HasDerivAt (riccatiRatAntideriv lam C D) (riccatiRatRatio lam C D ε) ε := by
  have hfn : riccatiRatAntideriv lam C D = fun s ↦ 1 - Real.log (C * s + D) / lam := by
    ext s
    simp only [riccatiRatAntideriv_apply, Real.log_abs]
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ C * s + D) C ε :=
    (((hasDerivAt_id ε).const_mul C).fun_add (hasDerivAt_const ε D)).congr_deriv (by ring)
  have hd_log := hlin.log hden
  refine ((hasDerivAt_const ε (1 : ℝ)).sub (hd_log.div_const lam)).congr_deriv ?_
  rw [riccatiRatRatio_apply]
  field_simp [hlam, hden]
  ring

/-- On its open regular domain, `Papers.arxiv_2104_14499.riccatiRatGen` is nonvanishing and its
`(G'/G^2)` ratio equals `Papers.arxiv_2104_14499.riccatiRatRatio` whenever `λ ≠ 0` . -/
theorem invSqDerivRatio_riccatiRatGen {lam : ℝ} (hlam : lam ≠ 0) {C D ε : ℝ}
    (hden : C * ε + D ≠ 0) (hanti : riccatiRatAntideriv lam C D ε ≠ 0) :
    riccatiRatGen lam C D ε ≠ 0 ∧
      invSqDerivRatio (riccatiRatGen lam C D) ε = riccatiRatRatio lam C D ε := by
  refine ⟨by rw [riccatiRatGen_apply]; exact neg_ne_zero.mpr (inv_ne_zero hanti), ?_⟩
  have hfn : riccatiRatGen lam C D = fun s ↦ -(riccatiRatAntideriv lam C D s)⁻¹ :=
    funext (riccatiRatGen_def lam C D)
  rw [hfn]
  exact invSqDerivRatio_neg_inv (hasDerivAt_riccatiRatAntideriv hlam hden) hanti

/-- Non-emptiness witness for the regular domain of `Papers.arxiv_2104_14499.riccatiRatGen` when
`C ≠ 0` . -/
theorem exists_riccatiRatGenDom (lam : ℝ) {C D : ℝ} (hC : C ≠ 0) :
    ∃ ε : ℝ, C * ε + D ≠ 0 ∧ riccatiRatAntideriv lam C D ε ≠ 0 := by
  refine ⟨(1 - D) / C, ?_, ?_⟩
  · have h : C * ((1 - D) / C) + D = 1 := by
      field_simp [hC]
      ring
    rw [h]
    exact one_ne_zero
  · have h : C * ((1 - D) / C) + D = 1 := by
      field_simp [hC]
      ring
    simp [riccatiRatAntideriv_apply, h]

/-- Concrete non-emptiness witness for the rational generating function at `ε = 0` when
`C = D = 1`. -/
theorem riccatiRatGen_zero_witness {lam : ℝ} (hlam : lam ≠ 0) :
    (1 : ℝ) * 0 + 1 ≠ 0 ∧
    riccatiRatAntideriv lam 1 1 0 ≠ 0 ∧
    riccatiRatGen lam 1 1 0 ≠ 0 ∧
    invSqDerivRatio (riccatiRatGen lam 1 1) 0 = riccatiRatRatio lam 1 1 0 := by
  have hden : (1 : ℝ) * 0 + 1 ≠ 0 := by norm_num
  have hanti : riccatiRatAntideriv lam 1 1 0 ≠ 0 := by
    simp [riccatiRatAntideriv_apply]
  obtain ⟨hne, hratio⟩ := invSqDerivRatio_riccatiRatGen hlam hden hanti
  exact ⟨hden, hanti, hne, hratio⟩

end Papers.arxiv_2104_14499

end
