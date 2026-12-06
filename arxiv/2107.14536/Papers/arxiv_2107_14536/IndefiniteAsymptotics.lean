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

public import Papers.arxiv_2107_14536.MajorArcSingularIntegral
public import Papers.arxiv_2107_14536.MinorArcIntegrals
public import Papers.arxiv_2107_14536.TrivialArcs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Homogeneous and Inhomogeneous Indefinite Asymptotics (Theorems 1.1 and 1.2)

Formalization of **Theorem 1.1** (`\label{thm2.1.1}`) and **Theorem 1.2** (`\label{thm2.1.2}`)
for Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms. Combining the Freeman box-count sandwiches
(`inhomogBoxCount_sandwiched`, `diophantineBoxCount_sandwiched`), the full-line arc dissection
(`integral_eq_add_majorArc_minorArcs_trivialArcs`), the major-arc singular-integral asymptotics
(`tendsto_majorArc_prod_fracExpSum_div_pow`), the minor-arc power saving
(`tendsto_minorArcs_integral_div_pow_zero`), the trivial-arc power saving
(`tendsto_trivialArcs_integral_div_pow_zero`), and positivity of the leading singular factor
(`singularIntegralFactor_pos`), we establish:

1. **Inhomogeneous box asymptotic (`Theorem 1.2`)**: `tendsto_inhomogBoxCount_div_pow`,
   `inhomogBoxCount_asymptotic`, the asymptotic lower bound
   `exists_inhomogBoxCount_ge_mul_pow`, and existence/infinitude of positive integer solutions
   `infinite_inhomog_fracPoly_abs_lt`, `exists_inhomog_fracPoly_abs_lt`.
2. **Homogeneous box asymptotic (`Theorem 1.1`)**: `tendsto_diophantineBoxCount_div_pow`,
   `diophantineBoxCount_asymptotic`, `exists_diophantineBoxCount_ge_mul_pow`,
   `infinite_fracPoly_abs_lt`, and `exists_fracPoly_abs_lt`.

## Main declarations

- `Papers.«arxiv-2107.14536».tendsto_inhomogBoxCount_div_pow`
- `Papers.«arxiv-2107.14536».inhomogBoxCount_asymptotic`
- `Papers.«arxiv-2107.14536».exists_inhomogBoxCount_ge_mul_pow`
- `Papers.«arxiv-2107.14536».infinite_inhomog_fracPoly_abs_lt`
- `Papers.«arxiv-2107.14536».exists_inhomog_fracPoly_abs_lt`
- `Papers.«arxiv-2107.14536».tendsto_diophantineBoxCount_div_pow`
- `Papers.«arxiv-2107.14536».diophantineBoxCount_asymptotic`
- `Papers.«arxiv-2107.14536».exists_diophantineBoxCount_ge_mul_pow`
- `Papers.«arxiv-2107.14536».infinite_fracPoly_abs_lt`
- `Papers.«arxiv-2107.14536».exists_fracPoly_abs_lt`

## Source correspondence

- `main.tex` (`\label{thm2.1.1}`, `\label{eq2.1.3}`,
  `\label{thm2.1.2}`, Sections 6 and 7).

## Formalization notes

None. (The untruncated `singularSliceIntegral` is used throughout; see
`README.md#formalization-notes` for the `(2.6.9)` truncation erratum.)
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Private helpers -/

private lemma two_mul_lt_of_supercritical_succ {θ : ℝ} {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s) : 2 * θ < (s : ℝ) := by
  have h1 : ⌊2 * θ⌋₊ + 1 ≤ s := by
    have hmul : ⌊2 * θ⌋₊ + 1 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : (⌊2 * θ⌋₊ + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
  linarith [Nat.lt_floor_add_one (2 * θ)]

private lemma tendsto_re_fullIntegral_div_pow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    {lam : Fin s → ℝ} (L M : ℝ) (K : ℝ → ℝ → ℝ)
    (hK_int : ∀ {P : ℝ}, Real.exp 1 < P →
      Integrable (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (K P α : ℂ)))
    (hK_maj : Tendsto (fun P : ℝ ↦
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K P α : ℂ)) -
        ((M * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ / P ^ ((s : ℝ) - θ)) atTop (𝓝 0))
    (hK_min : Tendsto (fun P : ℝ ↦
      ‖∫ α in minorArcs θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) atTop (𝓝 0))
    (hK_triv : Tendsto (fun P : ℝ ↦
      ‖∫ α in trivialArcs θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) atTop (𝓝 0)) :
    Tendsto (fun P : ℝ ↦
      (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (K P α : ℂ)).re / P ^ ((s : ℝ) - θ)) atTop (𝓝 M) := by
  have hθ1 : 1 ≤ θ := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa only [add_zero] using (hK_maj.add hK_min).add hK_triv)
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
  have hP1 : 1 ≤ P :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) ≤ Real.exp 1).trans hP.le
  have hP_pos : 0 < P := (Real.exp_pos 1).trans hP
  have hpow_pos : 0 < P ^ ((s : ℝ) - θ) := Real.rpow_pos_of_pos hP_pos _
  let F : ℝ → ℂ := fun α ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
    CircleMethod.stdExp (-α * L) * (K P α : ℂ)
  let T : ℂ := ((M * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)
  have hdecomp : (∫ α : ℝ, F α) - T =
      ((∫ α in majorArc θ P, F α) - T) + (∫ α in minorArcs θ P, F α) +
        (∫ α in trivialArcs θ P, F α) := by
    rw [integral_eq_add_majorArc_minorArcs_trivialArcs hθ1 hP1 (hK_int hP)]
    ring
  have hre : |(∫ α : ℝ, F α).re / P ^ ((s : ℝ) - θ) - M| =
      |((∫ α : ℝ, F α) - T).re| / P ^ ((s : ℝ) - θ) := by
    have hsub : (∫ α : ℝ, F α).re / P ^ ((s : ℝ) - θ) - M =
        ((∫ α : ℝ, F α) - T).re / P ^ ((s : ℝ) - θ) := by
      dsimp [T]
      field_simp [hpow_pos.ne']
    rw [hsub, abs_div, abs_of_pos hpow_pos]
  have hnorm : ‖(∫ α : ℝ, F α) - T‖ ≤
      ‖(∫ α in majorArc θ P, F α) - T‖ + ‖∫ α in minorArcs θ P, F α‖ +
        ‖∫ α in trivialArcs θ P, F α‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc |(∫ α : ℝ, F α).re / P ^ ((s : ℝ) - θ) - M|
      = |((∫ α : ℝ, F α) - T).re| / P ^ ((s : ℝ) - θ) := hre
    _ ≤ ‖(∫ α : ℝ, F α) - T‖ / P ^ ((s : ℝ) - θ) :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpow_pos.le
    _ ≤ (‖(∫ α in majorArc θ P, F α) - T‖ + ‖∫ α in minorArcs θ P, F α‖ +
          ‖∫ α in trivialArcs θ P, F α‖) / P ^ ((s : ℝ) - θ) :=
        div_le_div_of_nonneg_right hnorm hpow_pos.le
    _ = ‖(∫ α in majorArc θ P, F α) - T‖ / P ^ ((s : ℝ) - θ) +
          ‖∫ α in minorArcs θ P, F α‖ / P ^ ((s : ℝ) - θ) +
          ‖∫ α in trivialArcs θ P, F α‖ / P ^ ((s : ℝ) - θ) := by ring

/-! ### Inhomogeneous Indefinite Asymptotics (Theorem 1.2) -/

/-- Unconditional asymptotic limit for the inhomogeneous box solution count
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}, L)$: for non-integral $\theta > 2$,
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, nonzero
$\lambda_i \ne 0$, $\tau > 0$, and $L \in \mathbb{R}$,
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}, L) / P^{s - \theta} \to
2 \tau \Omega(s, \theta; \boldsymbol{\lambda})$ as $P \to \infty$. -/
theorem tendsto_inhomogBoxCount_div_pow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    Tendsto (fun P : ℝ ↦ (inhomogBoxCount θ lam L τ P : ℝ) / P ^ ((s : ℝ) - θ))
      atTop (𝓝 (2 * τ * singularIntegralFactor θ lam)) := by
  have hh : 1 ≤ 1 := le_rfl
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  have hs_triv : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s := Nat.le_of_succ_le hs
  have hmaj := tendsto_majorArc_prod_fracExpSum_div_pow hh hθ hs_gt hlam hτ L
  have hmin := tendsto_minorArcs_integral_div_pow_zero hθ hθ_nint hh hs hlam hτ L
  have htriv := tendsto_trivialArcs_integral_div_pow_zero hθ hθ_nint hh hs_triv hlam hτ L
  have h_lo := tendsto_re_fullIntegral_div_pow hθ L (2 * τ * singularIntegralFactor θ lam)
    (fun P ↦ freemanLowerKernel 1 τ P)
    (fun {P} hP ↦ integrable_prod_fracExpSum_mul_freemanLowerKernel hh θ lam L hτ hP)
    hmaj.1 hmin.2.2.1 htriv.2.2.1
  have h_hi := tendsto_re_fullIntegral_div_pow hθ L (2 * τ * singularIntegralFactor θ lam)
    (fun P ↦ freemanUpperKernel 1 τ P)
    (fun {P} hP ↦ integrable_prod_fracExpSum_mul_freemanUpperKernel hh θ lam L hτ hP)
    hmaj.2 hmin.2.2.2 htriv.2.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
    have hpow_pos : 0 < P ^ ((s : ℝ) - θ) :=
      Real.rpow_pos_of_pos ((Real.exp_pos 1).trans hP) _
    exact div_le_div_of_nonneg_right (inhomogBoxCount_sandwiched hh θ lam L hτ hP).1 hpow_pos.le
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
    have hpow_pos : 0 < P ^ ((s : ℝ) - θ) :=
      Real.rpow_pos_of_pos ((Real.exp_pos 1).trans hP) _
    exact div_le_div_of_nonneg_right (inhomogBoxCount_sandwiched hh θ lam L hτ hP).2 hpow_pos.le

/-- **Theorem 1.2** (`\label{thm2.1.2}`): asymptotic formula for the inhomogeneous Diophantine box
solution count $\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}, L)$ when $\mathcal{F}$ is
indefinite ($\lambda_i \ne 0$, not all of the same sign), $\theta > 2$ is non-integral,
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, $\tau > 0$, and
$L \in \mathbb{R}$. -/
theorem inhomogBoxCount_asymptotic {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    0 < singularIntegralFactor θ lam ∧
      Tendsto (fun P : ℝ ↦ (inhomogBoxCount θ lam L τ P : ℝ) / P ^ ((s : ℝ) - θ))
        atTop (𝓝 (2 * τ * singularIntegralFactor θ lam)) :=
  ⟨singularIntegralFactor_pos hθ (two_mul_lt_of_supercritical_succ hs) hlam hsig,
    tendsto_inhomogBoxCount_div_pow hθ hθ_nint hs hlam hτ L⟩

/-- Eventual lower bound $\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}, L) \ge
\tau \Omega(s, \theta; \boldsymbol{\lambda}) P^{s - \theta}$ for all sufficiently large $P$
under the hypotheses of **Theorem 1.2** (`\label{thm2.1.2}`). -/
theorem exists_inhomogBoxCount_ge_mul_pow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ {P : ℝ}, P₀ ≤ P →
      τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) ≤
        (inhomogBoxCount θ lam L τ P : ℝ) := by
  obtain ⟨hΩ, htend⟩ := inhomogBoxCount_asymptotic hθ hθ_nint hs hlam hsig hτ L
  have hlt : τ * singularIntegralFactor θ lam < 2 * τ * singularIntegralFactor θ lam := by
    linarith [mul_pos hτ hΩ]
  have hev : ∀ᶠ P : ℝ in atTop,
      τ * singularIntegralFactor θ lam <
        (inhomogBoxCount θ lam L τ P : ℝ) / P ^ ((s : ℝ) - θ) :=
    htend.eventually (Ioi_mem_nhds hlt)
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 P₁, le_max_left _ _, fun {P} hP ↦ ?_⟩
  have hP_pos : 0 < P := zero_lt_one.trans_le ((le_max_left 1 P₁).trans hP)
  have hpow_pos : 0 < P ^ ((s : ℝ) - θ) := Real.rpow_pos_of_pos hP_pos _
  have hdiv := hP₁ P ((le_max_right 1 P₁).trans hP)
  exact ((lt_div_iff₀ hpow_pos).mp hdiv).le

/-- Infinitude of positive integer solutions to $|\mathcal{F}(\mathbf{x}) - L| < \tau$ under
the hypotheses of **Theorem 1.2** (`\label{thm2.1.2}`). -/
theorem infinite_inhomog_fracPoly_abs_lt {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - L| < τ}.Infinite := by
  intro hfin
  obtain ⟨hΩ, _⟩ := inhomogBoxCount_asymptotic hθ hθ_nint hs hlam hsig hτ L
  obtain ⟨P₀, _, hlow⟩ := exists_inhomogBoxCount_ge_mul_pow hθ hθ_nint hs hlam hsig hτ L
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  have hexp_pos : 0 < (s : ℝ) - θ := by linarith
  have hc_pos : 0 < τ * singularIntegralFactor θ lam := mul_pos hτ hΩ
  have hpow_tend : Tendsto (fun P : ℝ ↦ P ^ ((s : ℝ) - θ)) atTop atTop :=
    tendsto_rpow_atTop hexp_pos
  have hlarge : ∀ᶠ P : ℝ in atTop,
      (hfin.toFinset.card : ℝ) / (τ * singularIntegralFactor θ lam) < P ^ ((s : ℝ) - θ) :=
    hpow_tend.eventually_gt_atTop _
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp hlarge
  let P : ℝ := max P₀ P₁
  have hsub : ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
      fun x ↦ |fracPoly θ lam x - L| < τ) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun i ↦ (Finset.mem_Icc.mp (hx.1 i)).1, hx.2⟩
  have hcard_le : (inhomogBoxCount θ lam L τ P : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
    rw [inhomogBoxCount_def]
    exact_mod_cast Finset.card_le_card hsub
  have hcard_gt :
      (hfin.toFinset.card : ℝ) < τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) :=
    (div_lt_iff₀' hc_pos).mp (hP₁ P (le_max_right _ _))
  linarith [hlow (le_max_left P₀ P₁)]

/-- Existence of a positive integer solution $\mathbf{x} \in \mathbb{N}_{\ge 1}^s$ to
$|\mathcal{F}(\mathbf{x}) - L| < \tau$ under the hypotheses of **Theorem 1.2**
(`\label{thm2.1.2}`). -/
theorem exists_inhomog_fracPoly_abs_lt {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    ∃ x : Fin s → ℕ, (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - L| < τ :=
  (infinite_inhomog_fracPoly_abs_lt hθ hθ_nint hs hlam hsig hτ L).nonempty

/-! ### Homogeneous Indefinite Asymptotics (Theorem 1.1) -/

/-- Unconditional asymptotic limit for the homogeneous box solution count
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda})$: for non-integral $\theta > 2$,
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, nonzero
$\lambda_i \ne 0$, and $\tau > 0$,
$\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}) / P^{s - \theta} \to
2 \tau \Omega(s, \theta; \boldsymbol{\lambda})$ as $P \to \infty$. -/
theorem tendsto_diophantineBoxCount_div_pow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun P : ℝ ↦ (diophantineBoxCount θ lam τ P : ℝ) / P ^ ((s : ℝ) - θ))
      atTop (𝓝 (2 * τ * singularIntegralFactor θ lam)) := by
  simpa only [inhomogBoxCount_zero] using
    tendsto_inhomogBoxCount_div_pow hθ hθ_nint hs hlam hτ 0

/-- **Theorem 1.1** (`\label{thm2.1.1}`): asymptotic formula `(2.1.3)` for the homogeneous
Diophantine box solution count $\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda})$ when
$\theta > 2$ is non-integral, $s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)
+ 1$, nonzero $\lambda_i \ne 0$ are not all of the same sign, and $\tau > 0$. -/
theorem diophantineBoxCount_asymptotic {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < singularIntegralFactor θ lam ∧
      Tendsto (fun P : ℝ ↦ (diophantineBoxCount θ lam τ P : ℝ) / P ^ ((s : ℝ) - θ))
        atTop (𝓝 (2 * τ * singularIntegralFactor θ lam)) := by
  simpa only [inhomogBoxCount_zero] using
    inhomogBoxCount_asymptotic hθ hθ_nint hs hlam hsig hτ 0

/-- Eventual lower bound $\mathcal{N}_{s, \theta}^\tau(P; \boldsymbol{\lambda}) \ge
\tau \Omega(s, \theta; \boldsymbol{\lambda}) P^{s - \theta}$ for all sufficiently large $P$
under the hypotheses of **Theorem 1.1** (`\label{thm2.1.1}`). -/
theorem exists_diophantineBoxCount_ge_mul_pow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ {P : ℝ}, P₀ ≤ P →
      τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) ≤
        (diophantineBoxCount θ lam τ P : ℝ) := by
  simpa only [inhomogBoxCount_zero] using
    exists_inhomogBoxCount_ge_mul_pow hθ hθ_nint hs hlam hsig hτ 0

/-- Infinitude of positive integer solutions to $|\mathcal{F}(\mathbf{x})| < \tau$ under
the hypotheses of **Theorem 1.1** (`\label{thm2.1.1}`). -/
theorem infinite_fracPoly_abs_lt {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x| < τ}.Infinite := by
  simpa only [sub_zero] using infinite_inhomog_fracPoly_abs_lt hθ hθ_nint hs hlam hsig hτ 0

/-- Existence of a positive integer solution $\mathbf{x} \in \mathbb{N}_{\ge 1}^s$ to
$|\mathcal{F}(\mathbf{x})| < \tau$ ("In particular, the inequality `(2.1.2)` possesses a
positive integer solution" in **Theorem 1.1**, `\label{thm2.1.1}`). -/
theorem exists_fracPoly_abs_lt {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ x : Fin s → ℕ, (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x| < τ :=
  (infinite_fracPoly_abs_lt hθ hθ_nint hs hlam hsig hτ).nonempty

end Papers.arxiv_2107_14536
