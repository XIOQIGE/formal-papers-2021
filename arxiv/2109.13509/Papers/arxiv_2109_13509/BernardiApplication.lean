module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevi\u{c} functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExt
public import PaperLib.Analysis.UnivalentFunctions.PinchukPadmanabhan
public import Papers.arxiv_2109_13509.Operators

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Application of the Generalized Bernardi–Libera–Livingston Integral Operator

Formalizes the Section 4 application of the generalized Bernardi–Libera–Livingston integral
operator $\mathcal{L}_\sigma$ ($\sigma > -1$) in combination with the Elhaddad et al.
Mittag-Leffler linear operator $\mathcal{E}^m_{\lambda,\alpha,\beta}$ on normalized analytic
functions in the unit disc, together with joint non-vacuity and boundary sharpness witnesses.
Proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13509.dslope_eq_div`, `Papers.arxiv_2109_13509.dslope_eqOn_of_eqOn`:
  difference-quotient (`dslope` at `0`) bridges on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2109_13509.mittagLefflerOp_bernardiOp_eqOn`: commutation of
  $\mathcal{E}^m_{\lambda,\alpha,\beta}$ and $\mathcal{L}_\sigma$ on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2109_13509.mul_deriv_mittagLefflerOp_bernardiOp`,
  `Papers.arxiv_2109_13509.dslope_mittagLefflerOp_eq_add_mul_deriv_dslope_bernardiOp`,
  `Papers.arxiv_2109_13509.bernardiCombination_eq_add_mul_deriv`: first-order differential and
  `dslope` identities for $\mathcal{E}^m_{\lambda,\alpha,\beta} \mathcal{L}_\sigma f$.
- `Papers.arxiv_2109_13509.bernardiOrder`, `Papers.arxiv_2109_13509.bernardiOrder_ofReal`,
  `Papers.arxiv_2109_13509.bernardiOrder_eq_integral_ofReal`: improved Pinchuk–Padmanabhan
  order $\iota = \rho + (1 - \rho)(2\iota_1 - 1)$ and its integral representation.
- `Papers.arxiv_2109_13509.theorem_4_1`, `Papers.arxiv_2109_13509.theorem_4_1_real`:
  preservation of $\mathcal{P}_k(\rho)$ under the Bernardi differential combination to
  $\mathcal{P}_k(\iota)$ for $\mathcal{E}^m_{\lambda,\alpha,\beta} \mathcal{L}_\sigma f$.
- `Papers.arxiv_2109_13509.corollary_4_2`, `Papers.arxiv_2109_13509.corollary_4_2_real`:
  specialization at $m = 0$, $\lambda = 1$, $\alpha = 0$, $\beta = 1$.
- `Papers.arxiv_2109_13509.nonvacuity_witness_theorem_4_1`,
  `Papers.arxiv_2109_13509.corollary_4_2_sharp`: non-trivial polynomial witness and $k = 2$
  radial sharpness.

## Source correspondence

In `main.tex` (`arXiv:2109.13509v1`, Section 4, lines 342–381):
- `\eqref{eq:bernardi}` (lines 344–346): `Complex.bernardiOp`.
- `\eqref{eq:int}` (lines 347–350): `mittagLefflerOp_bernardiOp_eqOn`,
  `mul_deriv_mittagLefflerOp_bernardiOp`,
  `dslope_mittagLefflerOp_eq_add_mul_deriv_dslope_bernardiOp`,
  `bernardiCombination_eq_add_mul_deriv`.
- Theorem 4.1 (`\label{teo4}`, `\eqref{eq:subo}`, `\eqref{eq:iota1}`, lines 352–372):
  `bernardiOrder`, `bernardiOrder_eq_integral_ofReal`, `theorem_4_1`, `theorem_4_1_real`.
- Corollary 4.2 (lines 373–381): `corollary_4_2`, `corollary_4_2_real`.
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter Metric Set Topology

/-! ### Difference Quotients, Commutation, and Differential Identity -/

/-- Away from the origin, `dslope g 0 z` reduces to `g z / z` whenever `g 0 = 0`. -/
theorem dslope_eq_div {g : ℂ → ℂ} (hg0 : g 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    dslope g 0 z = g z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, hg0, sub_zero, sub_zero]

/-- Two functions agreeing on `Metric.ball 0 1` have identical `dslope _ 0` on
`Metric.ball 0 1`. -/
theorem dslope_eqOn_of_eqOn {g₁ g₂ : ℂ → ℂ} (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope g₁ 0) (dslope g₂ 0) (Metric.ball 0 1) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same]
    exact (heq.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).deriv_eq
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz,
      heq (Metric.mem_ball_self one_pos)]

/-- Commutation of the Mittag-Leffler linear operator `mittagLefflerOp` and the generalized
Bernardi integral operator `Complex.bernardiOp` on `Metric.ball 0 1`. -/
theorem mittagLefflerOp_bernardiOp_eqOn (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    Set.EqOn (mittagLefflerOp m lam α β (Complex.bernardiOp σ f))
      (Complex.bernardiOp σ (mittagLefflerOp m lam α β f)) (Metric.ball 0 1) := by
  intro z hz
  have h1 : HasSum (fun k : ℕ ↦
      mittagLefflerMultiplier m lam α β (k + 1) *
        taylorCoeffZero (Complex.bernardiOp σ f) (k + 1) * z ^ (k + 1))
      (mittagLefflerOp m lam α β (Complex.bernardiOp σ f) z) := by
    have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_mittagLefflerOp m lam hα hβ
      (Complex.differentiableOn_bernardiOp hσ hf hf0) hz)
    simpa [Finset.sum_range_one] using hs
  have h2 := Complex.hasSum_bernardiOp hσ (differentiableOn_mittagLefflerOp m lam hα hβ hf)
    (mittagLefflerOp_zero_arg m lam α β f) hz
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [Complex.taylorCoeffZero_bernardiOp_succ hσ hf hf0 k,
    taylorCoeffZero_mittagLefflerOp m lam hα hβ hf (k + 1)]
  ring

/-- Differential identity for the composition of the Mittag-Leffler and Bernardi operators on
`Metric.ball 0 1`. -/
theorem mul_deriv_mittagLefflerOp_bernardiOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) z =
      ((σ + 1 : ℝ) : ℂ) * mittagLefflerOp m lam α β f z -
        (σ : ℂ) * mittagLefflerOp m lam α β (Complex.bernardiOp σ f) z := by
  have heq := mittagLefflerOp_bernardiOp_eqOn m lam hα hβ hσ hf hf0
  rw [(heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).deriv_eq, heq hz]
  exact Complex.mul_deriv_bernardiOp_eq hσ (differentiableOn_mittagLefflerOp m lam hα hβ hf)
    (mittagLefflerOp_zero_arg m lam α β f) hz

/-- Difference-quotient differential identity relating `dslope (mittagLefflerOp ... f) 0` and
`dslope (mittagLefflerOp ... (Complex.bernardiOp σ f)) 0` on `Metric.ball 0 1`. -/
theorem dslope_mittagLefflerOp_eq_add_mul_deriv_dslope_bernardiOp (m : ℕ) (lam : ℝ) {α β : ℂ}
    (hα : 0 < α.re ∨ α = 0) (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {σ : ℝ} (hσ : -1 < σ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (mittagLefflerOp m lam α β f) 0 z =
      dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0 z +
        (z * deriv (dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0) z) /
          ((σ + 1 : ℝ) : ℂ) := by
  let F : ℂ → ℂ := mittagLefflerOp m lam α β f
  let G : ℂ → ℂ := mittagLefflerOp m lam α β (Complex.bernardiOp σ f)
  let p : ℂ → ℂ := dslope G 0
  have hσ_ne : ((σ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hF0 : F 0 = 0 := mittagLefflerOp_zero_arg m lam α β f
  have hG0 : G 0 = 0 := mittagLefflerOp_zero_arg m lam α β (Complex.bernardiOp σ f)
  by_cases hz0 : z = 0
  · subst hz0
    simp only [zero_mul, zero_div, add_zero]
    have heq : Set.EqOn G (Complex.bernardiOp σ F) (Metric.ball 0 1) :=
      mittagLefflerOp_bernardiOp_eqOn m lam hα hβ hσ hf hf0
    have hd_eq : deriv G 0 = deriv (Complex.bernardiOp σ F) 0 :=
      (heq.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).deriv_eq
    have h1 := Complex.taylorCoeffZero_bernardiOp_succ hσ
      (differentiableOn_mittagLefflerOp m lam hα hβ hf) hF0 0
    rw [taylorCoeffZero_one, taylorCoeffZero_one, Nat.cast_zero, zero_add,
      div_self (by linarith : σ + 1 ≠ 0), Complex.ofReal_one, one_mul] at h1
    change dslope F 0 0 = p 0
    rw [dslope_same, show p 0 = deriv G 0 from dslope_same G 0, hd_eq, h1]
  · have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
      differentiableOn_mittagLefflerOp m lam hα hβ (Complex.differentiableOn_bernardiOp hσ hf hf0)
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self one_pos))).mpr hG_diff
    have hGp : (fun w ↦ w * p w) = G := funext fun w ↦ by
      have hs := sub_smul_dslope G 0 w
      rwa [sub_zero, smul_eq_mul, hG0, sub_zero] at hs
    have hFp : z * dslope F 0 z = F z := by
      have hs := sub_smul_dslope F 0 z
      rwa [sub_zero, smul_eq_mul, hF0, sub_zero] at hs
    have hderivG : deriv G z = p z + z * deriv p z := by
      have hp_at : DifferentiableAt ℂ p z :=
        hp_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hmul := (hasDerivAt_id' z).fun_mul hp_at.hasDerivAt
      rw [hGp, one_mul] at hmul
      exact hmul.deriv
    have hid := mul_deriv_mittagLefflerOp_bernardiOp m lam hα hβ hσ hf hf0 hz
    change z * deriv G z = ((σ + 1 : ℝ) : ℂ) * F z - (σ : ℂ) * G z at hid
    rw [hderivG, ← hFp, ← hGp] at hid
    have hmul_z : z * (((σ + 1 : ℝ) : ℂ) * dslope F 0 z) =
        z * (((σ + 1 : ℝ) : ℂ) * p z + z * deriv p z) := by
      push_cast at hid ⊢
      linear_combination -hid
    have hmul := mul_left_cancel₀ hz0 hmul_z
    change dslope F 0 z = p z + (z * deriv p z) / ((σ + 1 : ℝ) : ℂ)
    rw [add_comm, ← sub_eq_iff_eq_add, eq_div_iff hσ_ne]
    linear_combination hmul

/-- Linear combination of `dslope (E L_σ f) 0` and `dslope (E f) 0` expressed as a first-order
differential operator on `Metric.ball 0 1`. -/
theorem bernardiCombination_eq_add_mul_deriv (m : ℕ) (lam : ℝ) {α β : ℂ}
    (hα : 0 < α.re ∨ α = 0) (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (γ : ℂ) {σ : ℝ}
    (hσ : -1 < σ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - γ) * dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0 z +
        γ * dslope (mittagLefflerOp m lam α β f) 0 z =
      dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0 z +
        (γ / ((σ + 1 : ℝ) : ℂ)) *
          (z * deriv (dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0) z) := by
  rw [dslope_mittagLefflerOp_eq_add_mul_deriv_dslope_bernardiOp m lam hα hβ hσ hf hf0 hz]
  simp only [div_eq_mul_inv]
  ring

/-! ### Bernardi Order and Preservation of `IsPinchukPadmanabhan` -/

/-- Improved Pinchuk–Padmanabhan order obtained under the generalized Bernardi differential
operator: `ρ + (1 - ρ) * (2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1)`. -/
noncomputable def bernardiOrder (ρ : ℝ) (γ : ℂ) (σ : ℝ) : ℝ :=
  ρ + (1 - ρ) * (2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1)

/-- Unapplied definitional equation for `bernardiOrder`. -/
theorem bernardiOrder_def (ρ : ℝ) (γ : ℂ) :
    bernardiOrder ρ γ =
      fun σ ↦ ρ + (1 - ρ) * (2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1) := by
  rfl

/-- Pointwise evaluation formula for `bernardiOrder`. -/
@[grind =]
theorem bernardiOrder_apply (ρ : ℝ) (γ : ℂ) (σ : ℝ) :
    bernardiOrder ρ γ σ =
      ρ + (1 - ρ) * (2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1) := by
  rfl

/-- Specialization of `bernardiOrder` to a real parameter `γ`. -/
theorem bernardiOrder_ofReal (ρ γ σ : ℝ) :
    bernardiOrder ρ (γ : ℂ) σ =
      ρ + (1 - ρ) * (2 * Complex.ponnusamyIota (γ / (σ + 1)) - 1) := by
  simp [bernardiOrder_apply]

/-- Integral representation of `bernardiOrder` for a real parameter `γ`. -/
theorem bernardiOrder_eq_integral_ofReal (ρ γ σ : ℝ) :
    bernardiOrder ρ (γ : ℂ) σ =
      ρ + (1 - ρ) * (2 * (∫ t in (0 : ℝ)..1, (1 + t ^ (γ / (σ + 1)))⁻¹) - 1) := by
  rw [bernardiOrder_ofReal, Complex.ponnusamyIota_def]

/-- At `γ = 0`, `bernardiOrder ρ 0 σ` reduces to `ρ`. -/
@[simp]
theorem bernardiOrder_zero_gamma (ρ σ : ℝ) : bernardiOrder ρ 0 σ = ρ := by
  simp [bernardiOrder_apply]

/-- Lower bound `ρ ≤ bernardiOrder ρ γ σ` when `ρ < 1`, `0 ≤ γ.re`, and `-1 < σ`. -/
theorem le_bernardiOrder {ρ : ℝ} (hρ : ρ < 1) {γ : ℂ} (hγ : 0 ≤ γ.re) {σ : ℝ} (hσ : -1 < σ) :
    ρ ≤ bernardiOrder ρ γ σ := by
  rw [bernardiOrder_apply]
  have hσ1 : 0 < σ + 1 := by linarith
  have hiota : 0 ≤ 2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1 := by
    linarith [Complex.one_half_le_ponnusamyIota (div_nonneg hγ hσ1.le)]
  linarith [mul_nonneg (sub_pos.mpr hρ).le hiota]

/-- Strict lower bound `ρ < bernardiOrder ρ γ σ` when `ρ < 1`, `0 < γ.re`, and `-1 < σ`. -/
theorem lt_bernardiOrder {ρ : ℝ} (hρ : ρ < 1) {γ : ℂ} (hγ : 0 < γ.re) {σ : ℝ} (hσ : -1 < σ) :
    ρ < bernardiOrder ρ γ σ := by
  rw [bernardiOrder_apply]
  have hσ1 : 0 < σ + 1 := by linarith
  have hiota : 0 < 2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1 := by
    linarith [Complex.one_half_lt_ponnusamyIota (div_pos hγ hσ1)]
  linarith [mul_pos (sub_pos.mpr hρ) hiota]

/-- Upper bound `bernardiOrder ρ γ σ < 1` when `ρ < 1`, `0 ≤ γ.re`, and `-1 < σ`. -/
theorem bernardiOrder_lt_one {ρ : ℝ} (hρ : ρ < 1) {γ : ℂ} (hγ : 0 ≤ γ.re) {σ : ℝ} (hσ : -1 < σ) :
    bernardiOrder ρ γ σ < 1 := by
  rw [bernardiOrder_apply]
  have hσ1 : 0 < σ + 1 := by linarith
  have hiota : 2 * Complex.ponnusamyIota (γ.re / (σ + 1)) - 1 < 1 := by
    linarith [Complex.ponnusamyIota_lt_one (div_nonneg hγ hσ1.le)]
  nlinarith [sub_pos.mpr hρ]

/-- Nonnegativity of `bernardiOrder ρ γ σ` when `0 ≤ ρ < 1`, `0 ≤ γ.re`, and `-1 < σ`. -/
theorem bernardiOrder_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {γ : ℂ} (hγ : 0 ≤ γ.re)
    {σ : ℝ} (hσ : -1 < σ) : 0 ≤ bernardiOrder ρ γ σ :=
  hρ0.trans (le_bernardiOrder hρ1 hγ hσ)

/-- Preservation of the Pinchuk–Padmanabhan class under the Mittag-Leffler–Bernardi differential
combination (complex `γ` with `0 ≤ γ.re`). -/
theorem theorem_4_1 (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ρ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1) {γ : ℂ}
    (hγ : 0 ≤ γ.re) {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hH : Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - γ) * dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0 z +
        γ * dslope (mittagLefflerOp m lam α β f) 0 z)) :
    Complex.IsPinchukPadmanabhan k (bernardiOrder ρ γ σ)
      (dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0) := by
  let p : ℂ → ℂ := dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0
  let H : ℂ → ℂ := fun z ↦ (1 - γ) * p z + γ * dslope (mittagLefflerOp m lam α β f) 0 z
  let ζ : ℂ := γ / ((σ + 1 : ℝ) : ℂ)
  have hζ : 0 ≤ ζ.re := by
    dsimp [ζ]
    rw [Complex.div_ofReal_re]
    exact div_nonneg hγ (by linarith)
  obtain ⟨H₁, H₂, hH₁, hH₂, hH_rep⟩ :=
    (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ).mp hH
  let p₁ : ℂ → ℂ := Complex.eulerDifferentialInverse ζ H₁
  let p₂ : ℂ → ℂ := Complex.eulerDifferentialInverse ζ H₂
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isNormalizedAnalytic_mittagLefflerOp m lam hα hβ (hf.bernardiOp hσ)).differentiableOn_dslope
  have hp_eq : Set.EqOn p (Complex.eulerDifferentialInverse ζ H) (Metric.ball 0 1) :=
    Complex.eqOn_eulerDifferentialInverse_of_eq hζ hp_diff fun z hz ↦
      (bernardiCombination_eq_add_mul_deriv m lam hα hβ γ hσ hf.differentiableOn hf.map_zero
        hz).symm
  have hp₁_diff : DifferentiableOn ℂ p₁ (Metric.ball 0 1) :=
    Complex.differentiableOn_eulerDifferentialInverse hζ hH₁.differentiableOn
  have hp₂_diff : DifferentiableOn ℂ p₂ (Metric.ball 0 1) :=
    Complex.differentiableOn_eulerDifferentialInverse hζ hH₂.differentiableOn
  let q : ℂ → ℂ := fun z ↦
    ((k / 4 + 1 / 2 : ℝ) : ℂ) * p₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * p₂ z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (hp₁_diff.const_mul _).sub (hp₂_diff.const_mul _)
  have hq_eq : Set.EqOn q (Complex.eulerDifferentialInverse ζ H) (Metric.ball 0 1) := by
    refine Complex.eqOn_eulerDifferentialInverse_of_eq hζ hq_diff fun z hz ↦ ?_
    have hd1 : DifferentiableAt ℂ p₁ z :=
      hp₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hd2 : DifferentiableAt ℂ p₂ z :=
      hp₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hdq : deriv q z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * deriv p₁ z -
        ((k / 4 - 1 / 2 : ℝ) : ℂ) * deriv p₂ z :=
      ((hd1.hasDerivAt.const_mul _).sub (hd2.hasDerivAt.const_mul _)).deriv
    have h1 := Complex.eulerDifferentialInverse_add_mul_deriv hζ hH₁.differentiableOn hz
    have h2 := Complex.eulerDifferentialInverse_add_mul_deriv hζ hH₂.differentiableOn hz
    change p₁ z + ζ * (z * deriv p₁ z) = H₁ z at h1
    change p₂ z + ζ * (z * deriv p₂ z) = H₂ z at h2
    have hHz : H z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * H₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * H₂ z :=
      hH_rep z hz
    dsimp [q]
    rw [hdq, hHz, ← h1, ← h2]
    ring
  have hp_cara : ∀ {Hi : ℂ → ℂ}, Complex.IsCaratheodoryOfOrder ρ Hi →
      Complex.IsCaratheodoryOfOrder (bernardiOrder ρ γ σ)
        (Complex.eulerDifferentialInverse ζ Hi) :=
    fun {Hi} hHi ↦ by
      have hdiff := Complex.differentiableOn_eulerDifferentialInverse hζ hHi.differentiableOn
      have hzero : Complex.eulerDifferentialInverse ζ Hi 0 = 1 := by
        rw [Complex.eulerDifferentialInverse_zero, hHi.map_zero]
      refine Complex.isCaratheodoryOfOrder_iff.mpr ⟨hdiff, hzero, fun z hz ↦ ?_⟩
      have hsub := Complex.ponnusamy_differential_subordination hρ hζ hdiff hzero
        (fun w hw ↦ by
          rw [Complex.eulerDifferentialInverse_add_mul_deriv hζ hHi.differentiableOn hw]
          exact hHi.re_gt hw) hz
      have hζ_re : ζ.re = γ.re / (σ + 1) := Complex.div_ofReal_re γ (σ + 1)
      rw [bernardiOrder_apply, ← hζ_re]
      exact hsub
  exact (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk
    (bernardiOrder_lt_one hρ hγ hσ)).mpr ⟨p₁, p₂, hp_cara hH₁, hp_cara hH₂,
      fun z hz ↦ (hp_eq hz).trans (hq_eq hz).symm⟩

/-- Real-parameter form of the Mittag-Leffler–Bernardi preservation theorem displaying the
explicit integral order formula. -/
theorem theorem_4_1_real (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ρ γ σ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1)
    (hγ : 0 ≤ γ) (hσ : -1 < σ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hH : Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - (γ : ℂ)) * dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0 z +
        (γ : ℂ) * dslope (mittagLefflerOp m lam α β f) 0 z)) :
    Complex.IsPinchukPadmanabhan k
      (ρ + (1 - ρ) * (2 * (∫ t in (0 : ℝ)..1, (1 + t ^ (γ / (σ + 1)))⁻¹) - 1))
      (dslope (mittagLefflerOp m lam α β (Complex.bernardiOp σ f)) 0) := by
  rw [← bernardiOrder_eq_integral_ofReal]
  exact theorem_4_1 m lam hα hβ hk hρ (by simpa using hγ) hσ hf hH

/-! ### Specialization to the Classical Bernardi Operator -/

/-- Specialization of the Mittag-Leffler–Bernardi preservation theorem to `m = 0`, `lam = 1`,
`α = 0`, and `β = 1` (complex `γ` with `0 ≤ γ.re`). -/
theorem corollary_4_2 {k ρ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1) {γ : ℂ} (hγ : 0 ≤ γ.re) {σ : ℝ}
    (hσ : -1 < σ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hH : Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - γ) * dslope (Complex.bernardiOp σ f) 0 z + γ * dslope f 0 z)) :
    Complex.IsPinchukPadmanabhan k (bernardiOrder ρ γ σ) (dslope (Complex.bernardiOp σ f) 0) := by
  have heq1 : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) :=
    dslope_eqOn_of_eqOn (mittagLefflerOp_zero_zero_one_eqOn 1 hf)
  have heq2 : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 (Complex.bernardiOp σ f)) 0)
      (dslope (Complex.bernardiOp σ f) 0) (Metric.ball 0 1) :=
    dslope_eqOn_of_eqOn (mittagLefflerOp_zero_zero_one_eqOn 1 (hf.bernardiOp hσ))
  have hH' : Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - γ) * dslope (mittagLefflerOp 0 1 0 1 (Complex.bernardiOp σ f)) 0 z +
        γ * dslope (mittagLefflerOp 0 1 0 1 f) 0 z) :=
    hH.congr fun z hz ↦ by dsimp only; rw [heq1 hz, heq2 hz]
  exact (theorem_4_1 0 1 (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
    hk hρ hγ hσ hf hH').congr heq2

/-- Real-parameter form of the classical Bernardi preservation corollary displaying the explicit
integral order formula. -/
theorem corollary_4_2_real {k ρ γ σ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1) (hγ : 0 ≤ γ) (hσ : -1 < σ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hH : Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - (γ : ℂ)) * dslope (Complex.bernardiOp σ f) 0 z + (γ : ℂ) * dslope f 0 z)) :
    Complex.IsPinchukPadmanabhan k
      (ρ + (1 - ρ) * (2 * (∫ t in (0 : ℝ)..1, (1 + t ^ (γ / (σ + 1)))⁻¹) - 1))
      (dslope (Complex.bernardiOp σ f) 0) := by
  rw [← bernardiOrder_eq_integral_ofReal]
  exact corollary_4_2 hk hρ (by simpa using hγ) hσ hf hH

/-! ### Non-Vacuity Witness and Radial Sharpness -/

/-- Joint non-vacuity witness for the Mittag-Leffler–Bernardi preservation theorem on the
non-identity quadratic polynomial `f(z) = z + (1 / 4) * z ^ 2` with `m = 1`, `lam = 1`, `α = 1`,
`β = 1`, `k = 4`, `ρ = 0`, `γ = 1`, and `σ = 1`. -/
theorem nonvacuity_witness_theorem_4_1 :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
    f ≠ id ∧ IsNormalizedAnalytic f ∧ (0 < (1 : ℂ).re ∨ (1 : ℂ) = 0) ∧
      (∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ)) ∧ (2 : ℝ) ≤ 4 ∧
      (0 : ℝ) < 1 ∧ 0 ≤ (1 : ℂ).re ∧ (-1 : ℝ) < 1 ∧ 0 < bernardiOrder 0 1 1 ∧
      Complex.IsPinchukPadmanabhan 4 0 (fun z ↦
        (1 - (1 : ℂ)) * dslope (mittagLefflerOp 1 1 1 1 (Complex.bernardiOp 1 f)) 0 z +
          (1 : ℂ) * dslope (mittagLefflerOp 1 1 1 1 f) 0 z) ∧
      Complex.IsPinchukPadmanabhan 4 (bernardiOrder 0 1 1)
        (dslope (mittagLefflerOp 1 1 1 1 (Complex.bernardiOp 1 f)) 0) := by
  intro f
  have hne : f ≠ id := fun heq ↦ by
    have h1 := congrFun heq 1
    norm_num [f] at h1
  have hdiff_f : Differentiable ℂ f :=
    differentiable_id.add ((differentiable_id.pow 2).const_mul (1 / 4 : ℂ))
  have hf_deriv0 : deriv f 0 = 1 := by
    have hd : HasDerivAt f (1 + (1 / 4 : ℂ) * (2 * 0)) 0 :=
      (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 4 : ℂ)).congr_deriv
        (by ring))
    simpa using hd.deriv
  have hf_norm : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff_f.differentiableOn, by simp [f], hf_deriv0⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => 1 / 4 | _ + 3 => 0
  have ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) :=
    fun z _ ↦ by
      have hfin : HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ n ∈ Finset.range 3, a n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          simp [a]
      simpa [a, Finset.sum_range_succ, f] using hfin
  have hcoeff : ∀ n : ℕ, taylorCoeffZero f n = a n :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball ha_sum
  have hE_eq : ∀ z : ℂ, mittagLefflerOp 1 1 1 1 f z = z + (1 / 2 : ℂ) * z ^ 2 := fun z ↦ by
    rw [mittagLefflerOp_apply]
    have hsum :
        HasSum (fun n : ℕ ↦ mittagLefflerMultiplier 1 1 1 1 n * taylorCoeffZero f n * z ^ n)
          (∑ n ∈ Finset.range 3,
            mittagLefflerMultiplier 1 1 1 1 n * taylorCoeffZero f n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [hcoeff (k + 3), a]
    rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hcoeff 0, hcoeff 1, hcoeff 2]
    rw [mittagLefflerMultiplier_zero, mittagLefflerMultiplier_one,
      mittagLefflerMultiplier_add_two]
    rw [show (1 : ℂ) * ((0 + 1 : ℕ) : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_one]
    simp only [a]
    norm_num
  have hdE_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (mittagLefflerOp 1 1 1 1 f) 0 z = 1 + (1 / 2 : ℂ) * z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, show deriv (mittagLefflerOp 1 1 1 1 f) 0 =
        deriv (fun w : ℂ ↦ w + (1 / 2 : ℂ) * w ^ 2) 0 from congrArg (fun g ↦ deriv g 0)
        (funext hE_eq)]
      have hd : HasDerivAt (fun w : ℂ ↦ w + (1 / 2 : ℂ) * w ^ 2) (1 + (1 / 2 : ℂ) * (2 * 0)) 0 :=
        (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 2 : ℂ)).congr_deriv
          (by ring))
      simpa using hd.deriv
    · rw [dslope_eq_div (mittagLefflerOp_zero_arg 1 1 1 1 f) hz0, hE_eq z]
      field_simp [hz0]
  have hcara : Complex.IsCaratheodoryOfOrder 0 (fun z : ℂ ↦ 1 + (1 / 2 : ℂ) * z) := by
    refine Complex.isCaratheodoryOfOrder_iff.mpr
      ⟨(differentiableOn_const _).add (differentiableOn_id.const_mul _), by simp,
      fun z hz ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre_ge : -((1 / 2 : ℝ) * ‖z‖) ≤ ((1 / 2 : ℂ) * z).re := by
      have h1 : |((1 / 2 : ℂ) * z).re| ≤ ‖(1 / 2 : ℂ) * z‖ := Complex.abs_re_le_norm _
      have h2 : ‖(1 / 2 : ℂ) * z‖ = (1 / 2 : ℝ) * ‖z‖ := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      linarith [neg_abs_le ((1 / 2 : ℂ) * z).re]
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hH_two : Complex.IsPinchukPadmanabhan 2 0 (fun z ↦
      (1 - (1 : ℂ)) * dslope (mittagLefflerOp 1 1 1 1 (Complex.bernardiOp 1 f)) 0 z +
        (1 : ℂ) * dslope (mittagLefflerOp 1 1 1 1 f) 0 z) :=
    ((Complex.isPinchukPadmanabhan_two_iff zero_lt_one).mpr hcara).congr fun z hz ↦ by
      simp [hdE_eq z hz]
  have hH_four : Complex.IsPinchukPadmanabhan 4 0 (fun z ↦
      (1 - (1 : ℂ)) * dslope (mittagLefflerOp 1 1 1 1 (Complex.bernardiOp 1 f)) 0 z +
        (1 : ℂ) * dslope (mittagLefflerOp 1 1 1 1 f) 0 z) :=
    hH_two.mono (le_refl 2) (by norm_num) le_rfl zero_lt_one
  have hβ11 : ∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 1) (β := 1) (Or.inl (by simp)) (by simp)).1
  refine ⟨hne, hf_norm, Or.inl zero_lt_one, hβ11, by norm_num, zero_lt_one, by norm_num,
    by norm_num, lt_bernardiOrder zero_lt_one (by norm_num) (by norm_num), hH_four, ?_⟩
  exact theorem_4_1 1 1 (Or.inl zero_lt_one) hβ11 (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) hf_norm hH_four

/-- Sharpness of `corollary_4_2` at `k = 2`: for any `ρ < 1`, `0 ≤ γ`, and `-1 < σ`, there exists
`f ∈ IsNormalizedAnalytic` satisfying the hypothesis of `corollary_4_2` with `k = 2` whose
`dslope (Complex.bernardiOp σ f) 0` does not lie in `IsCaratheodoryOfOrder ρ'` (nor in
`IsPinchukPadmanabhan 2 ρ'` when `ρ' < 1`) for any `ρ' > bernardiOrder ρ (γ : ℂ) σ`. -/
theorem corollary_4_2_sharp {ρ γ σ : ℝ} (hρ : ρ < 1) (hγ : 0 ≤ γ) (hσ : -1 < σ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      Complex.IsPinchukPadmanabhan 2 ρ (fun z ↦
        (1 - (γ : ℂ)) * dslope (Complex.bernardiOp σ f) 0 z + (γ : ℂ) * dslope f 0 z) ∧
      (∀ ρ' : ℝ, bernardiOrder ρ (γ : ℂ) σ < ρ' →
        ¬ Complex.IsCaratheodoryOfOrder ρ' (dslope (Complex.bernardiOp σ f) 0)) ∧
      (∀ ρ' : ℝ, bernardiOrder ρ (γ : ℂ) σ < ρ' → ρ' < 1 →
        ¬ Complex.IsPinchukPadmanabhan 2 ρ' (dslope (Complex.bernardiOp σ f) 0)) := by
  let x : ℝ := γ / (σ + 1)
  have hx : 0 ≤ x := div_nonneg hγ (by linarith)
  let H : ℂ → ℂ := fun z ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * Complex.cayleyCaratheodoryKernel z
  let q : ℂ → ℂ := Complex.eulerDifferentialInverse (x : ℂ) H
  obtain ⟨hq_diff, hq0, -, hq_tend⟩ :=
    Complex.tendsto_re_eulerDifferentialInverse_neg_ponnusamy hρ hx
  have hq0' : q 0 = 1 := hq0
  let r_fun : ℂ → ℂ := fun z ↦ q z + (z * deriv q z) / ((σ + 1 : ℝ) : ℂ)
  have hr_diff : DifferentiableOn ℂ r_fun (Metric.ball 0 1) :=
    hq_diff.add ((differentiableOn_id.mul (hq_diff.deriv Metric.isOpen_ball)).div_const _)
  let f : ℂ → ℂ := fun z ↦ z * r_fun z
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_id.mul hr_diff
  have hf_deriv0 : deriv f 0 = 1 := by
    have hr_at : DifferentiableAt ℂ r_fun 0 :=
      hr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    have hmul := (hasDerivAt_id' 0).fun_mul hr_at.hasDerivAt
    have hd := hmul.deriv
    simpa [f, r_fun, hq0'] using hd
  have hf_norm : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_deriv0⟩
  have hdslope_f : ∀ z : ℂ, dslope f 0 z = r_fun z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hf_deriv0]
      dsimp [r_fun]
      rw [zero_mul, zero_div, add_zero, hq0']
    · rw [dslope_eq_div hf_norm.map_zero hz0]; dsimp [f]; field_simp [hz0]
  let p : ℂ → ℂ := dslope (Complex.bernardiOp σ f) 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hf_norm.bernardiOp hσ).differentiableOn_dslope
  let c : ℂ := (((σ + 1 : ℝ) : ℂ)⁻¹)
  have hc_re : 0 ≤ c.re := by
    dsimp [c]; rw [← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_nonneg.mpr (by linarith)
  have hp_eq_r : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z + c * (z * deriv p z) = r_fun z :=
    fun z hz ↦ by
      have heq := dslope_mittagLefflerOp_eq_add_mul_deriv_dslope_bernardiOp 0 1 (Or.inr rfl)
        (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
        hσ hf_norm.differentiableOn hf_norm.map_zero hz
      have h1 : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) :=
        dslope_eqOn_of_eqOn (mittagLefflerOp_zero_zero_one_eqOn 1 hf_norm)
      have h2 : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 (Complex.bernardiOp σ f)) 0) p
          (Metric.ball 0 1) :=
        dslope_eqOn_of_eqOn (mittagLefflerOp_zero_zero_one_eqOn 1 (hf_norm.bernardiOp hσ))
      have hd2 : deriv (dslope (mittagLefflerOp 0 1 0 1 (Complex.bernardiOp σ f)) 0) z =
          deriv p z :=
        (h2.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).deriv_eq
      rw [h1 hz, h2 hz, hd2, hdslope_f z] at heq
      dsimp [c]
      rw [heq, div_eq_mul_inv]
      ring
  have hq_eq_r : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w + c * (w * deriv q w) = r_fun w :=
    fun w _ ↦ by dsimp [r_fun, c]; rw [div_eq_mul_inv]; ring
  have hp_eq_q : Set.EqOn p q (Metric.ball 0 1) := fun z hz ↦ by
    have hp_inv := Complex.eqOn_eulerDifferentialInverse_of_eq hc_re hp_diff hp_eq_r hz
    have hq_inv := Complex.eqOn_eulerDifferentialInverse_of_eq hc_re hq_diff hq_eq_r hz
    exact hp_inv.trans hq_inv.symm
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    refine (Complex.isCaratheodoryOfOrder_caratheodoryKernelOfOrder hρ).differentiableOn.congr ?_
    intro z hz
    have hz1 : z ≠ 1 := fun h1 ↦ by simp [h1] at hz
    exact (Complex.caratheodoryKernelOfOrder_eq_affine ρ hz1).symm
  have hcomb_eq_H : Set.EqOn (fun z ↦ (1 - (γ : ℂ)) * p z + (γ : ℂ) * dslope f 0 z) H
      (Metric.ball 0 1) := fun z hz ↦ by
    have hode := Complex.eulerDifferentialInverse_add_mul_deriv (ζ := (x : ℂ)) (by simpa using hx)
      hH_diff hz
    have hσ_ne : ((σ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hx_eq : (x : ℂ) = (γ : ℂ) / ((σ + 1 : ℝ) : ℂ) := by dsimp [x]; push_cast; rfl
    dsimp only
    rw [hp_eq_q hz, hdslope_f z]
    dsimp [r_fun]
    have halg : (1 - (γ : ℂ)) * q z + (γ : ℂ) * (q z + z * deriv q z / ((σ + 1 : ℝ) : ℂ)) =
        q z + (x : ℂ) * (z * deriv q z) := by
      rw [hx_eq]; field_simp [hσ_ne]; ring
    exact halg.trans hode
  have hH_cara : Complex.IsCaratheodoryOfOrder ρ H :=
    (Complex.isCaratheodoryOfOrder_caratheodoryKernelOfOrder hρ).congr fun z hz ↦
      Complex.caratheodoryKernelOfOrder_eq_affine ρ fun h1 ↦ by simp [h1] at hz
  have hH_pp : Complex.IsPinchukPadmanabhan 2 ρ
      (fun z ↦ (1 - (γ : ℂ)) * p z + (γ : ℂ) * dslope f 0 z) :=
    ((Complex.isPinchukPadmanabhan_two_iff hρ).mpr hH_cara).congr hcomb_eq_H.symm
  have hnot_cara : ∀ ρ' : ℝ, bernardiOrder ρ (γ : ℂ) σ < ρ' →
      ¬ Complex.IsCaratheodoryOfOrder ρ' p := by
    intro ρ' hρ'_gt hp_cara
    have hgt : ∀ᶠ r : ℝ in 𝓝[<] 1, ρ' < (q (-(r : ℂ))).re := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr_ball : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      rw [← hp_eq_q hr_ball]
      exact hp_cara.re_gt hr_ball
    have hle : ρ' ≤ bernardiOrder ρ (γ : ℂ) σ := by
      have htend' : Tendsto (fun r : ℝ ↦ (q (-(r : ℂ))).re) (𝓝[<] 1)
          (𝓝 (bernardiOrder ρ (γ : ℂ) σ)) := by
        rw [bernardiOrder_ofReal]
        exact hq_tend
      exact ge_of_tendsto htend' (hgt.mono fun r hr ↦ hr.le)
    linarith
  refine ⟨f, hf_norm, hH_pp, hnot_cara, fun ρ' hρ'_gt hρ'_lt hp_pp ↦
    hnot_cara ρ' hρ'_gt ((Complex.isPinchukPadmanabhan_two_iff hρ'_lt).mp hp_pp)⟩

end Papers.arxiv_2109_13509
