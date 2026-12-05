module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10799.ProtocolModel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Energy Efficiency and OMA-IHS Benchmark Analysis for CNOMA-IHS

This module formalizes the energy efficiency (EE) metric, the proposed time-switching optimization
formula, and the orthogonal multiple access with improved hybrid SWIPT (OMA-IHS) benchmark
protocol of Ahmed Al Amin and Soo Young Shin, *Performance Evaluation of Cooperative NOMA-based
Improved Hybrid SWIPT Protocol* (`arXiv:2106.10799v1`), under standard Lean axioms.

## Main declarations

* `energyEfficiency`, `energyEfficiency_pos`, `energyEfficiency_nonneg`: CNOMA-IHS energy
  efficiency $\mathrm{EE} = C_{\mathrm{sum}} / (2P + P_1 + p_N)$ and positivity/nonnegativity API.
* `relayPower_strictMonoOn_tsRatio`: Strict monotonicity of the DF relay transmit power
  $\theta \mapsto P_1(\theta)$ on $(0, 1)$.
* `thetaStarPaper`, `thetaStarPaper_sub_eq`, `exists_thetaStarPaper_suboptimal`: The paper's
  closed-form candidate $\theta^* = 1 - \frac{E_1}{\eta |h_{S,1}|^2 (2P + P_1 + p_N)}$, its
  explicit algebraic substitution identity, and an explicit witness demonstrating suboptimality
  (both for a one-step evaluation and at an exact fixed point) relative to $\theta = 1 / 10$.
* `sinrX1OmaPaper`, `sinrX2OmaPaper`, `sinrX3OmaPaper`, `sinrX4OmaPaperS1`, `sinrX4OmaPaper12`,
  `relayPowerOmaPaper`, `sinrX3HatOmaPaper`: Printed OMA-IHS SINR and relay-power formulas.
* `sinrX1OmaPhys`, `sinrX2OmaPhys`, `sinrX3OmaPhys`, `sinrX4OmaPhys`, `relayPowerOmaPhys`,
  `sinrX3HatOmaPhys`: Physically normalized 6-slot TDMA OMA-IHS SINRs and relay power.
* `instCapX1Oma`, `instCapX2Oma`, `instCapX3Oma`, `instCapX4Oma`, `energyEfficiencyOma`:
  Instantaneous 6-slot OMA-IHS symbol capacities and OMA-IHS energy efficiency.
* `ergodicCapX1OmaPhys`, `ergodicCapX2OmaPhys`, `ergodicCapX4OmaPhys`, `expectedCapX1OmaPhys_eq`,
  `expectedCapX2OmaPhys_eq`, `expectedCapX4OmaPhys_eq`: Closed-form exponential-integral ergodic
  capacities for $x_1, x_2, x_4$ under Rayleigh fading.
* `sinrX1OmaPaper_ne_phys`, `sinrX4OmaPaperS1_ne_12`, `relayPowerOmaPaper_ne_phys`: Formal
  discrepancy theorems separating the printed OMA-IHS expressions from their physical 6-slot
  counterparts and separating the two conflicting definitions of $\gamma_{x_4}^{\mathrm{OMA}}$.

## Source correspondence

* Section 2.4 (Energy Efficiency of CNOMA-IHS), Equations (36)–(37): `energyEfficiency`,
  `thetaStarPaper`, `thetaStarPaper_sub_eq`, and `exists_thetaStarPaper_suboptimal`.
* Section 2.5 (OMA-IHS), Equations (38)–(45): `sinrX1OmaPaper`–`sinrX3HatOmaPaper`,
  `sinrX1OmaPhys`–`sinrX3HatOmaPhys`, `instCapX1Oma`–`instCapX4Oma`, `energyEfficiencyOma`,
  `ergodicCapX1OmaPhys`–`ergodicCapX4OmaPhys`, and `expectedCapX1OmaPhys_eq`–
  `expectedCapX4OmaPhys_eq`.

## Formalization notes

* Equation (37) vs. maximization of Equation (36): Equation (37) writes
  $\theta^* = 1 - \frac{E_1}{\eta |h_{S,1}|^2 (2P + P_1 + p_N)}$. Substituting
  $E_1 = \frac{1 - \theta}{3} P_1$ (`thetaStarPaper_sub_eq`) shows that the right-hand side still
  depends implicitly on $\theta$ and on the instantaneous channel realization $|h_{S,1}|^2$, while
  omitting the ergodic sum capacity $C_{\mathrm{sum}}(\theta)$ and its derivative. Even when
  $C_{\mathrm{sum}}(\theta) = 1 + \theta$ is strictly increasing in $\theta$, both the one-step
  candidate $\theta'$ evaluated at $\theta = 1 / 10$ and the exact fixed point $\theta_{\mathrm{fp}}
  = 142 / 157 \in (0, 1)$ yield strictly smaller energy efficiency than $\theta = 1 / 10$
  (`exists_thetaStarPaper_suboptimal`).
* Section 2.5 printed SINR scaling: With $\rho = P / \sigma^2$, the printed expressions
  $\gamma_{x_1}^{\mathrm{OMA}} = \rho |h_{S,2}|^2 P$, $\gamma_{x_2}^{\mathrm{OMA}} =
  (1 - \delta)\rho |h_{S,1}|^2 P$, $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{S,1}|^2 P$, and
  $\gamma_{\hat{x}_3}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P_1^{\mathrm{OMA}}$ multiply by $P$ or
  $\rho$ a second time (`sinrX1OmaPaper_ne_phys` for $P \neq 1$).
* Section 2.5 conflicting definitions of $\gamma_{x_4}^{\mathrm{OMA}}$: The text assigns slot $t_6$
  to direct $S \to UE_1$ transmission of $x_4$, matching $\gamma_{x_4}^{\mathrm{OMA}} =
  \rho |h_{S,1}|^2 P$ on the first line of the display, whereas the next line redefines
  $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P$ (`sinrX4OmaPaperS1_ne_12`). Moreover, the text
  assigns slot $t_4$ to direct $S \to UE_2$ transmission of $x_3$ (so physically
  $\gamma_{x_3,\mathrm{phys}}^{\mathrm{OMA}} = \rho |h_{S,2}|^2$), whereas the display prints
  $(1 - \delta)\rho |h_{S,1}|^2 P$.
* Section 2.5 OMA relay power $P_1^{\mathrm{OMA}}$: In the 6-slot TDMA protocol with equal slots
  $t_1 = \dots = t_6 = 1/6$, energy is harvested during $t_1$ (TS) and fraction $\delta$ of $t_3$
  (PS) and expended over $t_5$, giving $P_1^{\mathrm{OMA,phys}} =
  \eta \rho |h_{S,1}|^2 (1 + \delta)$, whereas the printed formula
  $\eta \rho |h_{S,1}|^2 \left(\frac{6\theta}{1 - \theta} + \delta\right)$ agrees with
  $P_1^{\mathrm{OMA,phys}}$ on $(0, 1)$ only at $\theta = 1 / 7$ (`relayPowerOmaPaper_ne_phys`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2106_10799

/-! ### Section 2.4: Energy Efficiency and Time-Switching Optimization -/

/-- Energy efficiency $\mathrm{EE} = \frac{C_{\mathrm{sum}}}{2P + P_1 + p_N}$ of the CNOMA-IHS
scheme. -/
noncomputable def energyEfficiency (Csum P P1 pN : ℝ) : ℝ :=
  Csum / (2 * P + P1 + pN)

/-- Definitional equation for `energyEfficiency`. -/
theorem energyEfficiency_def (Csum P P1 pN : ℝ) :
    energyEfficiency Csum P P1 pN = Csum / (2 * P + P1 + pN) := rfl

/-- Simplification rule for `energyEfficiency`. -/
@[simp, grind =]
theorem energyEfficiency_apply (Csum P P1 pN : ℝ) :
    energyEfficiency Csum P P1 pN = Csum / (2 * P + P1 + pN) := rfl

/-- Positivity of `energyEfficiency` when $C_{\mathrm{sum}} > 0$, $P > 0$, $P_1 \ge 0$, and
$p_N \ge 0$. -/
theorem energyEfficiency_pos {Csum P P1 pN : ℝ}
    (hC : 0 < Csum) (hP : 0 < P) (hP1 : 0 ≤ P1) (hpN : 0 ≤ pN) :
    0 < energyEfficiency Csum P P1 pN := by
  simp only [energyEfficiency_apply]
  exact div_pos hC (by linarith)

/-- Nonnegativity of `energyEfficiency` when $C_{\mathrm{sum}} \ge 0$, $P \ge 0$, $P_1 \ge 0$, and
$p_N \ge 0$. -/
theorem energyEfficiency_nonneg {Csum P P1 pN : ℝ}
    (hC : 0 ≤ Csum) (hP : 0 ≤ P) (hP1 : 0 ≤ P1) (hpN : 0 ≤ pN) :
    0 ≤ energyEfficiency Csum P P1 pN := by
  simp only [energyEfficiency_apply]
  exact div_nonneg hC (by linarith)

/-- Strict monotonicity of the DF relay transmit power $\theta \mapsto P_1(\theta)$ on $(0, 1)$
when $\eta > 0$, $\rho > 0$, and $h_{S,1} \neq 0$. -/
theorem relayPower_strictMonoOn_tsRatio {η ρ δ : ℝ} {hS1 : ℂ}
    (hη : 0 < η) (hρ : 0 < ρ) (hh : hS1 ≠ 0) :
    StrictMonoOn (fun θ ↦ relayPower η ρ θ δ hS1) (Set.Ioo 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  simp only [relayPower_apply]
  have hhsq : 0 < ‖hS1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hpre : 0 < η * ρ * ‖hS1‖ ^ 2 := by positivity
  have hdiv : 3 * θ₁ / (1 - θ₁) < 3 * θ₂ / (1 - θ₂) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hθ₁.2) (sub_pos.mpr hθ₂.2)]
    nlinarith
  exact mul_lt_mul_of_pos_left (add_lt_add_left hdiv δ) hpre

/-- Printed closed-form candidate $\theta^* = 1 - \frac{E_1}{\eta |h_{S,1}|^2 (2P + P_1 + p_N)}$
for energy-efficiency optimization. -/
noncomputable def thetaStarPaper (E1 η hS1Sq P P1 pN : ℝ) : ℝ :=
  1 - E1 / (η * hS1Sq * (2 * P + P1 + pN))

/-- Definitional equation for `thetaStarPaper`. -/
theorem thetaStarPaper_def (E1 η hS1Sq P P1 pN : ℝ) :
    thetaStarPaper E1 η hS1Sq P P1 pN = 1 - E1 / (η * hS1Sq * (2 * P + P1 + pN)) := rfl

/-- Simplification rule for `thetaStarPaper`. -/
@[simp, grind =]
theorem thetaStarPaper_apply (E1 η hS1Sq P P1 pN : ℝ) :
    thetaStarPaper E1 η hS1Sq P P1 pN = 1 - E1 / (η * hS1Sq * (2 * P + P1 + pN)) := rfl

/-- Substituting $E_1 = \frac{1 - \theta}{3} P_1$ into `thetaStarPaper` expresses the right-hand
side in terms of $\theta$, $P_1(\theta)$, and $|h_{S,1}|^2$, without reference to
$C_{\mathrm{sum}}$. -/
theorem thetaStarPaper_sub_eq (η ρ θ δ P pN : ℝ) (hS1 : ℂ) (hθ : θ ≠ 1) :
    thetaStarPaper (harvestedEnergy η ρ θ δ 1 hS1) η (‖hS1‖ ^ 2) P
      (relayPower η ρ θ δ hS1) pN =
      1 - ((1 - θ) * relayPower η ρ θ δ hS1) /
        (3 * η * ‖hS1‖ ^ 2 * (2 * P + relayPower η ρ θ δ hS1 + pN)) := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hE1 : harvestedEnergy η ρ θ δ 1 hS1 =
      ((1 - θ) / 3) * relayPower η ρ θ δ hS1 := by
    simp only [harvestedEnergy_apply, relayPower_apply]
    field_simp [h1θ]
  rw [thetaStarPaper_apply, hE1]
  congr 1
  rw [div_mul_eq_mul_div, div_div]
  congr 1
  ring

/-- Explicit admissible witness showing that `thetaStarPaper` fails to maximize
`energyEfficiency` even when $C_{\mathrm{sum}}(\theta) = 1 + \theta$ is strictly increasing:
at $\theta = 1 / 10$, both the one-step candidate $\theta'$ and the exact fixed point
$\theta_{\mathrm{fp}} = 142 / 157 \in (0, 1)$ lie in $(0, 1)$ and yield strictly smaller energy
efficiency than $\theta = 1 / 10$. -/
theorem exists_thetaStarPaper_suboptimal :
    ∃ (P ρ δ η pN : ℝ) (hS1 : ℂ) (Csum : ℝ → ℝ) (θ θfp : ℝ),
      0 < P ∧ 0 < ρ ∧ θ ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < η ∧ η ≤ 1 ∧
      0 < pN ∧ pN < 1 ∧ hS1 ≠ 0 ∧ StrictMono Csum ∧ (∀ x ∈ Set.Ioo 0 1, 0 < Csum x) ∧
      (let E1 := harvestedEnergy η ρ θ δ 1 hS1
       let P1 := relayPower η ρ θ δ hS1
       let θ' := thetaStarPaper E1 η (‖hS1‖ ^ 2) P P1 pN
       θ' ∈ Set.Ioo 0 1 ∧
       energyEfficiency (Csum θ') P (relayPower η ρ θ' δ hS1) pN <
         energyEfficiency (Csum θ) P P1 pN) ∧
      (θfp ∈ Set.Ioo 0 1 ∧
       thetaStarPaper (harvestedEnergy η ρ θfp δ 1 hS1) η (‖hS1‖ ^ 2) P
         (relayPower η ρ θfp δ hS1) pN = θfp ∧
       energyEfficiency (Csum θfp) P (relayPower η ρ θfp δ hS1) pN <
         energyEfficiency (Csum θ) P (relayPower η ρ θ δ hS1) pN) := by
  refine ⟨1, 1, 2 / 5, 1, 2 / 5, ((1 / 2 : ℝ) : ℂ), fun x ↦ 1 + x, 1 / 10, 142 / 157, ?_⟩
  have hnorm : ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [Complex.norm_real]
    norm_num
  have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, hne,
    fun _ _ h ↦ by linarith, fun x hx ↦ by linarith [hx.1], ?_, ?_⟩
  · dsimp only
    simp only [harvestedEnergy_apply, relayPower_apply, thetaStarPaper_apply,
      energyEfficiency_apply, hnorm]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · simp only [harvestedEnergy_apply, relayPower_apply, thetaStarPaper_apply,
      energyEfficiency_apply, hnorm]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-! ### Section 2.5: OMA-IHS Benchmark Protocol -/

/-- Printed OMA-IHS SNR $\gamma_{x_1}^{\mathrm{OMA}} = \rho |h_{S,2}|^2 P$ for decoding $x_1$
at $UE_2$ during slot $t_2$. -/
noncomputable def sinrX1OmaPaper (ρ P : ℝ) (hS2 : ℂ) : ℝ :=
  ρ * ‖hS2‖ ^ 2 * P

/-- Definitional equation for `sinrX1OmaPaper`. -/
theorem sinrX1OmaPaper_def (ρ P : ℝ) (hS2 : ℂ) :
    sinrX1OmaPaper ρ P hS2 = ρ * ‖hS2‖ ^ 2 * P := rfl

/-- Simplification rule for `sinrX1OmaPaper`. -/
@[simp, grind =]
theorem sinrX1OmaPaper_apply (ρ P : ℝ) (hS2 : ℂ) :
    sinrX1OmaPaper ρ P hS2 = ρ * ‖hS2‖ ^ 2 * P := rfl

/-- Printed OMA-IHS SNR $\gamma_{x_2}^{\mathrm{OMA}} = (1 - \delta)\rho |h_{S,1}|^2 P$ for
decoding $x_2$ at $UE_1$ during slot $t_3$. -/
noncomputable def sinrX2OmaPaper (δ ρ P : ℝ) (hS1 : ℂ) : ℝ :=
  (1 - δ) * ρ * ‖hS1‖ ^ 2 * P

/-- Definitional equation for `sinrX2OmaPaper`. -/
theorem sinrX2OmaPaper_def (δ ρ P : ℝ) (hS1 : ℂ) :
    sinrX2OmaPaper δ ρ P hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * P := rfl

/-- Simplification rule for `sinrX2OmaPaper`. -/
@[simp, grind =]
theorem sinrX2OmaPaper_apply (δ ρ P : ℝ) (hS1 : ℂ) :
    sinrX2OmaPaper δ ρ P hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * P := rfl

/-- Printed OMA-IHS SNR $\gamma_{x_3}^{\mathrm{OMA}} = (1 - \delta)\rho |h_{S,1}|^2 P$ for
$x_3$. -/
noncomputable def sinrX3OmaPaper (δ ρ P : ℝ) (hS1 : ℂ) : ℝ :=
  (1 - δ) * ρ * ‖hS1‖ ^ 2 * P

/-- Definitional equation for `sinrX3OmaPaper`. -/
theorem sinrX3OmaPaper_def (δ ρ P : ℝ) (hS1 : ℂ) :
    sinrX3OmaPaper δ ρ P hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * P := rfl

/-- Simplification rule for `sinrX3OmaPaper`. -/
@[simp, grind =]
theorem sinrX3OmaPaper_apply (δ ρ P : ℝ) (hS1 : ℂ) :
    sinrX3OmaPaper δ ρ P hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * P := rfl

/-- First printed OMA-IHS SNR $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{S,1}|^2 P$ for $x_4$ on
the direct $S \to UE_1$ link. -/
noncomputable def sinrX4OmaPaperS1 (ρ P : ℝ) (hS1 : ℂ) : ℝ :=
  ρ * ‖hS1‖ ^ 2 * P

/-- Definitional equation for `sinrX4OmaPaperS1`. -/
theorem sinrX4OmaPaperS1_def (ρ P : ℝ) (hS1 : ℂ) :
    sinrX4OmaPaperS1 ρ P hS1 = ρ * ‖hS1‖ ^ 2 * P := rfl

/-- Simplification rule for `sinrX4OmaPaperS1`. -/
@[simp, grind =]
theorem sinrX4OmaPaperS1_apply (ρ P : ℝ) (hS1 : ℂ) :
    sinrX4OmaPaperS1 ρ P hS1 = ρ * ‖hS1‖ ^ 2 * P := rfl

/-- Second printed OMA-IHS SNR $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P$ for $x_4$
using the relay link $h_{1,2}$. -/
noncomputable def sinrX4OmaPaper12 (ρ P : ℝ) (h12 : ℂ) : ℝ :=
  ρ * ‖h12‖ ^ 2 * P

/-- Definitional equation for `sinrX4OmaPaper12`. -/
theorem sinrX4OmaPaper12_def (ρ P : ℝ) (h12 : ℂ) :
    sinrX4OmaPaper12 ρ P h12 = ρ * ‖h12‖ ^ 2 * P := rfl

/-- Simplification rule for `sinrX4OmaPaper12`. -/
@[simp, grind =]
theorem sinrX4OmaPaper12_apply (ρ P : ℝ) (h12 : ℂ) :
    sinrX4OmaPaper12 ρ P h12 = ρ * ‖h12‖ ^ 2 * P := rfl

/-- Printed OMA-IHS relay power $P_1^{\mathrm{OMA}} = \eta \rho |h_{S,1}|^2
\left(\frac{6\theta}{1 - \theta} + \delta\right)$. -/
noncomputable def relayPowerOmaPaper (η ρ θ δ : ℝ) (hS1 : ℂ) : ℝ :=
  η * ρ * ‖hS1‖ ^ 2 * (6 * θ / (1 - θ) + δ)

/-- Definitional equation for `relayPowerOmaPaper`. -/
theorem relayPowerOmaPaper_def (η ρ θ δ : ℝ) (hS1 : ℂ) :
    relayPowerOmaPaper η ρ θ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (6 * θ / (1 - θ) + δ) := rfl

/-- Simplification rule for `relayPowerOmaPaper`. -/
@[simp, grind =]
theorem relayPowerOmaPaper_apply (η ρ θ δ : ℝ) (hS1 : ℂ) :
    relayPowerOmaPaper η ρ θ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (6 * θ / (1 - θ) + δ) := rfl

/-- Printed OMA-IHS relay-link SNR $\gamma_{\hat{x}_3}^{\mathrm{OMA}} =
\rho |h_{1,2}|^2 P_1^{\mathrm{OMA}}$. -/
noncomputable def sinrX3HatOmaPaper (ρ P1Oma : ℝ) (h12 : ℂ) : ℝ :=
  ρ * ‖h12‖ ^ 2 * P1Oma

/-- Definitional equation for `sinrX3HatOmaPaper`. -/
theorem sinrX3HatOmaPaper_def (ρ P1Oma : ℝ) (h12 : ℂ) :
    sinrX3HatOmaPaper ρ P1Oma h12 = ρ * ‖h12‖ ^ 2 * P1Oma := rfl

/-- Simplification rule for `sinrX3HatOmaPaper`. -/
@[simp, grind =]
theorem sinrX3HatOmaPaper_apply (ρ P1Oma : ℝ) (h12 : ℂ) :
    sinrX3HatOmaPaper ρ P1Oma h12 = ρ * ‖h12‖ ^ 2 * P1Oma := rfl

/-- Physically normalized 6-slot OMA-IHS SNR $\gamma_{x_1,\mathrm{phys}}^{\mathrm{OMA}} =
\rho |h_{S,2}|^2$ for decoding $x_1$ at $UE_2$ during slot $t_2$. -/
noncomputable def sinrX1OmaPhys (ρ : ℝ) (hS2 : ℂ) : ℝ :=
  ρ * ‖hS2‖ ^ 2

/-- Definitional equation for `sinrX1OmaPhys`. -/
theorem sinrX1OmaPhys_def (ρ : ℝ) (hS2 : ℂ) :
    sinrX1OmaPhys ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Simplification rule for `sinrX1OmaPhys`. -/
@[simp, grind =]
theorem sinrX1OmaPhys_apply (ρ : ℝ) (hS2 : ℂ) :
    sinrX1OmaPhys ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Physically normalized 6-slot OMA-IHS SNR $\gamma_{x_2,\mathrm{phys}}^{\mathrm{OMA}} =
(1 - \delta)\rho |h_{S,1}|^2$ for decoding $x_2$ at $UE_1$ during slot $t_3$. -/
noncomputable def sinrX2OmaPhys (δ ρ : ℝ) (hS1 : ℂ) : ℝ :=
  (1 - δ) * ρ * ‖hS1‖ ^ 2

/-- Definitional equation for `sinrX2OmaPhys`. -/
theorem sinrX2OmaPhys_def (δ ρ : ℝ) (hS1 : ℂ) :
    sinrX2OmaPhys δ ρ hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 := rfl

/-- Simplification rule for `sinrX2OmaPhys`. -/
@[simp, grind =]
theorem sinrX2OmaPhys_apply (δ ρ : ℝ) (hS1 : ℂ) :
    sinrX2OmaPhys δ ρ hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 := rfl

/-- Physically normalized 6-slot OMA-IHS SNR $\gamma_{x_3,\mathrm{phys}}^{\mathrm{OMA}} =
\rho |h_{S,2}|^2$ for direct transmission of $x_3$ from $S$ to $UE_2$ during slot $t_4$. -/
noncomputable def sinrX3OmaPhys (ρ : ℝ) (hS2 : ℂ) : ℝ :=
  ρ * ‖hS2‖ ^ 2

/-- Definitional equation for `sinrX3OmaPhys`. -/
theorem sinrX3OmaPhys_def (ρ : ℝ) (hS2 : ℂ) :
    sinrX3OmaPhys ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Simplification rule for `sinrX3OmaPhys`. -/
@[simp, grind =]
theorem sinrX3OmaPhys_apply (ρ : ℝ) (hS2 : ℂ) :
    sinrX3OmaPhys ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Physically normalized 6-slot OMA-IHS SNR $\gamma_{x_4,\mathrm{phys}}^{\mathrm{OMA}} =
\rho |h_{S,1}|^2$ for direct transmission of $x_4$ from $S$ to $UE_1$ during slot $t_6$. -/
noncomputable def sinrX4OmaPhys (ρ : ℝ) (hS1 : ℂ) : ℝ :=
  ρ * ‖hS1‖ ^ 2

/-- Definitional equation for `sinrX4OmaPhys`. -/
theorem sinrX4OmaPhys_def (ρ : ℝ) (hS1 : ℂ) :
    sinrX4OmaPhys ρ hS1 = ρ * ‖hS1‖ ^ 2 := rfl

/-- Simplification rule for `sinrX4OmaPhys`. -/
@[simp, grind =]
theorem sinrX4OmaPhys_apply (ρ : ℝ) (hS1 : ℂ) :
    sinrX4OmaPhys ρ hS1 = ρ * ‖hS1‖ ^ 2 := rfl

/-- Physically consistent 6-slot OMA-IHS DF relay power
$P_1^{\mathrm{OMA,phys}} = \eta \rho |h_{S,1}|^2 (1 + \delta)$. -/
noncomputable def relayPowerOmaPhys (η ρ δ : ℝ) (hS1 : ℂ) : ℝ :=
  η * ρ * ‖hS1‖ ^ 2 * (1 + δ)

/-- Definitional equation for `relayPowerOmaPhys`. -/
theorem relayPowerOmaPhys_def (η ρ δ : ℝ) (hS1 : ℂ) :
    relayPowerOmaPhys η ρ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (1 + δ) := rfl

/-- Simplification rule for `relayPowerOmaPhys`. -/
@[simp, grind =]
theorem relayPowerOmaPhys_apply (η ρ δ : ℝ) (hS1 : ℂ) :
    relayPowerOmaPhys η ρ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (1 + δ) := rfl

/-- Physically normalized 6-slot OMA-IHS relay-link SNR
$\gamma_{\hat{x}_3,\mathrm{phys}}^{\mathrm{OMA}} = |h_{1,2}|^2 P_1^{\mathrm{OMA,phys}}$ during
slot $t_5$. -/
noncomputable def sinrX3HatOmaPhys (η ρ δ : ℝ) (hS1 h12 : ℂ) : ℝ :=
  ‖h12‖ ^ 2 * relayPowerOmaPhys η ρ δ hS1

/-- Definitional equation for `sinrX3HatOmaPhys`. -/
theorem sinrX3HatOmaPhys_def (η ρ δ : ℝ) (hS1 h12 : ℂ) :
    sinrX3HatOmaPhys η ρ δ hS1 h12 = ‖h12‖ ^ 2 * relayPowerOmaPhys η ρ δ hS1 := rfl

/-- Simplification rule for `sinrX3HatOmaPhys`. -/
@[simp, grind =]
theorem sinrX3HatOmaPhys_apply (η ρ δ : ℝ) (hS1 h12 : ℂ) :
    sinrX3HatOmaPhys η ρ δ hS1 h12 = ‖h12‖ ^ 2 * relayPowerOmaPhys η ρ δ hS1 := rfl

/-- Instantaneous OMA-IHS capacity $C_{x_1}^{\mathrm{OMA}} = \frac{1}{6} \log_2(1 + \gamma)$
for symbol $x_1$. -/
noncomputable def instCapX1Oma (γ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.logb 2 (1 + γ)

/-- Definitional equation for `instCapX1Oma`. -/
theorem instCapX1Oma_def (γ : ℝ) :
    instCapX1Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Simplification rule for `instCapX1Oma`. -/
@[simp, grind =]
theorem instCapX1Oma_apply (γ : ℝ) :
    instCapX1Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Instantaneous OMA-IHS capacity $C_{x_2}^{\mathrm{OMA}} = \frac{1}{6} \log_2(1 + \gamma)$
for symbol $x_2$. -/
noncomputable def instCapX2Oma (γ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.logb 2 (1 + γ)

/-- Definitional equation for `instCapX2Oma`. -/
theorem instCapX2Oma_def (γ : ℝ) :
    instCapX2Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Simplification rule for `instCapX2Oma`. -/
@[simp, grind =]
theorem instCapX2Oma_apply (γ : ℝ) :
    instCapX2Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Instantaneous OMA-IHS DF cooperative capacity
$C_{x_3}^{\mathrm{OMA}} = \frac{1}{6} \log_2(1 + \min(\gamma_{x_3}^{\mathrm{OMA}},
\gamma_{\hat{x}_3}^{\mathrm{OMA}}))$ for symbol $x_3$. -/
noncomputable def instCapX3Oma (γx3 γx3hat : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.logb 2 (1 + min γx3 γx3hat)

/-- Definitional equation for `instCapX3Oma`. -/
theorem instCapX3Oma_def (γx3 γx3hat : ℝ) :
    instCapX3Oma γx3 γx3hat = (1 / 6 : ℝ) * Real.logb 2 (1 + min γx3 γx3hat) := rfl

/-- Simplification rule for `instCapX3Oma`. -/
@[simp, grind =]
theorem instCapX3Oma_apply (γx3 γx3hat : ℝ) :
    instCapX3Oma γx3 γx3hat = (1 / 6 : ℝ) * Real.logb 2 (1 + min γx3 γx3hat) := rfl

/-- Instantaneous OMA-IHS capacity $C_{x_4}^{\mathrm{OMA}} = \frac{1}{6} \log_2(1 + \gamma)$
for symbol $x_4$. -/
noncomputable def instCapX4Oma (γ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.logb 2 (1 + γ)

/-- Definitional equation for `instCapX4Oma`. -/
theorem instCapX4Oma_def (γ : ℝ) :
    instCapX4Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Simplification rule for `instCapX4Oma`. -/
@[simp, grind =]
theorem instCapX4Oma_apply (γ : ℝ) :
    instCapX4Oma γ = (1 / 6 : ℝ) * Real.logb 2 (1 + γ) := rfl

/-- Energy efficiency $\mathrm{EE}_{\mathrm{OMA}} = \frac{C_{\mathrm{sum}}^{\mathrm{OMA}}}
{5P + P_1^{\mathrm{OMA}}}$ of the 6-slot OMA-IHS benchmark scheme. -/
noncomputable def energyEfficiencyOma (CsumOma P P1Oma : ℝ) : ℝ :=
  CsumOma / (5 * P + P1Oma)

/-- Definitional equation for `energyEfficiencyOma`. -/
theorem energyEfficiencyOma_def (CsumOma P P1Oma : ℝ) :
    energyEfficiencyOma CsumOma P P1Oma = CsumOma / (5 * P + P1Oma) := rfl

/-- Simplification rule for `energyEfficiencyOma`. -/
@[simp, grind =]
theorem energyEfficiencyOma_apply (CsumOma P P1Oma : ℝ) :
    energyEfficiencyOma CsumOma P P1Oma = CsumOma / (5 * P + P1Oma) := rfl

/-- Positivity of `energyEfficiencyOma` when $C_{\mathrm{sum}}^{\mathrm{OMA}} > 0$, $P > 0$,
and $P_1^{\mathrm{OMA}} \ge 0$. -/
theorem energyEfficiencyOma_pos {CsumOma P P1Oma : ℝ}
    (hC : 0 < CsumOma) (hP : 0 < P) (hP1 : 0 ≤ P1Oma) :
    0 < energyEfficiencyOma CsumOma P P1Oma := by
  simp only [energyEfficiencyOma_apply]
  exact div_pos hC (by linarith)

/-- Nonnegativity of `energyEfficiencyOma` when $C_{\mathrm{sum}}^{\mathrm{OMA}} \ge 0$,
$P \ge 0$, and $P_1^{\mathrm{OMA}} \ge 0$. -/
theorem energyEfficiencyOma_nonneg {CsumOma P P1Oma : ℝ}
    (hC : 0 ≤ CsumOma) (hP : 0 ≤ P) (hP1 : 0 ≤ P1Oma) :
    0 ≤ energyEfficiencyOma CsumOma P P1Oma := by
  simp only [energyEfficiencyOma_apply]
  exact div_nonneg hC (by linarith)

/-! ### Closed-Form Ergodic Capacities for OMA-IHS -/

/-- Closed-form ergodic capacity of symbol $x_1$ in the physically normalized OMA-IHS protocol:
$\frac{-\mathrm{Ei}\!\left(-\frac{1}{\lambda_{S,2} \rho}\right)
\exp\!\left(\frac{1}{\lambda_{S,2} \rho}\right)}{6 \log 2}$. -/
noncomputable def ergodicCapX1OmaPhys («λS2» ρ : ℝ) : ℝ :=
  (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) * Real.exp (1 / («λS2» * ρ))) /
    (6 * Real.log 2)

/-- Definitional equation for `ergodicCapX1OmaPhys`. -/
theorem ergodicCapX1OmaPhys_def («λS2» ρ : ℝ) :
    ergodicCapX1OmaPhys «λS2» ρ =
      (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) * Real.exp (1 / («λS2» * ρ))) /
        (6 * Real.log 2) := rfl

/-- Simplification rule for `ergodicCapX1OmaPhys`. -/
@[simp, grind =]
theorem ergodicCapX1OmaPhys_apply («λS2» ρ : ℝ) :
    ergodicCapX1OmaPhys «λS2» ρ =
      (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) * Real.exp (1 / («λS2» * ρ))) /
        (6 * Real.log 2) := rfl

/-- Closed-form ergodic capacity of symbol $x_2$ in the physically normalized OMA-IHS protocol:
$\frac{-\mathrm{Ei}\!\left(-\frac{1}{(1 - \delta)\lambda_{S,1} \rho}\right)
\exp\!\left(\frac{1}{(1 - \delta)\lambda_{S,1} \rho}\right)}{6 \log 2}$. -/
noncomputable def ergodicCapX2OmaPhys (δ «λS1» ρ : ℝ) : ℝ :=
  (-Real.cauchyExpIntegral (-1 / ((1 - δ) * «λS1» * ρ)) *
    Real.exp (1 / ((1 - δ) * «λS1» * ρ))) / (6 * Real.log 2)

/-- Definitional equation for `ergodicCapX2OmaPhys`. -/
theorem ergodicCapX2OmaPhys_def (δ «λS1» ρ : ℝ) :
    ergodicCapX2OmaPhys δ «λS1» ρ =
      (-Real.cauchyExpIntegral (-1 / ((1 - δ) * «λS1» * ρ)) *
        Real.exp (1 / ((1 - δ) * «λS1» * ρ))) / (6 * Real.log 2) := rfl

/-- Simplification rule for `ergodicCapX2OmaPhys`. -/
@[simp, grind =]
theorem ergodicCapX2OmaPhys_apply (δ «λS1» ρ : ℝ) :
    ergodicCapX2OmaPhys δ «λS1» ρ =
      (-Real.cauchyExpIntegral (-1 / ((1 - δ) * «λS1» * ρ)) *
        Real.exp (1 / ((1 - δ) * «λS1» * ρ))) / (6 * Real.log 2) := rfl

/-- Closed-form ergodic capacity of symbol $x_4$ in the physically normalized OMA-IHS protocol:
$\frac{-\mathrm{Ei}\!\left(-\frac{1}{\lambda_{S,1} \rho}\right)
\exp\!\left(\frac{1}{\lambda_{S,1} \rho}\right)}{6 \log 2}$. -/
noncomputable def ergodicCapX4OmaPhys («λS1» ρ : ℝ) : ℝ :=
  (-Real.cauchyExpIntegral (-1 / («λS1» * ρ)) * Real.exp (1 / («λS1» * ρ))) /
    (6 * Real.log 2)

/-- Definitional equation for `ergodicCapX4OmaPhys`. -/
theorem ergodicCapX4OmaPhys_def («λS1» ρ : ℝ) :
    ergodicCapX4OmaPhys «λS1» ρ =
      (-Real.cauchyExpIntegral (-1 / («λS1» * ρ)) * Real.exp (1 / («λS1» * ρ))) /
        (6 * Real.log 2) := rfl

/-- Simplification rule for `ergodicCapX4OmaPhys`. -/
@[simp, grind =]
theorem ergodicCapX4OmaPhys_apply («λS1» ρ : ℝ) :
    ergodicCapX4OmaPhys «λS1» ρ =
      (-Real.cauchyExpIntegral (-1 / («λS1» * ρ)) * Real.exp (1 / («λS1» * ρ))) /
        (6 * Real.log 2) := rfl

private lemma integrableOn_exp_neg_mul_log_one_add {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x)) * Real.log (1 + a * x)) (Set.Ioi 0) := by
  have hx_int : IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x)) * x) (Set.Ioi 0) := by
    have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun x : ℝ ↦ x ^ 1)).mp (TauCeti.Probability.integrable_pow_expMeasure hr 1)
    simpa [smul_eq_mul] using h
  refine (hx_int.const_mul a).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h1ax : 0 < 1 + a * x := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 + a * x) := Real.log_nonneg (by linarith [mul_pos ha hx])
  have hlog_le : Real.log (1 + a * x) ≤ a * x := by
    linarith [Real.log_le_sub_one_of_pos h1ax]
  rw [Real.norm_of_nonneg (by positivity)]
  calc r * Real.exp (-(r * x)) * Real.log (1 + a * x)
    _ ≤ r * Real.exp (-(r * x)) * (a * x) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = a * (r * Real.exp (-(r * x)) * x) := by ring

private lemma intervalIntegral_exp_neg_mul_log_one_add {r a R : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..R, r * Real.exp (-(r * x)) * Real.log (1 + a * x)) =
      -Real.exp (-(r * R)) * Real.log (1 + a * R) +
        Real.exp (r / a) * Real.expIntegralE1 (r / a) -
        Real.exp (r / a) * Real.expIntegralE1 (r * R + r / a) := by
  let G : ℝ → ℝ := fun x ↦
    -Real.exp (-(r * x)) * Real.log (1 + a * x) -
      Real.exp (r / a) * Real.expIntegralE1 (r * x + r / a)
  have hG_deriv : ∀ x ∈ Set.uIcc 0 R,
      HasDerivAt G (r * Real.exp (-(r * x)) * Real.log (1 + a * x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hx0 : 0 ≤ x := hx.1
    have h1ax : 0 < 1 + a * x := by positivity
    have harg : 0 < r * x + r / a := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-(r * t))) (r * Real.exp (-(r * x))) x :=
      ((((hasDerivAt_id x).const_mul r).neg.exp).neg).congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).const_add 1
      exact hlin.log h1ax.ne'
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.exp (r / a) * Real.expIntegralE1 (r * t + r / a))
        (Real.exp (r / a) * ((-Real.exp (-(r * x + r / a)) / (r * x + r / a)) * r)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ r * t + r / a) r x := by
        simpa using ((hasDerivAt_id x).const_mul r).add_const (r / a)
      exact ((Real.hasDerivAt_expIntegralE1 harg).comp x hlin).const_mul (Real.exp (r / a))
    refine ((hd1.mul hd2).sub hd3).congr_deriv ?_
    have hexp_eq : Real.exp (r / a) * Real.exp (-(r * x + r / a)) = Real.exp (-(r * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hfrac : r / (r * x + r / a) = a / (1 + a * x) := by
      rw [div_eq_div_iff harg.ne' h1ax.ne']
      field_simp [ha.ne']
      ring
    calc r * Real.exp (-(r * x)) * Real.log (1 + a * x) +
          -Real.exp (-(r * x)) * (a / (1 + a * x)) -
          Real.exp (r / a) * (-Real.exp (-(r * x + r / a)) / (r * x + r / a) * r)
      _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) -
            Real.exp (-(r * x)) * (a / (1 + a * x)) +
            (Real.exp (r / a) * Real.exp (-(r * x + r / a))) * (r / (r * x + r / a)) := by
        ring
      _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) -
            Real.exp (-(r * x)) * (a / (1 + a * x)) +
            Real.exp (-(r * x)) * (a / (1 + a * x)) := by
        rw [hexp_eq, hfrac]
      _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) := by
        ring
  have hint_0R : IntervalIntegrable
      (fun x : ℝ ↦ r * Real.exp (-(r * x)) * Real.log (1 + a * x)) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR]
    fun_prop (disch := intro x hx; have hx0 : 0 ≤ x := hx.1; positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_0R
  have hG0 : G 0 = -Real.exp (r / a) * Real.expIntegralE1 (r / a) := by
    simp [G]
  rw [hftc, hG0]
  dsimp [G]
  ring

private lemma tendsto_exp_neg_mul_log_one_add {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ -Real.exp (-(r * R)) * Real.log (1 + a * R)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun R : ℝ ↦ (a / r) * ((r * R) ^ 1 * Real.exp (-(r * R)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)
    simpa using h1.const_mul (a / r)
  refine squeeze_zero_norm' ?_ hbase
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
  have h1aR : 0 < 1 + a * R := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 + a * R) :=
    Real.log_nonneg (by linarith [mul_nonneg ha.le hR])
  have hlog_le : Real.log (1 + a * R) ≤ a * R := by
    linarith [Real.log_le_sub_one_of_pos h1aR]
  have hle0 : -Real.exp (-(r * R)) * Real.log (1 + a * R) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _)) hlog_nonneg
  rw [Real.norm_eq_abs, abs_of_nonpos hle0]
  calc -(-Real.exp (-(r * R)) * Real.log (1 + a * R))
    _ = Real.exp (-(r * R)) * Real.log (1 + a * R) := by ring
    _ ≤ Real.exp (-(r * R)) * (a * R) := mul_le_mul_of_nonneg_left hlog_le (Real.exp_nonneg _)
    _ = (a / r) * ((r * R) ^ 1 * Real.exp (-(r * R))) := by
      field_simp [hr.ne']

private lemma tendsto_expIntegralE1_linear {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ Real.exp (r / a) * Real.expIntegralE1 (r * R + r / a)) atTop (𝓝 0) := by
  have harg_top : Tendsto (fun R : ℝ ↦ r * R + r / a) atTop atTop :=
    (tendsto_id.const_mul_atTop hr).atTop_add tendsto_const_nhds
  have hE1 : Tendsto (fun R : ℝ ↦ Real.expIntegralE1 (r * R + r / a)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun R : ℝ ↦ Real.exp (-(r * R + r / a)) / (r * R + r / a))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ Real.exp (-t) / t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
      exact hdiv.comp harg_top
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
    have hpos : 0 < r * R + r / a := by positivity
    rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hpos).le]
    exact Real.expIntegralE1_le_exp_neg_div hpos
  simpa using hE1.const_mul (Real.exp (r / a))

private lemma integral_expMeasure_log_one_add_mul {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫ x : ℝ, Real.log (1 + a * x) ∂(ProbabilityTheory.expMeasure r) =
      -Real.cauchyExpIntegral (-r / a) * Real.exp (r / a) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  have hint := integrableOn_exp_neg_mul_log_one_add hr ha
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hlim2 : Tendsto
      (fun R : ℝ ↦ -Real.exp (-(r * R)) * Real.log (1 + a * R) +
        Real.exp (r / a) * Real.expIntegralE1 (r / a) -
        Real.exp (r / a) * Real.expIntegralE1 (r * R + r / a))
      atTop (𝓝 (Real.exp (r / a) * Real.expIntegralE1 (r / a))) := by
    have h := ((tendsto_exp_neg_mul_log_one_add hr ha).add
      (tendsto_const_nhds (x := Real.exp (r / a) * Real.expIntegralE1 (r / a)))).sub
      (tendsto_expIntegralE1_linear hr ha)
    simpa using h
  have hlim2' : Tendsto
      (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, r * Real.exp (-(r * x)) * Real.log (1 + a * x))
      atTop (𝓝 (Real.exp (r / a) * Real.expIntegralE1 (r / a))) := by
    refine hlim2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (intervalIntegral_exp_neg_mul_log_one_add hr ha hR).symm
  have heq := tendsto_nhds_unique hlim1 hlim2'
  have hrefl : Real.cauchyExpIntegral (-r / a) = -Real.expIntegralE1 (r / a) := by
    rw [show (-r / a : ℝ) = -(r / a) by ring]
    exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (div_pos hr ha)
  rw [heq, hrefl]
  ring

private lemma instCapOma_eq_mul_log (a x : ℝ) :
    (1 / 6 : ℝ) * Real.logb 2 (1 + a * x) = ((1 / 6 : ℝ) / Real.log 2) * Real.log (1 + a * x) := by
  simp only [Real.logb]
  ring

private lemma expectedCapOmaPhys_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {lam a : ℝ}
    (hlaw : ProbabilityTheory.HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (ProbabilityTheory.expMeasure lam⁻¹) P)
    (hlam : 0 < lam) (ha : 0 < a) :
    ∫ ω, (1 / 6 : ℝ) * Real.logb 2 (1 + a * ‖X ω‖ ^ 2) ∂P =
      (-Real.cauchyExpIntegral (-1 / (lam * a)) * Real.exp (1 / (lam * a))) /
        (6 * Real.log 2) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + a * x))
      (P.map (fun ω ↦ ‖X ω‖ ^ 2)) :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  simp_rw [instCapOma_eq_mul_log]
  rw [integral_const_mul,
    ← MeasureTheory.integral_map (f := fun x : ℝ ↦ Real.log (1 + a * x)) hlaw.aemeasurable hmeas,
    hlaw.map_eq, integral_expMeasure_log_one_add_mul (inv_pos.mpr hlam) ha]
  have harg : lam⁻¹ / a = 1 / (lam * a) := by
    field_simp [hlam.ne', ha.ne']
  have hnarg : -lam⁻¹ / a = -1 / (lam * a) := by
    field_simp [hlam.ne', ha.ne']
  rw [harg, hnarg]
  ring

private lemma integrable_instCapOmaPhys_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {lam a : ℝ}
    (hlaw : ProbabilityTheory.HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (ProbabilityTheory.expMeasure lam⁻¹) P)
    (hlam : 0 < lam) (ha : 0 < a) :
    Integrable (fun ω ↦ (1 / 6 : ℝ) * Real.logb 2 (1 + a * ‖X ω‖ ^ 2)) P := by
  simp_rw [instCapOma_eq_mul_log]
  refine Integrable.const_mul ?_ _
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + a * x))
      (P.map (fun ω ↦ ‖X ω‖ ^ 2)) :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  change Integrable ((fun x : ℝ ↦ Real.log (1 + a * x)) ∘ fun ω ↦ ‖X ω‖ ^ 2) P
  rw [← integrable_map_measure hmeas hlaw.aemeasurable, hlaw.map_eq,
    TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi (inv_pos.mpr hlam)]
  simpa [smul_eq_mul] using integrableOn_exp_neg_mul_log_one_add (inv_pos.mpr hlam) ha

/-- Integrability of the physically normalized OMA-IHS instantaneous capacity for symbol $x_1$. -/
theorem integrable_instCapX1OmaPhys {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun ω ↦ instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω))) P := by
  simp only [instCapX1Oma_apply, sinrX1OmaPhys_apply]
  exact integrable_instCapOmaPhys_aux hch.hS2_law hch.«λS2_pos» hρ

/-- Integrability of the physically normalized OMA-IHS instantaneous capacity for symbol $x_2$. -/
theorem integrable_instCapX2OmaPhys {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {δ ρ : ℝ} (hδ : δ < 1) (hρ : 0 < ρ) :
    Integrable (fun ω ↦ instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω))) P := by
  simp only [instCapX2Oma_apply, sinrX2OmaPhys_apply]
  exact integrable_instCapOmaPhys_aux hch.hS1_law («λS1_pos» (P := P))
    (mul_pos (sub_pos.mpr hδ) hρ)

/-- Integrability of the physically normalized OMA-IHS instantaneous capacity for symbol $x_4$. -/
theorem integrable_instCapX4OmaPhys {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun ω ↦ instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω))) P := by
  simp only [instCapX4Oma_apply, sinrX4OmaPhys_apply]
  exact integrable_instCapOmaPhys_aux hch.hS1_law («λS1_pos» (P := P)) hρ

/-- Closed-form ergodic capacity of symbol $x_1$ in the physically normalized 6-slot OMA-IHS
protocol over a Rayleigh relay channel. -/
theorem expectedCapX1OmaPhys_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ω, instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω)) ∂P =
      ergodicCapX1OmaPhys ch.«λS2» ρ := by
  simp only [instCapX1Oma_apply, sinrX1OmaPhys_apply, ergodicCapX1OmaPhys_apply]
  exact expectedCapOmaPhys_aux hch.hS2_law hch.«λS2_pos» hρ

/-- Closed-form ergodic capacity of symbol $x_2$ in the physically normalized 6-slot OMA-IHS
protocol over a Rayleigh relay channel. -/
theorem expectedCapX2OmaPhys_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {δ ρ : ℝ} (hδ : δ < 1) (hρ : 0 < ρ) :
    ∫ ω, instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) ∂P =
      ergodicCapX2OmaPhys δ ch.«λS1» ρ := by
  simp only [instCapX2Oma_apply, sinrX2OmaPhys_apply, ergodicCapX2OmaPhys_apply]
  rw [expectedCapOmaPhys_aux hch.hS1_law («λS1_pos» (P := P)) (mul_pos (sub_pos.mpr hδ) hρ),
    show ch.«λS1» * ((1 - δ) * ρ) = (1 - δ) * ch.«λS1» * ρ by ring]

/-- Closed-form ergodic capacity of symbol $x_4$ in the physically normalized 6-slot OMA-IHS
protocol over a Rayleigh relay channel. -/
theorem expectedCapX4OmaPhys_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ω, instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω)) ∂P =
      ergodicCapX4OmaPhys ch.«λS1» ρ := by
  simp only [instCapX4Oma_apply, sinrX4OmaPhys_apply, ergodicCapX4OmaPhys_apply]
  exact expectedCapOmaPhys_aux hch.hS1_law («λS1_pos» (P := P)) hρ

/-- Closed-form ergodic capacity $C_1^{\mathrm{OMA,phys}} = C_{x_2}^{\mathrm{OMA,phys}} +
C_{x_4}^{\mathrm{OMA,phys}}$ of user $UE_1$ in the physically normalized 6-slot OMA-IHS
protocol. -/
noncomputable def ergodicCap1OmaPhys (δ «λS1» ρ : ℝ) : ℝ :=
  ergodicCapX2OmaPhys δ «λS1» ρ + ergodicCapX4OmaPhys «λS1» ρ

/-- Definitional equation for `ergodicCap1OmaPhys`. -/
theorem ergodicCap1OmaPhys_def (δ «λS1» ρ : ℝ) :
    ergodicCap1OmaPhys δ «λS1» ρ =
      ergodicCapX2OmaPhys δ «λS1» ρ + ergodicCapX4OmaPhys «λS1» ρ := rfl

/-- Simplification rule for `ergodicCap1OmaPhys`. -/
@[simp, grind =]
theorem ergodicCap1OmaPhys_apply (δ «λS1» ρ : ℝ) :
    ergodicCap1OmaPhys δ «λS1» ρ =
      ergodicCapX2OmaPhys δ «λS1» ρ + ergodicCapX4OmaPhys «λS1» ρ := rfl

/-- Expected total capacity of user $UE_1$ in the physically normalized 6-slot OMA-IHS protocol
equals `ergodicCap1OmaPhys`. -/
theorem expectedCap1OmaPhys_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {δ ρ : ℝ} (hδ : δ < 1) (hρ : 0 < ρ) :
    ∫ ω, instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) +
        instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω)) ∂P =
      ergodicCap1OmaPhys δ ch.«λS1» ρ := by
  rw [integral_add (integrable_instCapX2OmaPhys hδ hρ) (integrable_instCapX4OmaPhys hρ),
    expectedCapX2OmaPhys_eq hδ hρ, expectedCapX4OmaPhys_eq hρ, ergodicCap1OmaPhys_apply]

/-! ### Section 2.5 Discrepancy Theorems -/

/-- When $P \neq 1$, $\rho > 0$, and $h_{S,2} \neq 0$, the printed OMA-IHS SNR `sinrX1OmaPaper`
differs from the physically normalized SNR `sinrX1OmaPhys` by the extra factor $P$. -/
theorem sinrX1OmaPaper_ne_phys {ρ P : ℝ} {hS2 : ℂ}
    (hP : P ≠ 1) (hρ : 0 < ρ) (hh : hS2 ≠ 0) :
    sinrX1OmaPaper ρ P hS2 ≠ sinrX1OmaPhys ρ hS2 := by
  simp only [sinrX1OmaPaper_apply, sinrX1OmaPhys_apply]
  intro heq
  have hhsq : 0 < ‖hS2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hpos : ρ * ‖hS2‖ ^ 2 ≠ 0 := (mul_pos hρ hhsq).ne'
  apply hP
  exact mul_left_cancel₀ hpos (by simpa [mul_one] using heq)

/-- When $|h_{S,1}| \neq |h_{1,2}|$, $\rho > 0$, and $P > 0$, the two conflicting printed
formulas `sinrX4OmaPaperS1` and `sinrX4OmaPaper12` for $\gamma_{x_4}^{\mathrm{OMA}}$ are
unequal. -/
theorem sinrX4OmaPaperS1_ne_12 {ρ P : ℝ} {hS1 h12 : ℂ}
    (hh : ‖hS1‖ ≠ ‖h12‖) (hρ : 0 < ρ) (hP : 0 < P) :
    sinrX4OmaPaperS1 ρ P hS1 ≠ sinrX4OmaPaper12 ρ P h12 := by
  simp only [sinrX4OmaPaperS1_apply, sinrX4OmaPaper12_apply]
  intro heq
  have hsq : ‖hS1‖ ^ 2 = ‖h12‖ ^ 2 := by
    have h1 : ρ * ‖hS1‖ ^ 2 = ρ * ‖h12‖ ^ 2 := mul_right_cancel₀ hP.ne' heq
    exact mul_left_cancel₀ hρ.ne' h1
  exact hh (sq_eq_sq₀ (norm_nonneg hS1) (norm_nonneg h12) |>.mp hsq)

/-- When $\theta \in (0, 1)$, $\theta \neq 1 / 7$, $\eta > 0$, $\rho > 0$, and $h_{S,1} \neq 0$,
the printed OMA-IHS relay power `relayPowerOmaPaper` differs from the physically consistent 6-slot
relay power `relayPowerOmaPhys`. -/
theorem relayPowerOmaPaper_ne_phys {η ρ θ δ : ℝ} {hS1 : ℂ}
    (hθ : θ ∈ Set.Ioo 0 1) (hθne : θ ≠ 1 / 7)
    (hη : 0 < η) (hρ : 0 < ρ) (hh : hS1 ≠ 0) :
    relayPowerOmaPaper η ρ θ δ hS1 ≠ relayPowerOmaPhys η ρ δ hS1 := by
  simp only [relayPowerOmaPaper_apply, relayPowerOmaPhys_apply]
  intro heq
  have hhsq : 0 < ‖hS1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hpre : η * ρ * ‖hS1‖ ^ 2 ≠ 0 := (by positivity : 0 < η * ρ * ‖hS1‖ ^ 2).ne'
  have h1 : 6 * θ / (1 - θ) + δ = 1 + δ := mul_left_cancel₀ hpre heq
  have h2 : 6 * θ / (1 - θ) = 1 := add_right_cancel h1
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
  rw [div_eq_one_iff_eq h1θ] at h2
  exact hθne (by linarith)

end Papers.arxiv_2106_10799
