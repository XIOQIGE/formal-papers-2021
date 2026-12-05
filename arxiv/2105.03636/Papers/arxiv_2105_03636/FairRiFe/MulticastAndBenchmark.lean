module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2105_03636.FairRiFe.RankOneExtraction

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Multicast Rate and Concrete 3D UAV-RIS Simulation Geometry

This module formalizes under standard Lean axioms the worst-case multicast rate performance metric
and the concrete intended-domain simulation geometry of Table I in `arXiv:2105.03636v1`, including
joint satisfiability of all standing physical, array, Fair-RiFe, and multicast-rate hypotheses.

## Main declarations

- `Papers.arxiv_2105_03636.multicastRate`, `Papers.arxiv_2105_03636.multicastRateFinset`,
  `Papers.arxiv_2105_03636.multicastRateFinset_eq_multicastRate`,
  `Papers.arxiv_2105_03636.multicastRate_nonneg`,
  `Papers.arxiv_2105_03636.multicastRate_le_of_mem`,
  `Papers.arxiv_2105_03636.multicastRate_le_multicastRate_of_sInf_le`,
  `Papers.arxiv_2105_03636.multicastRate_lt_multicastRate_of_sInf_lt`,
  `Papers.arxiv_2105_03636.multicastRate_anti_set`: continuous-area and finite-sample worst-case
  multicast rates, equivalence on finite sets, nonnegativity, upper bound by individual user rates,
  monotonicity in worst-case SNR, and domain antitonicity.
- `Papers.arxiv_2105_03636.tableOneM`, `Papers.arxiv_2105_03636.tableOneN`,
  `Papers.arxiv_2105_03636.tableOneQ`, `Papers.arxiv_2105_03636.tableOneCBar`,
  `Papers.arxiv_2105_03636.tableOneABS`, `Papers.arxiv_2105_03636.tableOneMRT`,
  `Papers.arxiv_2105_03636.tableOneFairRiFe`,
  `Papers.arxiv_2105_03636.tableOneExtractedVec`,
  `Papers.arxiv_2105_03636.tableOne_joint_satisfiability`: concrete 16-antenna BS, $10 \times 10$
  half-wavelength planar RIS, 30 GHz air-to-ground configuration witnessing joint satisfiability of
  all standing physical, semidefinite, passive RIS, and multicast-rate hypotheses.

## Source correspondence

- Section VI & Table I (``, ``): default 3D air-to-ground
  simulation geometry (`tableOneQ`, `tableOneCBar`, `tableOne_joint_satisfiability`).
- Section VI.A (`\eqref{eq:multicast_rate}`): worst-case multicast rate metric (`multicastRate`,
  `multicastRateFinset`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open Matrix
open scoped Real NNReal ComplexOrder

/-! ### 1. Worst-case multicast rate performance metric -/

section MulticastRate

/-- Worst-case multicast rate
$R_{\mathrm{mult}} = \log_2\big(1 + \inf_{\boldsymbol{w} \in \mathcal{A}}
\mathrm{SNR}(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}, \boldsymbol{\Theta},
\boldsymbol{v})\big)$ in bps/Hz over a target region $\mathcal{A} \subseteq \mathbb{R}^3$. -/
def multicastRate {N M : ℕ} (β₀ lam θR φR σnSq : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3))) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : ℝ :=
  Real.logb 2 (1 + sInf ((fun w ↦
    snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
      (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) '' A))

/-- Unfolding identity for `multicastRate`. -/
theorem multicastRate_def {N M : ℕ} (β₀ lam θR φR σnSq : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3))) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ v =
      Real.logb 2 (1 + sInf ((fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) '' A)) := by
  rfl

/-- Finite-sample multicast rate over a nonempty finite set of user or sample locations
$\overline{\mathcal{A}} \subseteq \mathbb{R}^3$, defined via the exact finite minimum
`Finset.inf'`. -/
def multicastRateFinset {N M : ℕ} (β₀ lam θR φR σnSq : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : ℝ :=
  Real.logb 2 (1 + A_bar.inf' hA (fun w ↦
    snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
      (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq))

/-- Unfolding identity for `multicastRateFinset`. -/
theorem multicastRateFinset_def {N M : ℕ} (β₀ lam θR φR σnSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) :
    multicastRateFinset β₀ lam θR φR σnSq q A_bar hA θT φT r cBar aBS Θ v =
      Real.logb 2 (1 + A_bar.inf' hA (fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq)) := by
  rfl

/-- On any nonempty finite target set $\overline{\mathcal{A}}$, `multicastRateFinset` agrees
identically with `multicastRate` evaluated on the coerced set
$(\overline{\mathcal{A}} : \mathrm{Set}\,\mathbb{R}^3)$. -/
theorem multicastRateFinset_eq_multicastRate {N M : ℕ} (β₀ lam θR φR σnSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) :
    multicastRateFinset β₀ lam θR φR σnSq q A_bar hA θT φT r cBar aBS Θ v =
      multicastRate β₀ lam θR φR σnSq q (A_bar : Set (EuclideanSpace ℝ (Fin 3)))
        θT φT r cBar aBS Θ v := by
  rw [multicastRateFinset_def, multicastRate_def, Finset.inf'_eq_csInf_image]

/-- For nonnegative noise variance $\sigma_n^2 \ge 0$, the set of target SNR values over any region
`A` is bounded below by $0$. -/
theorem bddBelow_image_snr {N M : ℕ} (β₀ lam θR φR : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    BddBelow ((fun w ↦
      snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact snr_nonneg _ _ _ _ hσ

/-- Over any nonempty target region `A` with nonnegative noise variance $\sigma_n^2 \ge 0$, the
worst-case SNR infimum is nonnegative. -/
theorem sInf_image_snr_nonneg {N M : ℕ} (β₀ lam θR φR : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    0 ≤ sInf ((fun w ↦
      snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) '' A) := by
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨w, _, rfl⟩
  exact snr_nonneg _ _ _ _ hσ

/-- Nonnegativity $R_{\mathrm{mult}} \ge 0$ of the multicast rate over any nonempty target region
`A` when $\sigma_n^2 \ge 0$. -/
theorem multicastRate_nonneg {N M : ℕ} (β₀ lam θR φR : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    0 ≤ multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ v := by
  rw [multicastRate_def]
  have hinf := sInf_image_snr_nonneg β₀ lam θR φR hσ q hA θT φT r cBar aBS Θ v
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- The multicast rate over `A` never exceeds the individual Shannon rate of any user
$\boldsymbol{w} \in \mathcal{A}$. -/
theorem multicastRate_le_of_mem {N M : ℕ} (β₀ lam θR φR : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) {A : Set (EuclideanSpace ℝ (Fin 3))}
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ A)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ v ≤
      Real.logb 2 (1 + snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) := by
  rw [multicastRate_def]
  have hinf_nonneg : 0 ≤ sInf ((fun u ↦
      snr (channelRISTarget β₀ q u (aT lam (θT u) (φT u) r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) '' A) :=
    sInf_image_snr_nonneg β₀ lam θR φR hσ q ⟨w, hw⟩ θT φT r cBar aBS Θ v
  have hinf_le := csInf_le
    (bddBelow_image_snr β₀ lam θR φR hσ q A θT φT r cBar aBS Θ v)
    (Set.mem_image_of_mem _ hw)
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Monotonicity of `multicastRate` with respect to the worst-case SNR over `A`. -/
theorem multicastRate_le_multicastRate_of_sInf_le {N M : ℕ} (β₀ lam θR φR : ℝ)
    {σnSq : ℝ} (hσ : 0 ≤ σnSq) (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ) (v₁ v₂ : Fin M → ℂ)
    (hle :
      sInf ((fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ₁
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v₁ σnSq) '' A) ≤
      sInf ((fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ₂
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v₂ σnSq) '' A)) :
    multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ₁ v₁ ≤
      multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ₂ v₂ := by
  rw [multicastRate_def, multicastRate_def]
  have hinf₁ := sInf_image_snr_nonneg β₀ lam θR φR hσ q hA θT φT r cBar aBS Θ₁ v₁
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Strict monotonicity of `multicastRate` with respect to the worst-case SNR over `A`: strictly
increasing the minimum SNR strictly increases the multicast rate. -/
theorem multicastRate_lt_multicastRate_of_sInf_lt {N M : ℕ} (β₀ lam θR φR : ℝ)
    {σnSq : ℝ} (hσ : 0 ≤ σnSq) (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ) (v₁ v₂ : Fin M → ℂ)
    (hlt :
      sInf ((fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ₁
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v₁ σnSq) '' A) <
      sInf ((fun w ↦
        snr (channelRISTarget β₀ q w (aT lam (θT w) (φT w) r cBar)) Θ₂
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v₂ σnSq) '' A)) :
    multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ₁ v₁ <
      multicastRate β₀ lam θR φR σnSq q A θT φT r cBar aBS Θ₂ v₂ := by
  rw [multicastRate_def, multicastRate_def]
  have hinf₁ := sInf_image_snr_nonneg β₀ lam θR φR hσ q hA θT φT r cBar aBS Θ₁ v₁
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

/-- Domain antitonicity: enlarging a nonempty target coverage region `A₁ ⊆ A₂` does not increase
the worst-case multicast rate. -/
theorem multicastRate_anti_set {N M : ℕ} (β₀ lam θR φR : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hA₁ : A₁.Nonempty) (hsub : A₁ ⊆ A₂)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    multicastRate β₀ lam θR φR σnSq q A₂ θT φT r cBar aBS Θ v ≤
      multicastRate β₀ lam θR φR σnSq q A₁ θT φT r cBar aBS Θ v := by
  rw [multicastRate_def, multicastRate_def]
  have hA₂ : A₂.Nonempty := hA₁.mono hsub
  have hinf₂ := sInf_image_snr_nonneg β₀ lam θR φR hσ q hA₂ θT φT r cBar aBS Θ v
  have hcs := csInf_le_csInf
    (bddBelow_image_snr β₀ lam θR φR hσ q A₂ θT φT r cBar aBS Θ v)
    (hA₁.image _) (Set.image_mono hsub)
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

end MulticastRate

/-! ### 2. Concrete intended-domain 3D UAV-RIS simulation geometry and joint satisfiability -/

section TableOneBenchmark

/-- Default number of BS antenna elements $M = 16$. -/
abbrev tableOneM : ℕ := 16

/-- Default number of RIS elements $N = 100$ arranged on a $10 \times 10$ planar surface. -/
abbrev tableOneN : ℕ := 100

/-- Carrier wavelength $\lambda = 0.01\text{ m}$ corresponding to $f = 30\text{ GHz}$. -/
def tableOneLam : ℝ := 1 / 100

/-- Unfolding identity for `tableOneLam`. -/
theorem tableOneLam_def : tableOneLam = 1 / 100 := by rfl

/-- Planar RIS inter-element spacing $d = \lambda / 2 = 0.005\text{ m}$. -/
def tableOneSpacing : ℝ := tableOneLam / 2

/-- Unfolding identity for `tableOneSpacing`. -/
theorem tableOneSpacing_def : tableOneSpacing = tableOneLam / 2 := by rfl

/-- Drone hovering altitude $h_d = 50\text{ m}$. -/
def tableOneAltitude : ℝ := 50

/-- Unfolding identity for `tableOneAltitude`. -/
theorem tableOneAltitude_def : tableOneAltitude = 50 := by rfl

/-- Absolute 3D BS coordinates $\boldsymbol{b} = [0, 0, 10]^{\mathrm{T}}\text{ m}$. -/
def tableOneBS : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 10]

/-- Unfolding identity for `tableOneBS`. -/
theorem tableOneBS_def : tableOneBS = WithLp.toLp 2 ![0, 0, 10] := by rfl

/-- Absolute 3D drone coordinates $[25, 25, 50]^{\mathrm{T}}\text{ m}$. -/
def tableOneDroneAbs : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![25, 25, tableOneAltitude]

/-- Unfolding identity for `tableOneDroneAbs`. -/
theorem tableOneDroneAbs_def :
    tableOneDroneAbs = WithLp.toLp 2 ![25, 25, tableOneAltitude] := by rfl

/-- Relative UAV-RIS center position $\boldsymbol{q} = [25, 25, 40]^{\mathrm{T}}\text{ m}$ in the
BS-centered coordinate frame. -/
def tableOneQ : EuclideanSpace ℝ (Fin 3) :=
  tableOneDroneAbs - tableOneBS

/-- Unfolding identity for `tableOneQ`. -/
theorem tableOneQ_def : tableOneQ = tableOneDroneAbs - tableOneBS := by rfl

/-- Absolute target-area center $[50, 20, 0]^{\mathrm{T}}\text{ m}$ on the ground plane. -/
def tableOneTargetCenterAbs : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![50, 20, 0]

/-- Unfolding identity for `tableOneTargetCenterAbs`. -/
theorem tableOneTargetCenterAbs_def :
    tableOneTargetCenterAbs = WithLp.toLp 2 ![50, 20, 0] := by rfl

/-- Target-area center $[50, 20, -10]^{\mathrm{T}}\text{ m}$ in the BS-centered coordinate frame. -/
def tableOneTargetCenter : EuclideanSpace ℝ (Fin 3) :=
  tableOneTargetCenterAbs - tableOneBS

/-- Unfolding identity for `tableOneTargetCenter`. -/
theorem tableOneTargetCenter_def :
    tableOneTargetCenter = tableOneTargetCenterAbs - tableOneBS := by rfl

/-- BS transmit power $P = 10^{24 / 10}\text{ mW}$ corresponding to $24\text{ dBm}$. -/
def tableOnePower : ℝ := (10 : ℝ) ^ ((24 : ℝ) / 10)

/-- Unfolding identity for `tableOnePower`. -/
theorem tableOnePower_def : tableOnePower = (10 : ℝ) ^ ((24 : ℝ) / 10) := by rfl

/-- Receiver noise variance $\sigma_n^2 = 10^{-8}\text{ mW}$ corresponding to $-80\text{ dBm}$. -/
def tableOneNoiseVar : ℝ := (10 : ℝ) ^ (-8 : ℤ)

/-- Unfolding identity for `tableOneNoiseVar`. -/
theorem tableOneNoiseVar_def : tableOneNoiseVar = (10 : ℝ) ^ (-8 : ℤ) := by rfl

/-- Reference channel power gain $\beta_0 = 10^{-3}$ at $1\text{ m}$ ($-30\text{ dB}$). -/
def tableOneBeta0 : ℝ := 1 / 1000

/-- Unfolding identity for `tableOneBeta0`. -/
theorem tableOneBeta0_def : tableOneBeta0 = 1 / 1000 := by rfl

/-- Three-axis Gaussian orientation perturbation variance vector with standard deviation
$\sigma = 20^\circ = \pi / 9\text{ rad}$ along roll, pitch, and yaw. -/
def tableOneSigmaSq : Fin 3 → ℝ≥0 :=
  fun _ ↦ ⟨(Real.pi / 9) ^ 2, sq_nonneg _⟩

/-- Unfolding identity for `tableOneSigmaSq`. -/
theorem tableOneSigmaSq_def :
    tableOneSigmaSq = fun _ ↦ ⟨(Real.pi / 9) ^ 2, sq_nonneg _⟩ := by rfl

/-- Planar $10 \times 10$ half-wavelength RIS element coordinate grid
$\overline{\boldsymbol{c}}^{(\Omega)} \in (\mathbb{R}^2)^{100}$ mapping index $i \in \{0, \ldots,
99\}$ to $((i / 10) \cdot \frac{\lambda}{2}, (i \bmod 10) \cdot \frac{\lambda}{2})$. -/
def tableOneCBar : Fin tableOneN → Fin 2 → ℝ :=
  fun idx ↦ ![(idx.val / 10 : ℕ) * tableOneSpacing, (idx.val % 10 : ℕ) * tableOneSpacing]

/-- Unfolding identity for `tableOneCBar`. -/
theorem tableOneCBar_def :
    tableOneCBar =
      fun idx ↦ ![(idx.val / 10 : ℕ) * tableOneSpacing, (idx.val % 10 : ℕ) * tableOneSpacing] :=
  by rfl

/-- Unit-modulus 16-antenna uniform linear BS steering vector along the BS-to-RIS elevation
angle. -/
def tableOneABS : Fin tableOneM → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * ((Real.pi * (m.val : ℝ) *
    (tableOneQ 2 / ‖tableOneQ‖) : ℝ) : ℂ))

/-- Unfolding identity for `tableOneABS`. -/
theorem tableOneABS_def :
    tableOneABS =
      fun m ↦ Complex.exp (-Complex.I * ((Real.pi * (m.val : ℝ) *
        (tableOneQ 2 / ‖tableOneQ‖) : ℝ) : ℂ)) := by rfl

/-- Maximum-ratio transmission (MRT) BS precoder $\boldsymbol{v} = \sqrt{P / M}\,
\boldsymbol{a}_{BS}$ saturating the transmit power budget $P$. -/
def tableOneMRT : Fin tableOneM → ℂ :=
  fun m ↦ (Real.sqrt (tableOnePower / tableOneM) : ℂ) * tableOneABS m

/-- Unfolding identity for `tableOneMRT`. -/
theorem tableOneMRT_def :
    tableOneMRT =
      fun m ↦ (Real.sqrt (tableOnePower / tableOneM) : ℂ) * tableOneABS m := by rfl

/-- Four distinct ground sample points inside the circular target disk of radius $20\text{ m}$
around `tableOneTargetCenter`. -/
def tableOneWSample : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![tableOneTargetCenter,
    tableOneTargetCenter + WithLp.toLp 2 ![10, 0, 0],
    tableOneTargetCenter + WithLp.toLp 2 ![0, 10, 0],
    tableOneTargetCenter + WithLp.toLp 2 ![-10, 0, 0]]

/-- Unfolding identity for `tableOneWSample`. -/
theorem tableOneWSample_def :
    tableOneWSample =
      ![tableOneTargetCenter,
        tableOneTargetCenter + WithLp.toLp 2 ![10, 0, 0],
        tableOneTargetCenter + WithLp.toLp 2 ![0, 10, 0],
        tableOneTargetCenter + WithLp.toLp 2 ![-10, 0, 0]] := by rfl

/-- Ground circular target region of radius $20\text{ m}$ centered at `tableOneTargetCenter` in the
horizontal plane $z = -10\text{ m}$. -/
def tableOneTargetArea : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 2 = tableOneTargetCenter 2 ∧ ‖w - tableOneTargetCenter‖ ≤ 20}

/-- Unfolding identity for `tableOneTargetArea`. -/
theorem tableOneTargetArea_def :
    tableOneTargetArea =
      {w | w 2 = tableOneTargetCenter 2 ∧ ‖w - tableOneTargetCenter‖ ≤ 20} := by rfl

/-- BS-to-RIS spherical elevation angle $\theta_R = \arcsin(q_z / \|\boldsymbol{q}\|)$. -/
def tableOneThetaR : ℝ :=
  Real.arcsin (tableOneQ 2 / ‖tableOneQ‖)

/-- Unfolding identity for `tableOneThetaR`. -/
theorem tableOneThetaR_def :
    tableOneThetaR = Real.arcsin (tableOneQ 2 / ‖tableOneQ‖) := by rfl

/-- BS-to-RIS spherical azimuth angle $\phi_R = \arg(q_x + j q_y)$. -/
def tableOnePhiR : ℝ :=
  Complex.arg ((tableOneQ 0 : ℂ) + (tableOneQ 1 : ℂ) * Complex.I)

/-- Unfolding identity for `tableOnePhiR`. -/
theorem tableOnePhiR_def :
    tableOnePhiR = Complex.arg ((tableOneQ 0 : ℂ) + (tableOneQ 1 : ℂ) * Complex.I) := by rfl

/-- RIS-to-target elevation angle map $\theta_T(\boldsymbol{w})$ for ground points
$\boldsymbol{w}$. -/
def tableOneThetaT (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin ((w 2 - tableOneQ 2) / ‖w - tableOneQ‖)

/-- Unfolding identity for `tableOneThetaT`. -/
theorem tableOneThetaT_def (w : EuclideanSpace ℝ (Fin 3)) :
    tableOneThetaT w = Real.arcsin ((w 2 - tableOneQ 2) / ‖w - tableOneQ‖) := by rfl

/-- RIS-to-target azimuth angle map $\phi_T(\boldsymbol{w})$ for ground points $\boldsymbol{w}$. -/
def tableOnePhiT (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg (((w 0 - tableOneQ 0 : ℝ) : ℂ) + ((w 1 - tableOneQ 1 : ℝ) : ℂ) * Complex.I)

/-- Unfolding identity for `tableOnePhiT`. -/
theorem tableOnePhiT_def (w : EuclideanSpace ℝ (Fin 3)) :
    tableOnePhiT w =
      Complex.arg (((w 0 - tableOneQ 0 : ℝ) : ℂ) + ((w 1 - tableOneQ 1 : ℝ) : ℂ) * Complex.I) :=
  by rfl

/-- Closed-form $100 \times 100$ Fair-RiFe matrix for the concrete benchmark configuration. -/
def tableOneFairRiFe : Matrix (Fin tableOneN) (Fin tableOneN) ℂ :=
  fairRiFeMatrix tableOneLam tableOneThetaR tableOnePhiR tableOneQ tableOneWSample
    (fun i ↦ tableOneThetaT (tableOneWSample i))
    (fun i ↦ tableOnePhiT (tableOneWSample i))
    tableOneSigmaSq tableOneCBar

/-- Unfolding identity for `tableOneFairRiFe`. -/
theorem tableOneFairRiFe_def :
    tableOneFairRiFe =
      fairRiFeMatrix tableOneLam tableOneThetaR tableOnePhiR tableOneQ tableOneWSample
        (fun i ↦ tableOneThetaT (tableOneWSample i))
        (fun i ↦ tableOnePhiT (tableOneWSample i))
        tableOneSigmaSq tableOneCBar := by rfl

/-- Passive RIS reflection vector extracted via principal-eigenvector projection from
`tableOneFairRiFe`. -/
def tableOneExtractedVec : Fin tableOneN → ℂ :=
  principalEigenRISVec (isHermitian_fairRiFeMatrix tableOneLam tableOneThetaR tableOnePhiR
    tableOneQ tableOneWSample (fun i ↦ tableOneThetaT (tableOneWSample i))
    (fun i ↦ tableOnePhiT (tableOneWSample i)) tableOneSigmaSq tableOneCBar)

/-- Unfolding identity for `tableOneExtractedVec`. -/
theorem tableOneExtractedVec_def :
    tableOneExtractedVec =
      principalEigenRISVec (isHermitian_fairRiFeMatrix tableOneLam tableOneThetaR tableOnePhiR
        tableOneQ tableOneWSample (fun i ↦ tableOneThetaT (tableOneWSample i))
        (fun i ↦ tableOnePhiT (tableOneWSample i)) tableOneSigmaSq tableOneCBar) := by rfl

/-- Distinct RIS element indices occupy distinct physical 2D coordinates in the $10 \times 10$
half-wavelength planar grid `tableOneCBar`. -/
theorem tableOneCBar_injective : Function.Injective tableOneCBar := by
  intro i j hij
  have hsp : tableOneSpacing ≠ 0 := by
    norm_num [tableOneSpacing, tableOneLam]
  have hx := congr_fun hij 0
  have hy := congr_fun hij 1
  simp only [tableOneCBar, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hdiv_real : ((i.val / 10 : ℕ) : ℝ) = ((j.val / 10 : ℕ) : ℝ) := mul_right_cancel₀ hsp hx
  have hmod_real : ((i.val % 10 : ℕ) : ℝ) = ((j.val % 10 : ℕ) : ℝ) := mul_right_cancel₀ hsp hy
  have hdiv : i.val / 10 = j.val / 10 := Nat.cast_injective hdiv_real
  have hmod : i.val % 10 = j.val % 10 := Nat.cast_injective hmod_real
  ext
  omega

/-- The relative UAV position `tableOneQ` is nonzero (`q_z = 40`). -/
theorem tableOneQ_ne_zero : tableOneQ ≠ 0 := by
  intro h
  have hz : tableOneQ 2 = 0 := by rw [h]; rfl
  have hz40 : tableOneQ 2 = 40 := by
    norm_num [tableOneQ, tableOneDroneAbs, tableOneBS, tableOneAltitude]
  linarith

/-- Every point in the ground target region `tableOneTargetArea` lies strictly below the hovering
UAV (`w_z = -10 ≠ 40 = q_z`), hence is distinct from `tableOneQ`. -/
theorem tableOneQ_ne_of_mem_targetArea {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ tableOneTargetArea) : tableOneQ ≠ w := by
  intro hqw
  have hqz : tableOneQ 2 = 40 := by
    norm_num [tableOneQ, tableOneDroneAbs, tableOneBS, tableOneAltitude]
  have hwz : w 2 = -10 := by
    have hc : tableOneTargetCenter 2 = -10 := by
      norm_num [tableOneTargetCenter, tableOneTargetCenterAbs, tableOneBS]
    exact hw.1.trans hc
  rw [hqw] at hqz
  linarith

/-- Every sampled point `tableOneWSample i` belongs to the radius-$20\text{ m}$ ground target
region `tableOneTargetArea`. -/
theorem tableOneWSample_mem_targetArea (i : Fin 4) :
    tableOneWSample i ∈ tableOneTargetArea := by
  fin_cases i
  · refine ⟨rfl, ?_⟩
    simp [tableOneWSample]
  · refine ⟨by simp [tableOneWSample], ?_⟩
    simp only [Fin.mk_one, tableOneWSample, Matrix.cons_val_one, Matrix.cons_val_zero,
      add_sub_cancel_left]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num
  · refine ⟨by simp [tableOneWSample], ?_⟩
    simp only [Fin.reduceFinMk, tableOneWSample, Matrix.cons_val, add_sub_cancel_left]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num
  · refine ⟨by simp [tableOneWSample], ?_⟩
    simp only [Fin.reduceFinMk, tableOneWSample, Matrix.cons_val, add_sub_cancel_left]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num

/-- Squared Euclidean norm identity $\|\boldsymbol{a}_{BS}\|^2 = 16$ for `tableOneABS`. -/
theorem sum_norm_tableOneABS_sq :
    (∑ m : Fin tableOneM, ‖tableOneABS m‖ ^ 2) = 16 := by
  have hnorm : ∀ m : Fin tableOneM, ‖tableOneABS m‖ = 1 := by
    intro m
    rw [tableOneABS]
    have harg :
        -Complex.I * ((Real.pi * (m.val : ℝ) * (tableOneQ 2 / ‖tableOneQ‖) : ℝ) : ℂ) =
          ((-(Real.pi * (m.val : ℝ) * (tableOneQ 2 / ‖tableOneQ‖)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  simp [hnorm]

/-- The MRT precoder `tableOneMRT` satisfies $\|\boldsymbol{v}\|^2 = P$ with exact equality. -/
theorem sum_norm_tableOneMRT_sq :
    (∑ m : Fin tableOneM, ‖tableOneMRT m‖ ^ 2) = tableOnePower := by
  have hP : 0 ≤ tableOnePower / (tableOneM : ℝ) := by
    rw [tableOnePower]
    positivity
  have hterm : ∀ m : Fin tableOneM,
      ‖tableOneMRT m‖ ^ 2 = (tableOnePower / (tableOneM : ℝ)) * ‖tableOneABS m‖ ^ 2 := by
    intro m
    rw [tableOneMRT, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hP]
  simp_rw [hterm, ← Finset.mul_sum, sum_norm_tableOneABS_sq]
  norm_num [tableOneM]

/-- Joint intended-domain satisfiability witness verifying simultaneously on the 16-antenna BS,
$10 \times 10$ planar RIS, 30 GHz air-to-ground geometry that all physical positivity hypotheses,
element distinctness, non-collocation conditions, BS array and MRT power identities, Fair-RiFe
simplex and semidefinite unit-diagonal constraints, passive RIS extraction, and multicast-rate
nonnegativity hold together. -/
theorem tableOne_joint_satisfiability :
    0 < tableOneM ∧
    0 < tableOneN ∧
    Function.Injective tableOneCBar ∧
    0 < tableOnePower ∧
    0 < tableOneBeta0 ∧
    0 < tableOneNoiseVar ∧
    0 < tableOneLam ∧
    (∀ k : Fin 3, 0 < tableOneSigmaSq k) ∧
    tableOneQ ≠ 0 ∧
    tableOneTargetArea.Nonempty ∧
    (∀ w ∈ tableOneTargetArea, tableOneQ ≠ w) ∧
    (∀ i : Fin 4, tableOneQ ≠ tableOneWSample i) ∧
    (∑ m : Fin tableOneM, ‖tableOneABS m‖ ^ 2) = 16 ∧
    (∑ m : Fin tableOneM, ‖tableOneMRT m‖ ^ 2) = tableOnePower ∧
    0 < fairLambdaBar tableOneQ tableOneWSample ∧
    (∀ i : Fin 4, 0 < fairWeight tableOneQ tableOneWSample i) ∧
    (∑ i : Fin 4, fairWeight tableOneQ tableOneWSample i) = 1 ∧
    tableOneFairRiFe.PosSemidef ∧
    (∀ ℓ : Fin tableOneN, tableOneFairRiFe ℓ ℓ = 1) ∧
    IsPassiveRISVec tableOneExtractedVec ∧
    IsPassiveRISMatrix (Matrix.diagonal tableOneExtractedVec) ∧
    0 ≤ multicastRate tableOneBeta0 tableOneLam tableOneThetaR tableOnePhiR tableOneNoiseVar
      tableOneQ tableOneTargetArea tableOneThetaT tableOnePhiT 0 tableOneCBar tableOneABS
      (Matrix.diagonal tableOneExtractedVec) tableOneMRT := by
  have hArea : tableOneTargetArea.Nonempty := ⟨tableOneWSample 0, tableOneWSample_mem_targetArea 0⟩
  have hSampleNe : ∀ i : Fin 4, tableOneQ ≠ tableOneWSample i :=
    fun i ↦ tableOneQ_ne_of_mem_targetArea (tableOneWSample_mem_targetArea i)
  have hexNe : ∃ i : Fin 4, tableOneQ ≠ tableOneWSample i := ⟨0, hSampleNe 0⟩
  have hNoisePos : 0 < tableOneNoiseVar := by
    rw [tableOneNoiseVar]
    positivity
  have hPassVec : IsPassiveRISVec tableOneExtractedVec :=
    isPassiveRISVec_principalEigenRISVec _
  refine ⟨by decide, by decide, tableOneCBar_injective,
    by rw [tableOnePower]; positivity,
    by norm_num [tableOneBeta0],
    hNoisePos,
    by norm_num [tableOneLam],
    fun _ ↦ by
      rw [← NNReal.coe_pos]
      change 0 < (Real.pi / 9) ^ 2
      positivity,
    tableOneQ_ne_zero,
    hArea,
    fun _ hw ↦ tableOneQ_ne_of_mem_targetArea hw,
    hSampleNe,
    sum_norm_tableOneABS_sq,
    sum_norm_tableOneMRT_sq,
    fairLambdaBar_pos hexNe,
    fun i ↦ fairWeight_pos (hSampleNe i),
    sum_fairWeight_eq_one hexNe,
    posSemidef_fairRiFeMatrix _ _ _ _ _ _ _ _ _,
    diag_fairRiFeMatrix_eq_one _ _ _ hexNe _ _ _ _,
    hPassVec,
    (isPassiveRISMatrix_diagonal_iff tableOneExtractedVec).mpr hPassVec,
    multicastRate_nonneg _ _ _ _ hNoisePos.le _ hArea _ _ _ _ _ _ _⟩

end TableOneBenchmark

end

end Papers.arxiv_2105_03636
