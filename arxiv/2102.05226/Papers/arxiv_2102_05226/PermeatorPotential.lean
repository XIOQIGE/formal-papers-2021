module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.PermeatorEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossflow Permeator Algebraic Reformulations and State Potential Bijection

Formalization under standard Lean axioms of the differential control-volume mass-balance
rearrangement, disaggregated-logarithm and partial-fraction reformulations of the crossflow
permeator equations, and the global smooth bijection of the crossflow state potential from
`(0, 1)` onto `ℝ` in Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani,
and Rakesh Agrawal, *Optimal Design of Membrane Cascades for Gaseous and Liquid Mixtures via
MINLP* (`arXiv:2102.05226v1`).

## Main declarations

- **Differential mass balance and algebraic reformulations**:
  - `Papers.«arxiv-2102.05226».hasDerivAt_flow_mul_iff`,
    `Papers.«arxiv-2102.05226».analyticalPermeator_log_disaggregation`,
    `Papers.«arxiv-2102.05226».isAnalyticalPermeator_iff_partialFrac`,
    `Papers.«arxiv-2102.05226».stageCut_zero_isAnalyticalPermeator`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.retentate_eq`,
    `Papers.«arxiv-2102.05226».IsPermeatorOverallBalance.xIn_eq_convexComb`,
    `Papers.«arxiv-2102.05226».permeate_ge_feed_of_retentate_le`.
- **Crossflow state potential bijection on `(0, 1)`**:
  - `Papers.«arxiv-2102.05226».crossflowPotential_eq_statePotential_sub`,
    `Papers.«arxiv-2102.05226».crossflowStatePotential_eq_expanded`,
    `Papers.«arxiv-2102.05226».hasDerivAt_crossflowStatePotential`,
    `Papers.«arxiv-2102.05226».deriv_crossflowStatePotential_pos`,
    `Papers.«arxiv-2102.05226».strictMonoOn_crossflowStatePotential`,
    `Papers.«arxiv-2102.05226».existsUnique_crossflowStatePotential_eq`,
    `Papers.«arxiv-2102.05226».invCrossflowStatePotential`,
    `Papers.«arxiv-2102.05226».invCrossflowStatePotential_spec`,
    `Papers.«arxiv-2102.05226».invCrossflowStatePotential_left_inv`,
    `Papers.«arxiv-2102.05226».hasDerivAt_invCrossflowStatePotential`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Differential mass-balance rearrangement (lines 229–233): `hasDerivAt_flow_mul_iff`.
- Disaggregated-logarithm, partial-fraction, and overall-balance permeator relations
  (lines 247–262, 331, 697–706, 748, and 1058): `analyticalPermeator_log_disaggregation`,
  `isAnalyticalPermeator_iff_partialFrac`, `stageCut_zero_isAnalyticalPermeator`,
  `IsAnalyticalPermeator.retentate_eq`, `IsPermeatorOverallBalance.xIn_eq_convexComb`,
  `permeate_ge_feed_of_retentate_le`.
- Analytical separation-of-variables state potential and its global inverse on `(0, 1)`
  (lines 245–257 and 1230–1244): `crossflowPotential_eq_statePotential_sub`,
  `crossflowStatePotential_eq_expanded`, `hasDerivAt_crossflowStatePotential`,
  `deriv_crossflowStatePotential_pos`, `strictMonoOn_crossflowStatePotential`,
  `existsUnique_crossflowStatePotential_eq`, `invCrossflowStatePotential`,
  `invCrossflowStatePotential_spec`, `invCrossflowStatePotential_left_inv`,
  `hasDerivAt_invCrossflowStatePotential`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Differential mass balance and algebraic reformulations -/

section AlgebraicReformulations

/-- Equivalence between the differential control-volume component-$A$ mass balance
$\frac{d(f x)}{df} = y(f)$ and the rearranged retentate ODE $\frac{dx}{df} = (y(f) - x(f)) / f$
at any nonzero flowrate $f \neq 0$. -/
theorem hasDerivAt_flow_mul_iff {x y : ℝ → ℝ} {f : ℝ} (hf : f ≠ 0) :
    HasDerivAt (fun t ↦ t * x t) (y f) f ↔ HasDerivAt x ((y f - x f) / f) f := by
  constructor
  · intro hfx
    have hdiv := hfx.div (hasDerivAt_id f) hf
    have heq : (fun t ↦ t * x t / t) =ᶠ[nhds f] x := by
      filter_upwards [isOpen_ne.mem_nhds hf] with t ht
      exact mul_div_cancel_left₀ (x t) ht
    have hval : (y f * f - f * x f * 1) / f ^ 2 = (y f - x f) / f := by
      field_simp [hf]
    rw [id_eq, hval] at hdiv
    exact hdiv.congr_of_eventuallyEq heq.symm
  · intro hx
    have hmul := (hasDerivAt_id f).mul hx
    have hval : 1 * x f + f * ((y f - x f) / f) = y f := by
      field_simp [hf]
      ring
    rwa [id_eq, hval] at hmul

/-- Equivalence between the quotient-logarithm form and the disaggregated-logarithm form of the
analytical crossflow permeator equation on strictly positive arguments $y^{\mathrm{in}},
y^{\mathrm{out}} \in (0, 1)$ and $z^{\mathrm{in}}, z^{\mathrm{out}} > 0$. -/
theorem analyticalPermeator_log_disaggregation {S k yIn yOut zIn zOut θ : ℝ}
    (hyIn0 : 0 < yIn) (hyIn1 : yIn < 1) (hyOut0 : 0 < yOut) (hyOut1 : yOut < 1)
    (hzIn : 0 < zIn) (hzOut : 0 < zOut) :
    S * Real.log (yOut / yIn) - Real.log ((1 - yOut) / (1 - yIn)) -
        k * (S - 1) ^ 2 * Real.log (zOut / zIn) =
      k * (S - 1) ^ 2 * Real.log (1 - θ) ↔
    S * Real.log yOut - S * Real.log yIn - Real.log (1 - yOut) + Real.log (1 - yIn) -
        (S - 1) ^ 2 * (k * Real.log zOut) + (S - 1) ^ 2 * (k * Real.log zIn) =
      (S - 1) ^ 2 * (k * Real.log (1 - θ)) := by
  rw [Real.log_div hyOut0.ne' hyIn0.ne',
    Real.log_div (sub_pos.mpr hyOut1).ne' (sub_pos.mpr hyIn1).ne',
    Real.log_div hzOut.ne' hzIn.ne']
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsAnalyticalPermeator` and the partial-fraction system with
$k + (S - 1)(k y) - S (k / (S - (S - 1) y)) = z$ whenever $S > 1$ and $y^{\mathrm{in}},
y^{\mathrm{out}} \le 1$. -/
theorem isAnalyticalPermeator_iff_partialFrac {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hS : 1 < S) (hyIn1 : yIn ≤ 1) (hyOut1 : yOut ≤ 1) :
    IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ ↔
      S * Real.log yOut - S * Real.log yIn - Real.log (1 - yOut) + Real.log (1 - yIn) -
          (S - 1) ^ 2 * (k * Real.log zOut) + (S - 1) ^ 2 * (k * Real.log zIn) =
        (S - 1) ^ 2 * (k * Real.log (1 - θ)) ∧
      zIn = yIn - xIn ∧
      zOut = yOut - xOut ∧
      k + (S - 1) * (k * yIn) - S * (k / (S - (S - 1) * yIn)) = zIn ∧
      k + (S - 1) * (k * yOut) - S * (k / (S - (S - 1) * yOut)) = zOut := by
  have hDin : S - (S - 1) * yIn ≠ 0 := by
    have : 0 ≤ (S - 1) * (1 - yIn) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hDout : S - (S - 1) * yOut ≠ 0 := by
    have : 0 ≤ (S - 1) * (1 - yOut) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hfin : fluxGap S k yIn = k + (S - 1) * (k * yIn) - S * (k / (S - (S - 1) * yIn)) := by
    rw [fluxGap_eq_partialFrac k hDin]
    ring
  have hfout : fluxGap S k yOut = k + (S - 1) * (k * yOut) - S * (k / (S - (S - 1) * yOut)) := by
    rw [fluxGap_eq_partialFrac k hDout]
    ring
  rw [isAnalyticalPermeator_iff, hfin, hfout]
  tauto

/-- Zero-stage-cut consistency: when $\theta = 0$ and $y^{\mathrm{in}} - x^{\mathrm{in}} =
\mathrm{fluxGap}(S, k, y^{\mathrm{in}})$, `IsAnalyticalPermeator` holds with
$x^{\mathrm{out}} = x^{\mathrm{in}}$ and $y^{\mathrm{out}} = y^{\mathrm{in}}$. -/
theorem stageCut_zero_isAnalyticalPermeator (S k xIn yIn : ℝ)
    (hgap : yIn - xIn = fluxGap S k yIn) :
    IsAnalyticalPermeator S k xIn xIn yIn yIn (yIn - xIn) (yIn - xIn) 0 := by
  rw [isAnalyticalPermeator_iff]
  refine ⟨?_, rfl, rfl, hgap, hgap⟩
  simp

/-- Equilibrium retentate identities $x^{\mathrm{in}} = \mathrm{retentateOfPermeate}(S, k,
y^{\mathrm{in}})$ and $x^{\mathrm{out}} = \mathrm{retentateOfPermeate}(S, k, y^{\mathrm{out}})$
implied by `IsAnalyticalPermeator`. -/
theorem IsAnalyticalPermeator.retentate_eq {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ) :
    xIn = retentateOfPermeate S k yIn ∧ xOut = retentateOfPermeate S k yOut := by
  rw [isAnalyticalPermeator_iff] at hanal
  obtain ⟨-, hzIn, hzOut, hgapIn, hgapOut⟩ := hanal
  exact ⟨by rw [retentateOfPermeate_apply, ← hgapIn, hzIn]; ring,
    by rw [retentateOfPermeate_apply, ← hgapOut, hzOut]; ring⟩

/-- Convex-combination identity from the stage component mass balance:
$x^{\mathrm{in}} = (1 - \theta) x^{\mathrm{out}} + \theta y^{\mathrm{per}}$ whenever
$f^{\mathrm{in}} \neq 0$. -/
theorem IsPermeatorOverallBalance.xIn_eq_convexComb {fIn fOut fPer θ xIn xOut yPer : ℝ}
    (h : IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer) (hfIn : fIn ≠ 0) :
    xIn = (1 - θ) * xOut + θ * yPer := by
  obtain ⟨hfPer, hfSum, hcmb⟩ := h
  have hfOut : fOut = (1 - θ) * fIn := by linarith
  have hmul : fIn * xIn = fIn * ((1 - θ) * xOut + θ * yPer) := by
    rw [hfOut, hfPer] at hcmb
    linarith
  exact mul_left_cancel₀ hfIn hmul

/-- Bulk permeate enrichment (Property P2): from `IsPermeatorOverallBalance` with $f^{\mathrm{in}}
\neq 0$, $\theta \in (0, 1]$, and $x^{\mathrm{out}} \le x^{\mathrm{in}}$, the bulk permeate mole
fraction satisfies $x^{\mathrm{in}} \le y^{\mathrm{per}}$. -/
theorem permeate_ge_feed_of_retentate_le {fIn fOut fPer θ xIn xOut yPer : ℝ}
    (h : IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer)
    (hfIn : fIn ≠ 0) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : xOut ≤ xIn) :
    xIn ≤ yPer := by
  have hconv := h.xIn_eq_convexComb hfIn
  have h1 : (1 - θ) * xOut ≤ (1 - θ) * xIn := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ1)
  have h2 : θ * xIn ≤ θ * yPer := by linarith
  exact le_of_mul_le_mul_left h2 hθ0

end AlgebraicReformulations

/-! ### 2. Crossflow state potential bijection on `(0, 1)` -/

section StatePotential

/-- Decomposition of `crossflowPotential` into `crossflowStatePotential` minus
$k (S - 1)^2 \ln f$. -/
theorem crossflowPotential_eq_statePotential_sub (S k y f : ℝ) :
    crossflowPotential S k y f = crossflowStatePotential S k y - k * (S - 1) ^ 2 * Real.log f :=
  rfl

/-- Expanded logarithm decomposition of `crossflowStatePotential` for $S > 1$, $k > 0$, and
$y \in (0, 1)$:
$$\Phi(S, k, y) = (S - k (S - 1)^2) \ln y - (1 + k (S - 1)^2) \ln(1 - y)
  + k (S - 1)^2 \ln(S - (S - 1) y) - k (S - 1)^2 \ln(k (S - 1)^2).$$ -/
theorem crossflowStatePotential_eq_expanded {S k y : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    crossflowStatePotential S k y =
      (S - k * (S - 1) ^ 2) * Real.log y -
        (1 + k * (S - 1) ^ 2) * Real.log (1 - y) +
        k * (S - 1) ^ 2 * Real.log (S - (S - 1) * y) -
        k * (S - 1) ^ 2 * Real.log (k * (S - 1) ^ 2) := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hkS1 : 0 < k * (S - 1) ^ 2 := mul_pos hk hS1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hD : 0 < S - (S - 1) * y := by
    have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) hy1.le
    linarith
  have hfg : fluxGap S k y = k * (S - 1) ^ 2 * (y * (1 - y)) / (S - (S - 1) * y) := by
    rw [fluxGap_apply, fluxGapFactor_apply]
    ring
  rw [crossflowStatePotential_apply, hfg,
    Real.log_div (mul_pos hkS1 (mul_pos hy.1 hy1)).ne' hD.ne',
    Real.log_mul hkS1.ne' (mul_pos hy.1 hy1).ne',
    Real.log_mul hy.1.ne' hy1.ne']
  ring

/-- Exact derivative of `crossflowStatePotential S k` on $(0, 1)$ for $S > 1$ and $k > 0$:
$$\frac{d}{dy} \Phi(S, k, y) = \frac{k (S - 1)^2}{\mathrm{fluxGap}(S, k, y)}
  \left(1 - k (S - 1) + \frac{k S (S - 1)}{(S - (S - 1) y)^2}\right).$$ -/
theorem hasDerivAt_crossflowStatePotential {S k y : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (crossflowStatePotential S k)
      ((k * (S - 1) ^ 2 / fluxGap S k y) *
        (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2)) y := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hD : 0 < S - (S - 1) * y := by
    have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) hy1.le
    linarith
  have hz : 0 < fluxGap S k y := fluxGap_pos hS hk hy
  have h1 : HasDerivAt (fun z ↦ S * Real.log z) (S * y⁻¹) y :=
    (Real.hasDerivAt_log hy.1.ne').const_mul S
  have h2 : HasDerivAt (fun z ↦ Real.log (1 - z)) (-1 / (1 - y)) y :=
    ((hasDerivAt_id y).const_sub 1).log hy1.ne'
  have hfg : HasDerivAt (fluxGap S k)
      (k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2))) y :=
    (hasDerivAt_fluxGapFactor hD.ne').const_mul k
  have h3 : HasDerivAt (fun z ↦ k * (S - 1) ^ 2 * Real.log (fluxGap S k z))
      (k * (S - 1) ^ 2 *
        (k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2)) / fluxGap S k y)) y :=
    (hfg.log hz.ne').const_mul (k * (S - 1) ^ 2)
  have hsub := (h1.sub h2).sub h3
  have hval :
      S * y⁻¹ - -1 / (1 - y) -
        k * (S - 1) ^ 2 * (k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2)) / fluxGap S k y) =
      (k * (S - 1) ^ 2 / fluxGap S k y) *
        (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2) := by
    have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
    have hfg_eq : fluxGap S k y = k * ((S - 1) ^ 2 * (y * (1 - y)) / (S - (S - 1) * y)) := rfl
    rw [hfg_eq]
    field_simp [hy.1.ne', hy1.ne', hD.ne', hk.ne', hS1]
    ring
  rw [crossflowStatePotential_def]
  rwa [hval] at hsub

/-- Strict positivity of $\frac{d}{dy} \Phi(S, k, y)$ on $(0, 1)$ whenever $S > 1$, $k > 0$, and
$k (S - 1)^2 < S$. -/
theorem deriv_crossflowStatePotential_pos {S k y : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (k * (S - 1) ^ 2 / fluxGap S k y) *
      (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2) := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  exact mul_pos (div_pos (mul_pos hk hS1) (fluxGap_pos hS hk hy))
    (deriv_retentateOfPermeate_pos hS hk.le hkS ⟨hy.1.le, hy.2.le⟩)

/-- Strict monotonicity of `crossflowStatePotential S k` on $(0, 1)$ for $S > 1$, $k > 0$, and
$k (S - 1)^2 < S$. -/
theorem strictMonoOn_crossflowStatePotential {S k : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) :
    StrictMonoOn (crossflowStatePotential S k) (Set.Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro y hy
    exact (hasDerivAt_crossflowStatePotential hS hk hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioo] at hy
    rw [(hasDerivAt_crossflowStatePotential hS hk hy).deriv]
    exact deriv_crossflowStatePotential_pos hS hk hkS hy

/-- Global surjectivity and uniqueness of `crossflowStatePotential S k` from $(0, 1)$ onto
$\mathbb{R}$ when $S > 1$, $k > 0$, and $k (S - 1)^2 < S$: for every real value $c$, there exists
a unique $y \in (0, 1)$ with $\Phi(S, k, y) = c$. -/
theorem existsUnique_crossflowStatePotential_eq {S k : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (c : ℝ) :
    ∃! y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ crossflowStatePotential S k y = c := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hA : 0 < S - k * (S - 1) ^ 2 := sub_pos.mpr hkS
  have hB : 0 < 1 + k * (S - 1) ^ 2 := by linarith [mul_pos hk hS1]
  let A := S - k * (S - 1) ^ 2
  let B := 1 + k * (S - 1) ^ 2
  let C0 := -B * Real.log (1 / 2) + k * (S - 1) ^ 2 * Real.log S -
    k * (S - 1) ^ 2 * Real.log (k * (S - 1) ^ 2)
  let C1 := A * Real.log (1 / 2) - k * (S - 1) ^ 2 * Real.log (k * (S - 1) ^ 2)
  have hub_half : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 →
      crossflowStatePotential S k y ≤ A * Real.log y + C0 := by
    intro y hy0 hyhalf
    have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, by linarith⟩
    rw [crossflowStatePotential_eq_expanded hS hk hyoo]
    have hlog1my : Real.log (1 / 2) ≤ Real.log (1 - y) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hDpos : 0 < S - (S - 1) * y := by nlinarith
    have hDle : S - (S - 1) * y ≤ S := by nlinarith
    have hlogD : Real.log (S - (S - 1) * y) ≤ Real.log S := Real.log_le_log hDpos hDle
    have hmul1 : -B * Real.log (1 - y) ≤ -B * Real.log (1 / 2) := by nlinarith
    have hmul2 : k * (S - 1) ^ 2 * Real.log (S - (S - 1) * y) ≤ k * (S - 1) ^ 2 * Real.log S :=
      mul_le_mul_of_nonneg_left hlogD (mul_pos hk hS1).le
    dsimp only [A, B, C0]
    linarith
  have hlb_half : ∀ y : ℝ, 1 / 2 ≤ y → y < 1 →
      -B * Real.log (1 - y) + C1 ≤ crossflowStatePotential S k y := by
    intro y hyhalf hy1
    have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hy1⟩
    rw [crossflowStatePotential_eq_expanded hS hk hyoo]
    have hlogy : Real.log (1 / 2) ≤ Real.log y := Real.log_le_log (by norm_num) hyhalf
    have hDge1 : 1 ≤ S - (S - 1) * y := by nlinarith
    have hlogD : 0 ≤ Real.log (S - (S - 1) * y) := Real.log_nonneg hDge1
    have hmul1 : A * Real.log (1 / 2) ≤ A * Real.log y := mul_le_mul_of_nonneg_left hlogy hA.le
    have hmul2 : 0 ≤ k * (S - 1) ^ 2 * Real.log (S - (S - 1) * y) :=
      mul_nonneg (mul_pos hk hS1).le hlogD
    dsimp only [A, B, C1]
    linarith
  let mLo := min c (crossflowStatePotential S k (1 / 2)) - 1
  let y1 := Real.exp ((mLo - C0) / A)
  have hy1_pos : 0 < y1 := Real.exp_pos _
  have hy1_lt_half : y1 < 1 / 2 := by
    have hmid := hub_half (1 / 2) (by norm_num) le_rfl
    have hmLo_lt : mLo < crossflowStatePotential S k (1 / 2) := by
      dsimp only [mLo]
      linarith [min_le_right c (crossflowStatePotential S k (1 / 2))]
    have hdiv_lt : (mLo - C0) / A < Real.log (1 / 2) := (div_lt_iff₀ hA).mpr (by linarith)
    calc
      y1 < Real.exp (Real.log (1 / 2)) := Real.exp_lt_exp.mpr hdiv_lt
      _ = 1 / 2 := Real.exp_log (by norm_num)
  have hPhi_y1 : crossflowStatePotential S k y1 ≤ c := by
    have h1 := hub_half y1 hy1_pos hy1_lt_half.le
    have hlog : A * Real.log y1 + C0 = mLo := by
      dsimp only [y1]
      rw [Real.log_exp, mul_div_cancel₀ _ hA.ne']
      ring
    have hmLo_le : mLo ≤ c := by
      dsimp only [mLo]
      linarith [min_le_left c (crossflowStatePotential S k (1 / 2))]
    linarith
  let mHi := max c (crossflowStatePotential S k (1 / 2)) + 1
  let y2 := 1 - Real.exp (-(mHi - C1) / B)
  have hy2_lt_one : y2 < 1 := by
    dsimp only [y2]
    linarith [Real.exp_pos (-(mHi - C1) / B)]
  have hhalf_lt_y2 : 1 / 2 < y2 := by
    have hmid := hlb_half (1 / 2) le_rfl (by norm_num)
    have hmHi_gt : crossflowStatePotential S k (1 / 2) < mHi := by
      dsimp only [mHi]
      linarith [le_max_right c (crossflowStatePotential S k (1 / 2))]
    have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1m] at hmid
    have hdiv_lt : -(mHi - C1) / B < Real.log (1 / 2) := (div_lt_iff₀ hB).mpr (by linarith)
    have hexp_lt : Real.exp (-(mHi - C1) / B) < 1 / 2 := by
      calc
        Real.exp (-(mHi - C1) / B) < Real.exp (Real.log (1 / 2)) := Real.exp_lt_exp.mpr hdiv_lt
        _ = 1 / 2 := Real.exp_log (by norm_num)
    dsimp only [y2]
    linarith
  have hPhi_y2 : c ≤ crossflowStatePotential S k y2 := by
    have h2 := hlb_half y2 hhalf_lt_y2.le hy2_lt_one
    have h1my2 : 1 - y2 = Real.exp (-(mHi - C1) / B) := by dsimp only [y2]; ring
    have hBne : B ≠ 0 := hB.ne'
    have hlog : -B * Real.log (1 - y2) + C1 = mHi := by
      rw [h1my2, Real.log_exp]
      field_simp [hBne]
      ring
    have hc_le : c ≤ mHi := by
      dsimp only [mHi]
      linarith [le_max_left c (crossflowStatePotential S k (1 / 2))]
    linarith
  have hy12 : y1 ≤ y2 := (hy1_lt_half.trans hhalf_lt_y2).le
  have hcont : ContinuousOn (crossflowStatePotential S k) (Set.Icc y1 y2) := by
    intro y hy
    have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hy1_pos hy.1, lt_of_le_of_lt hy.2 hy2_lt_one⟩
    exact (hasDerivAt_crossflowStatePotential hS hk hyoo).continuousAt.continuousWithinAt
  obtain ⟨y, hyIcc, hyc⟩ := intermediate_value_Icc hy12 hcont ⟨hPhi_y1, hPhi_y2⟩
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hy1_pos hyIcc.1, lt_of_le_of_lt hyIcc.2 hy2_lt_one⟩
  refine ⟨y, ⟨hyoo, hyc⟩, ?_⟩
  intro y' ⟨hy'oo, hy'c⟩
  exact (strictMonoOn_crossflowStatePotential hS hk hkS).injOn hy'oo hyoo (hy'c.trans hyc.symm)

/-- Inverse of `crossflowStatePotential S k` mapping any real value $c \in \mathbb{R}$ to the
unique $y \in (0, 1)$ solving $\Phi(S, k, y) = c$ when $S > 1$, $k > 0$, and $k (S - 1)^2 < S$
(defaulting to $0$ outside that physical parameter domain). -/
noncomputable def invCrossflowStatePotential (S k c : ℝ) : ℝ :=
  by
    classical
    exact if h : 1 < S ∧ 0 < k ∧ k * (S - 1) ^ 2 < S then
      (existsUnique_crossflowStatePotential_eq h.1 h.2.1 h.2.2 c).choose
    else 0

/-- Specification of `invCrossflowStatePotential`: for $S > 1$, $k > 0$, and $k (S - 1)^2 < S$,
`invCrossflowStatePotential S k c` lies in $(0, 1)$ and evaluates `crossflowStatePotential S k`
to $c$. -/
theorem invCrossflowStatePotential_spec {S k : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (c : ℝ) :
    invCrossflowStatePotential S k c ∈ Set.Ioo (0 : ℝ) 1 ∧
      crossflowStatePotential S k (invCrossflowStatePotential S k c) = c := by
  classical
  have h : 1 < S ∧ 0 < k ∧ k * (S - 1) ^ 2 < S := ⟨hS, hk, hkS⟩
  simp only [invCrossflowStatePotential, h]
  exact (existsUnique_crossflowStatePotential_eq hS hk hkS c).choose_spec.1

/-- Left-inverse identity `invCrossflowStatePotential S k (crossflowStatePotential S k y) = y` for
every $y \in (0, 1)$. -/
theorem invCrossflowStatePotential_left_inv {S k y : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    invCrossflowStatePotential S k (crossflowStatePotential S k y) = y := by
  have hspec := invCrossflowStatePotential_spec hS hk hkS (crossflowStatePotential S k y)
  exact (strictMonoOn_crossflowStatePotential hS hk hkS).injOn hspec.1 hy hspec.2

private lemma continuousAt_invCrossflowStatePotential {S k : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (c : ℝ) :
    ContinuousAt (invCrossflowStatePotential S k) c := by
  rw [ContinuousAt, tendsto_order]
  have hmono := strictMonoOn_crossflowStatePotential hS hk hkS
  have hspec := invCrossflowStatePotential_spec hS hk hkS c
  set y0 := invCrossflowStatePotential S k c
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · let u' := max u (y0 / 2)
    have hu'_oo : u' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_max_of_lt_right (by linarith [hspec.1.1]),
        max_lt (hu.trans hspec.1.2) (by linarith [hspec.1.1, hspec.1.2])⟩
    have hu'_lt : u' < y0 := max_lt hu (by linarith [hspec.1.1])
    have hPhi_lt : crossflowStatePotential S k u' < c := by
      rw [← hspec.2]
      exact hmono hu'_oo hspec.1 hu'_lt
    filter_upwards [eventually_gt_nhds hPhi_lt] with z hz
    have hsz := invCrossflowStatePotential_spec hS hk hkS z
    have hgt : u' < invCrossflowStatePotential S k z := by
      by_contra hle
      push Not at hle
      have := hmono.monotoneOn hsz.1 hu'_oo hle
      linarith [hsz.2]
    exact lt_of_le_of_lt (le_max_left _ _) hgt
  · let v' := min v ((y0 + 1) / 2)
    have hv'_oo : v' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (hspec.1.1.trans hv) (by linarith [hspec.1.1]),
        min_lt_of_right_lt (by linarith [hspec.1.2])⟩
    have hv'_gt : y0 < v' := lt_min hv (by linarith [hspec.1.2])
    have hPhi_gt : c < crossflowStatePotential S k v' := by
      rw [← hspec.2]
      exact hmono hspec.1 hv'_oo hv'_gt
    filter_upwards [eventually_lt_nhds hPhi_gt] with z hz
    have hsz := invCrossflowStatePotential_spec hS hk hkS z
    have hlt : invCrossflowStatePotential S k z < v' := by
      by_contra hge
      push Not at hge
      have := hmono.monotoneOn hv'_oo hsz.1 hge
      linarith [hsz.2]
    exact lt_of_lt_of_le hlt (min_le_left _ _)

/-- Differentiability and exact derivative of `invCrossflowStatePotential S k` at every
$c \in \mathbb{R}$ when $S > 1$, $k > 0$, and $k (S - 1)^2 < S$. -/
theorem hasDerivAt_invCrossflowStatePotential {S k : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (c : ℝ) :
    let y := invCrossflowStatePotential S k c
    HasDerivAt (invCrossflowStatePotential S k)
      (((k * (S - 1) ^ 2 / fluxGap S k y) *
        (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2))⁻¹) c := by
  dsimp only
  have hspec := invCrossflowStatePotential_spec hS hk hkS c
  have hf_deriv := hasDerivAt_crossflowStatePotential hS hk hspec.1
  have hf_pos := deriv_crossflowStatePotential_pos hS hk hkS hspec.1
  have hg_cont := continuousAt_invCrossflowStatePotential hS hk hkS c
  refine HasDerivAt.of_local_left_inverse hg_cont hf_deriv hf_pos.ne' ?_
  exact Filter.Eventually.of_forall fun z ↦ (invCrossflowStatePotential_spec hS hk hkS z).2

end StatePotential

end Papers.arxiv_2102_05226
