module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.ExteriorDuhamel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Short-Time Duhamel Expansion (`B₁`)

Formalizes the short-time kernel truncation `shortTimeKernel`, joint continuity of
`duhamelAmplitude v (shortTimeKernel K)` on `‖y‖ ≤ R` (`main.tex` line 661), and the
`O(p₀(t, x - y) / ‖x - y‖)` remainder estimate `duhamel_shortTime_expansion` (`\label{ib1}`,
`\label{tbb}`, `main.tex` lines 651–665) from Section 2 of Koralov and Vainberg, *Global Limit
Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Short-Time Kernel and Gaussian Helpers -/

/-- Short-time truncation of a kernel `K(s, z, y)` to the unit time interval `(0, 1)`, matching
`β₁ = χ β` in `\label{betaeqa}`. -/
def shortTimeKernel {d : ℕ}
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then K s z y else 0

/-- Defining formula for `shortTimeKernel`. -/
theorem shortTimeKernel_def {d : ℕ}
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    shortTimeKernel K s z y = if s ∈ Set.Ioo (0 : ℝ) 1 then K s z y else 0 := by
  rfl

/-- Evaluation of `shortTimeKernel` on `(0, 1)`. -/
@[simp]
theorem shortTimeKernel_of_mem {d : ℕ}
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (z y : EuclideanSpace ℝ (Fin d)) :
    shortTimeKernel K s z y = K s z y := by
  rw [shortTimeKernel_def]
  exact ite_eq_left_iff.mpr fun h => (h hs).elim

/-- Vanishing of `shortTimeKernel` outside `(0, 1)`. -/
@[simp]
theorem shortTimeKernel_of_notMem {d : ℕ}
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ} (hs : s ∉ Set.Ioo (0 : ℝ) 1) (z y : EuclideanSpace ℝ (Fin d)) :
    shortTimeKernel K s z y = 0 := by
  rw [shortTimeKernel_def]
  exact ite_eq_right_iff.mpr fun h => (hs h).elim

private lemma p0_le_rpow_max {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Space d) :
    p0 s z ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
  rw [p0_eq]
  exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private lemma measurable_p0_pair {d : ℕ} :
    Measurable fun q : ℝ × Space d => p0 q.1 q.2 := by
  have heq : (fun q : ℝ × Space d => p0 q.1 q.2) =
      fun q => (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) :=
    funext fun q => p0_eq q.1 q.2
  rw [heq]; fun_prop

private lemma integrable_p0_shift {d : ℕ} {s : ℝ} (hs : 0 < s) (y : Space d) :
    Integrable fun z : Space d => p0 s (z - y) :=
  (TauCeti.integrable_heatKernel (E := Space d) (half_pos hs)).comp_sub_right y

private lemma integral_p0_shift {d : ℕ} {s : ℝ} (hs : 0 < s) (y : Space d) :
    ∫ z : Space d, p0 s (z - y) = 1 := by
  rw [integral_sub_right_eq_self (f := p0 s) y, integral_p0 hs]

private lemma measurable_shortTimeKernel {d : ℕ}
    {K : ℝ → Space d → Space d → ℝ}
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) :
    Measurable fun q : ℝ × Space d × Space d => shortTimeKernel K q.1 q.2.1 q.2.2 := by
  have heq : (fun q : ℝ × Space d × Space d => shortTimeKernel K q.1 q.2.1 q.2.2) =
      ({q : ℝ × Space d × Space d | q.1 ∈ Ioo (0 : ℝ) 1}).indicator
        (fun q => K q.1 q.2.1 q.2.2) := by
    ext q
    by_cases hq : q.1 ∈ Ioo (0 : ℝ) 1
    · rw [shortTimeKernel_of_mem K hq,
        indicator_of_mem (show q ∈ {q : ℝ × Space d × Space d | q.1 ∈ Ioo (0 : ℝ) 1} from hq)]
    · rw [shortTimeKernel_of_notMem K hq,
        indicator_of_notMem (show q ∉ {q : ℝ × Space d × Space d | q.1 ∈ Ioo (0 : ℝ) 1} from hq)]
  rw [heq]; exact hK.indicator (measurableSet_Ioo.preimage measurable_fst)

private lemma measurable_duhamel_integrand {d : ℕ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (hv : Measurable v)
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2)
    (θ : ℝ) (α y : Space d) :
    Measurable fun p : ℝ × Space d =>
      Real.exp (-(θ ^ 2 * p.1 / 2 + θ * ⟪α, y - p.2⟫_ℝ)) * v p.2 * K p.1 p.2 y := by
  have h1 : Measurable fun p : ℝ × Space d =>
      Real.exp (-(θ ^ 2 * p.1 / 2 + θ * ⟪α, y - p.2⟫_ℝ)) := by fun_prop
  have h2 : Measurable fun p : ℝ × Space d => v p.2 := hv.comp measurable_snd
  have h3 : Measurable fun p : ℝ × Space d => K p.1 p.2 y :=
    hK.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (h1.mul h2).mul h3

/-! ### Part 2: Short-Time Amplitude Continuity and Expansion (`\label{ib1}`, `\label{tbb}`) -/

private lemma integrable_shortTime_slice {d : ℕ} {R M C_K s θ : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK_meas : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R →
      |K s z y| ≤ C_K * (p0 s (z - y) + 1))
    {α y : Space d} (hy : ‖y‖ ≤ R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Integrable fun z : Space d =>
      Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * shortTimeKernel K s z y := by
  have hm : Measurable fun z : Space d =>
      Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * shortTimeKernel K s z y :=
    (measurable_duhamel_integrand hv (measurable_shortTimeKernel hK_meas) θ α y).comp
      (measurable_const.prodMk measurable_id)
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  let Bz : ℝ := Real.exp (|θ| * ‖α‖ * (2 * R)) * M * C_K *
    ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1)
  refine ((integrableOn_const (s := closedBall (0 : Space d) R)
    (hs := measure_closedBall_lt_top.ne) (C := Bz)).integrable_indicator
    measurableSet_closedBall).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ closedBall (0 : Space d) R
  · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [indicator_of_mem hz, shortTimeKernel_of_mem K hs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
        Real.exp (|θ| * ‖α‖ * (2 * R)) := Real.exp_le_exp.mpr <| by
      have h1 : -(θ * ⟪α, y - z⟫_ℝ) ≤ |θ| * ‖α‖ * (2 * R) :=
        (neg_le_abs (θ * ⟪α, y - z⟫_ℝ)).trans <| by
          rw [abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
          exact (abs_real_inner_le_norm α (y - z)).trans <| mul_le_mul_of_nonneg_left
            ((norm_sub_le y z).trans (by linarith)) (norm_nonneg α)
      linarith [mul_nonneg (sq_nonneg θ) hs.1.le, neg_mul θ ⟪α, y - z⟫_ℝ]
    have hK_le : |K s z y| ≤ C_K * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1) :=
      (hK_bd s hs z y hzR hy).trans <| mul_le_mul_of_nonneg_left
        (add_le_add_left (p0_le_rpow_max hs.1 _) 1) hCK
    calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| * |K s z y|
        ≤ Real.exp (|θ| * ‖α‖ * (2 * R)) * M *
            (C_K * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1)) :=
          mul_le_mul (mul_le_mul hexp (hvM z) (abs_nonneg _) (Real.exp_pos _).le) hK_le
            (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
      _ = Bz := by dsimp [Bz]; ring
  · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [indicator_of_notMem hz, hv_supp z hzR, mul_zero, zero_mul, norm_zero]

private lemma norm_integral_shortTime_slice_le {d : ℕ} {R M C_K s θ : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (_hv : Measurable v) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (_hK_meas : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R →
      |K s z y| ≤ C_K * (p0 s (z - y) + 1))
    {α y : Space d} (hy : ‖y‖ ≤ R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖∫ z : Space d,
        Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * shortTimeKernel K s z y‖ ≤
      Real.exp (|θ| * ‖α‖ * (2 * R)) * M * C_K *
        (1 + volume.real (closedBall (0 : Space d) R)) := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  let C₀ : ℝ := Real.exp (|θ| * ‖α‖ * (2 * R)) * M * C_K
  let g : Space d → ℝ := fun z =>
    C₀ * (p0 s (z - y) + (closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ)) z)
  have hg_int : Integrable g := ((integrable_p0_shift hs.1 y).add
    ((integrableOn_const (s := closedBall (0 : Space d) R)
      (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)).const_mul C₀
  have hdom : ∀ z : Space d,
      ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * shortTimeKernel K s z y‖ ≤ g z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : Space d) R
    · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [shortTimeKernel_of_mem K hs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
          Real.exp (|θ| * ‖α‖ * (2 * R)) := Real.exp_le_exp.mpr <| by
        have h1 : -(θ * ⟪α, y - z⟫_ℝ) ≤ |θ| * ‖α‖ * (2 * R) :=
          (neg_le_abs (θ * ⟪α, y - z⟫_ℝ)).trans <| by
            rw [abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
            exact (abs_real_inner_le_norm α (y - z)).trans <| mul_le_mul_of_nonneg_left
              ((norm_sub_le y z).trans (by linarith)) (norm_nonneg α)
        linarith [mul_nonneg (sq_nonneg θ) hs.1.le, neg_mul θ ⟪α, y - z⟫_ℝ]
      calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| * |K s z y|
          ≤ Real.exp (|θ| * ‖α‖ * (2 * R)) * M * (C_K * (p0 s (z - y) + 1)) :=
            mul_le_mul (mul_le_mul hexp (hvM z) (abs_nonneg _) (Real.exp_pos _).le)
              (hK_bd s hs z y hzR hy) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
        _ = g z := by dsimp [g, C₀]; rw [indicator_of_mem hz]; ring
    · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [hv_supp z hzR, mul_zero, zero_mul, norm_zero]
      dsimp [g, C₀]
      have h1 : 0 ≤ p0 s (z - y) := (p0_pos hs.1 (z - y)).le
      have h2 : 0 ≤ (closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ)) z :=
        indicator_nonneg (fun _ _ => zero_le_one) z
      positivity
  refine (norm_integral_le_of_norm_le hg_int (ae_of_all _ hdom)).trans_eq ?_
  dsimp only [g, C₀]
  rw [integral_const_mul, integral_add (integrable_p0_shift hs.1 y)
      ((integrableOn_const (s := closedBall (0 : Space d) R)
        (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall),
    integral_p0_shift hs.1 y, integral_indicator measurableSet_closedBall, setIntegral_const,
    smul_eq_mul, mul_one]

/-- Joint continuity of the short-time Duhamel amplitude `duhamelAmplitude v (shortTimeKernel K)`
with respect to `(θ, α, y)` on `{q | ‖q.2.2‖ ≤ R}` (`main.tex` line 661). -/
theorem continuousOn_duhamelAmplitude_shortTime {d : ℕ} {R M C_K : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (_hR : 0 < R) (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK_meas : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      K q.1 q.2.1 q.2.2)
    (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R →
      |K s z y| ≤ C_K * (p0 s (z - y) + 1))
    (hK_cont : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z, ‖z‖ ≤ R →
      ContinuousOn (fun y => K s z y) (Metric.closedBall 0 R)) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        duhamelAmplitude v (shortTimeKernel K) q.1 q.2.1 q.2.2)
      {q | ‖q.2.2‖ ≤ R} := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  let S : Set (ℝ × Space d × Space d) := {q | ‖q.2.2‖ ≤ R}
  intro q₀ hq₀
  let Θb : ℝ := |q₀.1| + 1
  let Ab : ℝ := ‖q₀.2.1‖ + 1
  let U : Set (ℝ × Space d × Space d) := S ∩ {q | |q.1| < Θb ∧ ‖q.2.1‖ < Ab}
  have hU_mem : U ∈ 𝓝[S] q₀ := inter_mem_nhdsWithin S <|
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.fst.norm continuous_const)).mem_nhds
      ⟨by dsimp [Θb]; linarith, by dsimp [Ab]; linarith⟩
  have hSK := measurable_shortTimeKernel hK_meas
  have hinner_cont : ∀ s ∈ Ioi (0 : ℝ), ContinuousOn (fun q : ℝ × Space d × Space d =>
      ∫ z, Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z *
        shortTimeKernel K s z q.2.2) U := by
    intro s hs_pos
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · let Bz : ℝ := Real.exp (Θb * Ab * (2 * R)) * M * C_K *
        ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1)
      refine MeasureTheory.continuousOn_of_dominated
        (bound := (closedBall (0 : Space d) R).indicator fun _ => Bz)
        (fun q _ => ((measurable_duhamel_integrand hv hSK q.1 q.2.1 q.2.2).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ?_ ((integrableOn_const (s := closedBall (0 : Space d) R)
          (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall) ?_
      · intro q hq; refine ae_of_all _ fun z => ?_
        have hq_y : ‖q.2.2‖ ≤ R := hq.1
        by_cases hz : z ∈ closedBall (0 : Space d) R
        · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
          rw [indicator_of_mem hz, shortTimeKernel_of_mem K hs, Real.norm_eq_abs, abs_mul,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) ≤
              Real.exp (Θb * Ab * (2 * R)) := Real.exp_le_exp.mpr <| by
            have h1 : |q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ| ≤ Θb * Ab * (2 * R) := by
              rw [abs_mul]
              have h_inn : |⟪q.2.1, q.2.2 - z⟫_ℝ| ≤ Ab * (2 * R) :=
                (abs_real_inner_le_norm q.2.1 (q.2.2 - z)).trans <| mul_le_mul hq.2.2.le
                  ((norm_sub_le q.2.2 z).trans (by linarith)) (norm_nonneg _)
                  (by dsimp [Ab]; positivity)
              exact (mul_le_mul hq.2.1.le h_inn (abs_nonneg _)
                (by dsimp [Θb]; positivity)).trans_eq (by ring)
            linarith [(neg_le_abs _).trans h1, mul_nonneg (sq_nonneg q.1) hs.1.le]
          have hK_le : |K s z q.2.2| ≤ C_K * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1) :=
            (hK_bd s hs z q.2.2 hzR hq_y).trans <| mul_le_mul_of_nonneg_left
              (add_le_add_left (p0_le_rpow_max hs.1 _) 1) hCK
          calc Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * |v z| *
                  |K s z q.2.2|
              ≤ Real.exp (Θb * Ab * (2 * R)) * M *
                  (C_K * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1)) :=
                mul_le_mul (mul_le_mul hexp (hvM z) (abs_nonneg _) (Real.exp_pos _).le) hK_le
                  (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
            _ = Bz := by dsimp [Bz]; ring
        · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
          rw [indicator_of_notMem hz, hv_supp z hzR, mul_zero, zero_mul, norm_zero]
      · refine ae_of_all _ fun z => ?_
        by_cases hz : ‖z‖ ≤ R
        · simp_rw [shortTimeKernel_of_mem K hs]
          exact (by fun_prop : Continuous fun q : ℝ × Space d × Space d =>
              Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z).continuousOn.mul
            ((hK_cont s hs z hz).comp continuous_snd.snd.continuousOn fun q hq => by
              have hqy : ‖q.2.2‖ ≤ R := hq.1
              simpa [mem_closedBall, dist_zero_right] using hqy)
        · push Not at hz
          rw [show (fun q : ℝ × Space d × Space d =>
              Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z *
                shortTimeKernel K s z q.2.2) = fun _ => 0 from
              funext fun _ => by rw [hv_supp z hz, mul_zero, zero_mul]]
          exact continuousOn_const
    · rw [show (fun q : ℝ × Space d × Space d =>
          ∫ z, Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z *
            shortTimeKernel K s z q.2.2) = fun _ => 0 from
          funext fun q => by simp [shortTimeKernel_of_notMem K hs]]
      exact continuousOn_const
  let Bs : ℝ := Real.exp (Θb * Ab * (2 * R)) * M * C_K *
    (1 + volume.real (closedBall (0 : Space d) R))
  have hcont_U : ContinuousOn (fun q : ℝ × Space d × Space d =>
      duhamelAmplitude v (shortTimeKernel K) q.1 q.2.1 q.2.2) U := by
    rw [show (fun q : ℝ × Space d × Space d =>
        duhamelAmplitude v (shortTimeKernel K) q.1 q.2.1 q.2.2) =
        fun q => ∫ s in Ioi (0 : ℝ), ∫ z,
          Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z *
            shortTimeKernel K s z q.2.2 from
      funext fun q => duhamelAmplitude_def _ _ _ _ _]
    refine MeasureTheory.continuousOn_of_dominated
      (bound := (Ioo (0 : ℝ) 1).indicator fun _ => Bs)
      (fun q _ => (measurable_duhamel_integrand hv hSK q.1 q.2.1 q.2.2
        |>.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable)
      ?_ ((integrableOn_const (s := Ioo (0 : ℝ) 1)
        (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo).integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi hinner_cont)
    intro q hq; refine ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => ?_
    have hq_y : ‖q.2.2‖ ≤ R := hq.1
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      refine (norm_integral_shortTime_slice_le hv hvM hv_supp hK_meas hCK hK_bd hq_y hs).trans ?_
      have hexp : Real.exp (|q.1| * ‖q.2.1‖ * (2 * R)) ≤ Real.exp (Θb * Ab * (2 * R)) :=
        Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
          (mul_le_mul hq.2.1.le hq.2.2.le (norm_nonneg _) (by dsimp [Θb]; positivity))
          (by positivity)
      have hvol : 0 ≤ 1 + volume.real (closedBall (0 : Space d) R) := by positivity
      dsimp only [Bs]; gcongr
    · rw [indicator_of_notMem hs]; simp [shortTimeKernel_of_notMem K hs]
  exact (hcont_U.continuousWithinAt ⟨hq₀, by dsimp [Θb]; linarith, by dsimp [Ab]; linarith⟩
    ).mono_of_mem_nhdsWithin hU_mem

private lemma rpow_sub_one_le_of_mem_Icc_one_two {p u : ℝ} (hp : 0 ≤ p) (hu1 : 1 ≤ u)
    (hu2 : u ≤ 2) : |u ^ p - 1| ≤ p * 2 ^ p * (u - 1) := by
  have hderiv : ∀ x ∈ Icc (1 : ℝ) u, HasDerivAt (fun r : ℝ => r ^ p) (p * x ^ (p - 1)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    simpa using ((hasDerivAt_id x).rpow_const (p := p) (Or.inl hx_pos.ne')).congr_deriv
      (by simp)
  have hbd : ∀ x ∈ Icc (1 : ℝ) u, ‖p * x ^ (p - 1)‖ ≤ p * 2 ^ p := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hx2 : x ≤ 2 := hx.2.trans hu2
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (Real.rpow_nonneg hx_pos.le _))]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rcases le_or_gt p 1 with hp1 | hp1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)).trans
        (Real.one_le_rpow one_le_two hp)
    · exact (Real.rpow_le_rpow hx_pos.le hx2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have hmvt := (convex_Icc (1 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).hasDerivWithinAt) hbd ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩
  simpa [Real.norm_eq_abs, Real.one_rpow, abs_of_nonneg (sub_nonneg.mpr hu1)] using hmvt

private lemma shortTime_weight_bound {d : ℕ} {R ε₀ t s : ℝ} {x y z : Space d}
    (hε₀ : 0 < ε₀) (ht : 2 ≤ t) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hθ_hi : velocityParam t (x - y) ≤ ε₀⁻¹) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hxy_pos : 0 < ‖x - y‖) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    |((t / (t - s)) ^ ((d : ℝ) / 2) *
        Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1)| ≤
      (((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) + (ε₀⁻¹ + 2 * R) ^ 2) / ε₀) / ‖x - y‖ := by
  intro θ α
  have ht_pos : 0 < t := by linarith
  have hts_lb : t / 2 ≤ t - s := by linarith [hs.2]
  have hts_pos : 0 < t - s := by linarith
  have h_et : ε₀ * ‖x - y‖ ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right hθ_hi ht_pos.le
    rw [velocityParam_mul_self ht_pos.ne'] at h1
    exact (mul_le_mul_of_nonneg_left h1 hε₀.le).trans_eq <| by
      rw [← mul_assoc, mul_inv_cancel₀ hε₀.ne', one_mul]
  have hinv_t : 1 / t ≤ (1 / ε₀) / ‖x - y‖ := by
    rw [one_div, one_div, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos hε₀ hxy_pos) h_et
  set u : ℝ := t / (t - s)
  have hu1 : 1 ≤ u := (one_le_div hts_pos).mpr (by linarith [hs.1])
  have hu_sub : u - 1 ≤ 2 / t := by
    have h1 : u - 1 = s / (t - s) := by dsimp [u]; field_simp; ring
    rw [h1]
    exact (div_le_div₀ zero_le_one hs.2.le (half_pos ht_pos) hts_lb).trans_eq (by ring)
  have hu2 : u ≤ 2 := by have : 2 / t ≤ 1 := (div_le_one ht_pos).mpr ht; linarith
  have hd2 : 0 ≤ (d : ℝ) / 2 := by positivity
  have hp_bd := rpow_sub_one_le_of_mem_Icc_one_two hd2 hu1 hu2
  have hterm1 : |u ^ ((d : ℝ) / 2) - 1| ≤ ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) / ε₀) / ‖x - y‖ := by
    refine hp_bd.trans ?_
    calc ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) * (u - 1)
        ≤ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) :=
          mul_le_mul_of_nonneg_left hu_sub (by positivity)
      _ = ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2)) * (1 / t) := by ring
      _ ≤ ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2)) * ((1 / ε₀) / ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hinv_t (by positivity)
      _ = _ := by ring
  set w : ℝ := ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))
  have hw_nn : 0 ≤ w := div_nonneg (sq_nonneg _) (by linarith)
  have hE_le1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1_sub_E : |Real.exp (-w) - 1| ≤ w := by
    have h1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    rw [abs_of_nonpos (sub_nonpos.mpr hE_le1)]; linarith
  have hθ_nn : 0 ≤ θ := div_nonneg (norm_nonneg _) ht_pos.le
  have hα_le : ‖α‖ ≤ 1 := (norm_unitDir (norm_pos_iff.mp hxy_pos)).le
  have hvec : ‖(θ * s) • α + (y - z)‖ ≤ ε₀⁻¹ + 2 * R := by
    have hts_prod : θ * s * ‖α‖ ≤ ε₀⁻¹ * 1 * 1 :=
      mul_le_mul (mul_le_mul hθ_hi hs.2.le hs.1.le (inv_nonneg.mpr hε₀.le)) hα_le
        (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hε₀.le) zero_le_one)
    calc ‖(θ * s) • α + (y - z)‖
        ≤ ‖(θ * s) • α‖ + ‖y - z‖ := norm_add_le _ _
      _ ≤ θ * s * ‖α‖ + (‖y‖ + ‖z‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ_nn hs.1.le)]
          exact add_le_add le_rfl (norm_sub_le y z)
      _ ≤ ε₀⁻¹ * 1 * 1 + (R + R) := add_le_add hts_prod (add_le_add hy hz)
      _ = ε₀⁻¹ + 2 * R := by ring
  have hterm2 : |Real.exp (-w) - 1| ≤ ((ε₀⁻¹ + 2 * R) ^ 2 / ε₀) / ‖x - y‖ := calc
    |Real.exp (-w) - 1| ≤ w := h1_sub_E
    _ ≤ (ε₀⁻¹ + 2 * R) ^ 2 / t :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hvec 2)
          ht_pos (by linarith)
    _ = (ε₀⁻¹ + 2 * R) ^ 2 * (1 / t) := by ring
    _ ≤ (ε₀⁻¹ + 2 * R) ^ 2 * ((1 / ε₀) / ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hinv_t (sq_nonneg _)
    _ = _ := by ring
  have hsplit : u ^ ((d : ℝ) / 2) * Real.exp (-w) - 1 =
      (u ^ ((d : ℝ) / 2) - 1) * Real.exp (-w) + (Real.exp (-w) - 1) := by ring
  have hexp_eq : -‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s)) = -w := by dsimp [w]; ring
  rw [hexp_eq, hsplit]
  calc |(u ^ ((d : ℝ) / 2) - 1) * Real.exp (-w) + (Real.exp (-w) - 1)|
      ≤ |(u ^ ((d : ℝ) / 2) - 1) * Real.exp (-w)| + |Real.exp (-w) - 1| := abs_add_le _ _
    _ = |u ^ ((d : ℝ) / 2) - 1| * Real.exp (-w) + |Real.exp (-w) - 1| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos (-w))]
    _ ≤ |u ^ ((d : ℝ) / 2) - 1| * 1 + |Real.exp (-w) - 1| :=
        add_le_add (mul_le_mul_of_nonneg_left hE_le1 (abs_nonneg _)) le_rfl
    _ = |u ^ ((d : ℝ) / 2) - 1| + |Real.exp (-w) - 1| := by rw [mul_one]
    _ ≤ ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) / ε₀) / ‖x - y‖ +
          ((ε₀⁻¹ + 2 * R) ^ 2 / ε₀) / ‖x - y‖ := add_le_add hterm1 hterm2
    _ = _ := by ring

private lemma integrableOn_shortTime_g1_Ioc {d : ℕ} {R M C_K t : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK_meas : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R →
      |K s z y| ≤ C_K * (p0 s (z - y) + 1))
    {x y : Space d} (ht : 2 ≤ t) (hy : ‖y‖ ≤ R) :
    IntegrableOn (fun s => ∫ z, p0 (t - s) (x - z) * v z * shortTimeKernel K s z y)
      (Ioc 0 1) := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  have ht_pos : 0 < t := by linarith
  have hSK := measurable_shortTimeKernel hK_meas
  let B1 : ℝ := (2 * Real.pi * (t / 2)) ^ (-(d : ℝ) / 2) * M * C_K *
    (1 + volume.real (closedBall (0 : Space d) R))
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B1)).mono'
    (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
      (hSK.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      |>.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases hs1 : s = 1
  · subst hs1
    have hnot : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.2
    simp_rw [shortTimeKernel_of_notMem K hnot]
    simp only [mul_zero, integral_zero, norm_zero]
    dsimp only [B1]; positivity
  · have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    have hts : 0 < t - s := by linarith [hs.2]
    have hts_lb : t / 2 ≤ t - s := by linarith [hs.2]
    have hp_le : ∀ z, p0 (t - s) (x - z) ≤ (2 * Real.pi * (t / 2)) ^ (-(d : ℝ) / 2) :=
      fun z => (p0_le_rpow_max hts _).trans <| Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < 2 * Real.pi * (t / 2)) (by gcongr)
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
    let C1 : ℝ := (2 * Real.pi * (t / 2)) ^ (-(d : ℝ) / 2) * M * C_K
    have hg_int : Integrable fun z : Space d =>
        C1 * (p0 s (z - y) + (closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ)) z) :=
      ((integrable_p0_shift hsIoo.1 y).add ((integrableOn_const
        (s := closedBall (0 : Space d) R) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)).const_mul C1
    refine (norm_integral_le_of_norm_le hg_int (ae_of_all _ fun z => ?_)).trans_eq ?_
    · by_cases hz : z ∈ closedBall (0 : Space d) R
      · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [shortTimeKernel_of_mem K hsIoo, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (p0_pos hts _)]
        calc p0 (t - s) (x - z) * |v z| * |K s z y|
            ≤ (2 * Real.pi * (t / 2)) ^ (-(d : ℝ) / 2) * M * (C_K * (p0 s (z - y) + 1)) :=
              mul_le_mul (mul_le_mul (hp_le z) (hvM z) (abs_nonneg _) (by positivity))
                (hK_bd s hsIoo z y hzR hy) (abs_nonneg _) (by positivity)
          _ = _ := by dsimp [C1]; rw [indicator_of_mem hz]; ring
      · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [hv_supp z hzR, mul_zero, zero_mul, norm_zero]
        have := (p0_pos hsIoo.1 (z - y)).le
        have := indicator_nonneg (s := closedBall (0 : Space d) R)
          (fun _ _ => zero_le_one (α := ℝ)) z
        positivity
    · dsimp only [C1, B1]
      rw [integral_const_mul, integral_add (integrable_p0_shift hsIoo.1 y)
          ((integrableOn_const (s := closedBall (0 : Space d) R)
            (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall),
        integral_p0_shift hsIoo.1 y, integral_indicator measurableSet_closedBall,
        setIntegral_const, smul_eq_mul, mul_one]

/-- Short-time Duhamel `B₁` remainder estimate (`\label{ib1}`, `\label{tbb}`, `main.tex` lines
651–665): uniformly for `t ≥ 2`, `θ_min ≤ θ(t, x - y) ≤ ε₀⁻¹`, `‖y‖ ≤ R`, and `‖x - y‖ ≥ X₀`,
the Duhamel integral of `shortTimeKernel K` on `[0, t]` equals
`p₀(t, x - y) * duhamelAmplitude v (shortTimeKernel K) θ α y` up to
`C_rem * p₀(t, x - y) / ‖x - y‖`. -/
theorem duhamel_shortTime_expansion {d : ℕ} {R M C_K θ_min ε₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK_meas : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      K q.1 q.2.1 q.2.2)
    (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R →
      |K s z y| ≤ C_K * (p0 s (z - y) + 1))
    (hθ_min : 0 < θ_min) (hε₀ : 0 < ε₀) :
    ∃ X₀ > 1, ∃ C_rem > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      2 ≤ t → θ_min ≤ velocityParam t (x - y) → velocityParam t (x - y) ≤ ε₀⁻¹ →
      ‖y‖ ≤ R → X₀ ≤ ‖x - y‖ →
      |(∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * shortTimeKernel K s z y) -
          p0 t (x - y) *
            duhamelAmplitude v (shortTimeKernel K) (velocityParam t (x - y)) (unitDir (x - y)) y| ≤
        C_rem * p0 t (x - y) / ‖x - y‖ := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  let KW : ℝ := ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) + (ε₀⁻¹ + 2 * R) ^ 2) / ε₀
  let C_rem : ℝ := KW * Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K *
    (1 + volume.real (closedBall (0 : Space d) R)) + 1
  have hKW_nn : 0 ≤ KW := by dsimp [KW]; positivity
  have hC_pos : 0 < C_rem := by dsimp [C_rem]; positivity
  refine ⟨2, one_lt_two, C_rem, hC_pos, fun {t x y} ht hθ_lo hθ_hi hy hxy => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hx_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  set θ := velocityParam t (x - y); set α := unitDir (x - y)
  have hα : ‖α‖ = 1 := norm_unitDir (sub_ne_zero.mpr hx_ne)
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ_lo
  have hSK := measurable_shortTimeKernel hK_meas
  let g1 : ℝ → ℝ := fun s => ∫ z, p0 (t - s) (x - z) * v z * shortTimeKernel K s z y
  let g2 : ℝ → ℝ := fun s =>
    ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * shortTimeKernel K s z y
  have hg1_Ioc : IntegrableOn g1 (Ioc 0 1) :=
    integrableOn_shortTime_g1_Ioc hv hvM hv_supp hK_meas hCK hK_bd ht hy
  have hg1_eq : (∫ s in (0 : ℝ)..t, g1 s) = ∫ s in Ioc 0 1, g1 s := by
    rw [intervalIntegral.integral_of_le ht_pos.le,
      ← Ioc_union_Ioc_eq_Ioc zero_le_one (by linarith : (1 : ℝ) ≤ t),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg1_Ioc]
    · have h0 : ∫ s in Ioc 1 t, g1 s = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        have hnot : s ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr hs.1.le h.2
        simp [g1, shortTimeKernel_of_notMem K hnot]
      rw [h0, add_zero]
    · exact integrableOn_zero.congr_fun (fun s hs => by
        have hnot : s ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr hs.1.le h.2
        simp [g1, shortTimeKernel_of_notMem K hnot]) measurableSet_Ioc
  have hg2_Ioc : IntegrableOn g2 (Ioc 0 1) := by
    let B2 : ℝ := Real.exp (|θ| * ‖α‖ * (2 * R)) * M * C_K *
      (1 + volume.real (closedBall (0 : Space d) R))
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B2)).mono'
      ((measurable_duhamel_integrand hv hSK θ α y).stronglyMeasurable.integral_prod_right
        |>.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hs1 : s = 1
    · subst hs1
      have hnot : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.2
      dsimp only [g2]; simp_rw [shortTimeKernel_of_notMem K hnot]
      simp only [mul_zero, integral_zero, norm_zero]
      dsimp only [B2]; positivity
    · exact norm_integral_shortTime_slice_le hv hvM hv_supp hK_meas hCK hK_bd hy
        ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
  have hg2_eq : duhamelAmplitude v (shortTimeKernel K) θ α y = ∫ s in Ioc 0 1, g2 s := by
    rw [duhamelAmplitude_def, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg2_Ioc]
    · have h0 : ∫ s in Ioi (1 : ℝ), g2 s = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        have hnot : s ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (mem_Ioi.mp hs).le h.2
        simp [g2, shortTimeKernel_of_notMem K hnot]
      rw [h0, add_zero]
    · exact integrableOn_zero.congr_fun (fun s hs => by
        have hnot : s ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (mem_Ioi.mp hs).le h.2
        simp [g2, shortTimeKernel_of_notMem K hnot]) measurableSet_Ioi
  rw [hg1_eq, hg2_eq, ← integral_const_mul, ← integral_sub hg1_Ioc (hg2_Ioc.const_mul _)]
  let B_diff : ℝ := KW * Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K *
    (1 + volume.real (closedBall (0 : Space d) R)) * p0 t (x - y) / ‖x - y‖
  have hslice_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 1), ‖g1 s - p0 t (x - y) * g2 s‖ ≤ B_diff := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs1 hsIoc
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 (by simpa using hs1)⟩
    have hts : 0 < t - s := by linarith [hs.2]
    have hf1_int : Integrable fun z : Space d => p0 (t - s) (x - z) * v z * K s z y := by
      have hm : Measurable fun z : Space d => p0 (t - s) (x - z) * v z * K s z y :=
        ((measurable_p0_pair.comp (measurable_const.prodMk
          (measurable_const.sub measurable_id))).mul hv).mul
          (hK_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      let Bz : ℝ := (2 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * M * C_K *
        ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1)
      refine ((integrableOn_const (s := closedBall (0 : Space d) R)
        (hs := measure_closedBall_lt_top.ne) (C := Bz)).integrable_indicator
        measurableSet_closedBall).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ closedBall (0 : Space d) R
      · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts _)]
        have hp1 : p0 (t - s) (x - z) ≤ (2 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) :=
          p0_le_rpow_max hts (x - z)
        have hk : |K s z y| ≤ C_K * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) + 1) :=
          (hK_bd s hs z y hzR hy).trans <| mul_le_mul_of_nonneg_left
            (add_le_add_left (p0_le_rpow_max hs.1 _) 1) hCK
        exact (mul_le_mul (mul_le_mul hp1 (hvM z) (abs_nonneg _) (by positivity)) hk
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp [Bz]; ring)
      · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [indicator_of_notMem hz, hv_supp z hzR, mul_zero, zero_mul, norm_zero]
    have hf2_int : Integrable fun z : Space d =>
        Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y := by
      simpa [shortTimeKernel_of_mem K hs] using
        integrable_shortTime_slice hv hvM hv_supp hK_meas hCK hK_bd (θ := θ) (α := α) hy hs
    have hdiff_z : g1 s - p0 t (x - y) * g2 s =
        p0 t (x - y) * ∫ z, ((t / (t - s)) ^ ((d : ℝ) / 2) *
          Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1) *
          (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y) := by
      dsimp only [g1, g2]
      simp_rw [shortTimeKernel_of_mem K hs]
      rw [← integral_const_mul, ← integral_sub hf1_int (hf2_int.const_mul _), ← integral_const_mul]
      congr 1 with z
      have hp := p0_sub_eq_mul_exp ht_pos (by linarith [hs.2]) hx_ne z
      dsimp only at hp
      change p0 (t - s) (x - z) * v z * K s z y - _ = _
      rw [hp, show -(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ +
          ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) =
          -(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ) + -‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))
          by ring, Real.exp_add]
      ring
    rw [Real.norm_eq_abs, hdiff_z, abs_mul, abs_of_pos (p0_pos ht_pos _)]
    let maj_z : Space d → ℝ := fun z =>
      (KW / ‖x - y‖) * (Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K) *
        (p0 s (z - y) + (closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ)) z)
    have hmaj_int : Integrable maj_z := ((integrable_p0_shift hs.1 y).add ((integrableOn_const
      (s := closedBall (0 : Space d) R) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)).const_mul _
    have hpt_z : ∀ z : Space d,
        ‖((t / (t - s)) ^ ((d : ℝ) / 2) *
          Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1) *
          (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y)‖ ≤ maj_z z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : Space d) R
      · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hw := shortTime_weight_bound (d := d) hε₀ ht hs hθ_hi hy hzR hxy_pos
        dsimp only at hw
        have hexp : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
            Real.exp (ε₀⁻¹ * 1 * (2 * R)) := Real.exp_le_exp.mpr <| by
          have h1 : -(θ * ⟪α, y - z⟫_ℝ) ≤ ε₀⁻¹ * 1 * (2 * R) :=
            (neg_le_abs _).trans <| by
              rw [abs_mul, abs_of_nonneg hθ_pos.le]
              have h_inn : |⟪α, y - z⟫_ℝ| ≤ 1 * (2 * R) := calc
                |⟪α, y - z⟫_ℝ| ≤ ‖α‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 * (‖y‖ + ‖z‖) := by rw [hα]; gcongr; exact norm_sub_le y z
                _ ≤ 1 * (2 * R) := by gcongr; linarith
              exact (mul_le_mul hθ_hi h_inn (abs_nonneg _) (by positivity)).trans_eq (by ring)
          linarith [mul_nonneg (sq_nonneg θ) hs.1.le]
        have hf2 : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| * |K s z y| ≤
            Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K * (p0 s (z - y) + 1) := by
          calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| * |K s z y|
              ≤ Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * (C_K * (p0 s (z - y) + 1)) :=
                mul_le_mul (mul_le_mul hexp (hvM z) (abs_nonneg _) (Real.exp_pos _).le)
                  (hK_bd s hs z y hzR hy) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
            _ = _ := by ring
        refine (mul_le_mul hw hf2 (by positivity) (by positivity)).trans_eq ?_
        dsimp only [maj_z]; rw [indicator_of_mem hz]; ring
      · have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [hv_supp z hzR, mul_zero, zero_mul, mul_zero, norm_zero]
        have := (p0_pos hs.1 (z - y)).le
        have := indicator_nonneg (s := closedBall (0 : Space d) R)
          (fun _ _ => zero_le_one (α := ℝ)) z
        dsimp only [maj_z]; positivity
    have hint_z := norm_integral_le_of_norm_le hmaj_int (ae_of_all _ hpt_z)
    rw [Real.norm_eq_abs] at hint_z
    refine (mul_le_mul_of_nonneg_left hint_z (p0_pos ht_pos _).le).trans_eq ?_
    dsimp only [maj_z, B_diff]
    rw [integral_const_mul, integral_add (integrable_p0_shift hs.1 y) ((integrableOn_const
      (s := closedBall (0 : Space d) R) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall),
      integral_p0_shift hs.1 y, integral_indicator measurableSet_closedBall, setIntegral_const,
      smul_eq_mul, mul_one]
    ring
  have hbd := norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := B_diff)) hslice_ae
  rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
    smul_eq_mul, one_mul] at hbd
  refine hbd.trans ?_
  dsimp only [B_diff, C_rem]
  have hp_nn : 0 ≤ p0 t (x - y) / ‖x - y‖ := div_nonneg (p0_pos ht_pos _).le hxy_pos.le
  calc KW * Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K *
        (1 + volume.real (closedBall (0 : Space d) R)) * p0 t (x - y) / ‖x - y‖
      = (KW * Real.exp (ε₀⁻¹ * 1 * (2 * R)) * M * C_K *
          (1 + volume.real (closedBall (0 : Space d) R))) * (p0 t (x - y) / ‖x - y‖) := by ring
    _ ≤ C_rem * (p0 t (x - y) / ‖x - y‖) := by gcongr; linarith
    _ = C_rem * p0 t (x - y) / ‖x - y‖ := by ring

end Papers.arxiv_2106_13307
