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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2106_13307.ExteriorDuhamel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Large-`θ` Asymptotics of the Exterior Amplitude (`\label{asa}`)

Formalizes the uniform large-`θ` asymptotic expansions (`\label{asa}`, `main.tex` lines 183–188,
574–603) of `exteriorAmplitude v θ α y - 1` for compactly supported `C⁰`, `C¹`, and `C²`
potentials `v`:

* `exteriorAmplitude_largeTheta_c0` (`o(θ⁻¹)` remainder)
* `exteriorAmplitude_largeTheta_c1` (`o(θ^{-3/2})` remainder)
* `exteriorAmplitude_largeTheta_c2` (`O(θ⁻²)` remainder)

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Gaussian Moment, Rescaling, and Support Helpers -/

private lemma integral_Ioi_exp_neg_mul {a b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi a, Real.exp (-b * s) = Real.exp (-b * a) / b := by
  have htend : Tendsto (fun s : ℝ => -Real.exp (-b * s) / b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -b * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg.div_const b
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (g := fun s => -Real.exp (-b * s) / b) (g' := fun s => Real.exp (-b * s))
    (fun s _ => (((hasDerivAt_id s).const_mul (-b)).exp.neg).div_const b |>.congr_deriv
      (by dsimp only [id]; field_simp))
    (fun s _ => (Real.exp_pos _).le) htend
  rw [hint]; ring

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

private lemma exp_mul_p0_eq_p0_shift {d : ℕ} {s θ : ℝ} (hs : 0 < s)
    {α : Space d} (hα : ‖α‖ = 1) (y z : Space d) :
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y) =
      p0 s (z - (y + (θ * s) • α)) := by
  rw [p0_eq, p0_eq, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  have hsq := shifted_gaussian_square_completion (θ := θ) hs.ne' hα y z
  have hn1 : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  have hn2 : ‖z - (y + (θ * s) • α)‖ = ‖(θ * s) • α + (y - z)‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [hn1, hn2, neg_div]; linarith only [hsq]

private lemma integral_change_of_vars_shift_sqrt {d : ℕ} {s : ℝ} (hs : 0 < s)
    (a : Space d) (f : Space d → ℝ) :
    ∫ z : Space d, f z = s ^ ((d : ℝ) / 2) * ∫ u : Space d, f (a + Real.sqrt s • u) := by
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : ∫ z : Space d, f z = ∫ w : Space d, f (a + w) :=
    (integral_add_left_eq_self f a).symm
  let φ : Space d → ℝ := fun u => f (a + Real.sqrt s • u)
  have h2 : ∫ w : Space d, f (a + w) = ∫ w : Space d, φ ((Real.sqrt s)⁻¹ • w) := by
    congr 1 with w; simp [φ, smul_inv_smul₀ hsr.ne']
  have h3 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Space d))) φ hsr.le
  rw [h1, h2, h3, finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring

private lemma p0_shift_sqrt_mul {d : ℕ} {s : ℝ} (hs : 0 < s) (u : Space d) :
    s ^ ((d : ℝ) / 2) * p0 s (Real.sqrt s • u) = p0 1 u := by
  rw [p0_eq, p0_eq, Real.mul_rpow (by positivity) hs.le, mul_one,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs.le]
  have hmul : s ^ ((d : ℝ) / 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    have hpos : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
    rw [neg_div, Real.rpow_neg hs.le, mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one]
  calc s ^ ((d : ℝ) / 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(s * ‖u‖ ^ 2) / (2 * s)))
      = (s ^ ((d : ℝ) / 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2))) *
          Real.exp (-(s * ‖u‖ ^ 2) / (2 * s)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * 1)) := by
        rw [hmul]; congr 2; field_simp

private lemma integrable_p0_one_mul_norm_pow {d : ℕ} (k : ℕ) :
    Integrable fun u : Space d => p0 1 u * ‖u‖ ^ k := by
  refine (TauCeti.integrable_norm_rpow_mul_heatKernel (E := Space d) (by norm_num : (0 : ℝ) < 1 / 2)
    (α := (k : ℝ)) (Nat.cast_nonneg k)).congr (ae_of_all _ fun u => ?_)
  dsimp only; rw [p0_def, mul_comm (TauCeti.heatKernel _ u), Real.rpow_natCast]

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

private lemma bounded_of_continuous_support {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} {f : Space d → F} (hf : Continuous f) (hsupp : ∀ z, R < ‖z‖ → f z = 0) :
    ∃ M ≥ 0, ∀ z, ‖f z‖ ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) R).bddAbove_image hf.norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · exact (hB ⟨z, by simpa [mem_closedBall, dist_zero_right] using hz, rfl⟩).trans
      (le_max_left _ _)
  · push Not at hz; rw [hsupp z hz, norm_zero]; exact le_max_right _ _

private lemma fderiv_eq_zero_of_support {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} {f : Space d → F} (hsupp : ∀ z, R < ‖z‖ → f z = 0)
    {z : Space d} (hz : R < ‖z‖) :
    fderiv ℝ f z = 0 := by
  have hmem : {w : Space d | R < ‖w‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hz
  have hev : f =ᶠ[𝓝 z] fun _ => (0 : F) :=
    Filter.Eventually.mono hmem fun w hw => hsupp w hw
  exact ((hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq hev).fderiv

/-! ### Part 2: Dyson–Volterra Large-`θ` Splitting and Rescaling -/

private noncomputable def dysonTermPos {d : ℕ} (v : Space d → ℝ) :
    ℕ → ℝ → Space d → Space d → ℝ
  | 0, s, x, y => if 0 < s then p0 s (x - y) else 0
  | n + 1, s, x, y =>
      if 0 < s then ∫ u in Ioc 0 s, ∫ z, p0 (s - u) (x - z) * v z * dysonTermPos v n u z y else 0

private lemma dysonTermPos_eq_of_pos {d : ℕ} (v : Space d → ℝ) :
    ∀ (n : ℕ) {s : ℝ} (_hs : 0 < s) (x y : Space d), dysonTermPos v n s x y = dysonTerm v n s x y
  | 0, _, hs, x, y => by simp [dysonTermPos, hs, dysonTerm_zero]
  | n + 1, _, hs, x, y => by
      simp only [dysonTermPos, ite_eq_left_iff.mpr fun h => (h hs).elim,
        dysonTerm_succ, intervalIntegral.integral_of_le hs.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      congr 1 with z; rw [dysonTermPos_eq_of_pos v n hu.1 z y]

private lemma measurable_dysonTermPos {d : ℕ} {v : Space d → ℝ} (hv : Measurable v) :
    ∀ n : ℕ, Measurable fun q : ℝ × Space d × Space d => dysonTermPos v n q.1 q.2.1 q.2.2
  | 0 => by
      have hm : Measurable fun q : ℝ × Space d × Space d => p0 q.1 (q.2.1 - q.2.2) :=
        measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd))
      have heq : (fun q : ℝ × Space d × Space d => dysonTermPos v 0 q.1 q.2.1 q.2.2) =
          ({q : ℝ × Space d × Space d | 0 < q.1}).indicator
            (fun q => p0 q.1 (q.2.1 - q.2.2)) := by
        ext q; by_cases h : 0 < q.1 <;> simp [dysonTermPos, h]
      rw [heq]; exact hm.indicator (measurableSet_lt measurable_const measurable_fst)
  | n + 1 => by
      have ih := measurable_dysonTermPos hv n
      let F : (ℝ × Space d × Space d) × ℝ → Space d → ℝ := fun qs z =>
        p0 (qs.1.1 - qs.2) (qs.1.2.1 - z) * v z * dysonTermPos v n qs.2 z qs.1.2.2
      have hF : Measurable F.uncurry := by
        have h1 : Measurable fun p : ((ℝ × Space d × Space d) × ℝ) × Space d =>
            p0 (p.1.1.1 - p.1.2) (p.1.1.2.1 - p.2) :=
          measurable_p0_pair.comp ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk
            (measurable_fst.fst.snd.fst.sub measurable_snd))
        have h2 : Measurable fun p : ((ℝ × Space d × Space d) × ℝ) × Space d => v p.2 :=
          hv.comp measurable_snd
        have h3 : Measurable fun p : ((ℝ × Space d × Space d) × ℝ) × Space d =>
            dysonTermPos v n p.1.2 p.2 p.1.1.2.2 :=
          ih.comp (measurable_fst.snd.prodMk
            (measurable_snd.prodMk measurable_fst.fst.snd.snd))
        exact (h1.mul h2).mul h3
      have hIntZ :=
        (hF.stronglyMeasurable.integral_prod_right (ν := (volume : Measure (Space d)))).measurable
      let Spos : Set ((ℝ × Space d × Space d) × ℝ) := {qs | 0 < qs.2 ∧ qs.2 ≤ qs.1.1}
      have hSpos : MeasurableSet Spos :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
      let G : (ℝ × Space d × Space d) → ℝ → ℝ := fun q u =>
        Spos.indicator (fun qs => ∫ z, F qs z) (q, u)
      have hG : Measurable G.uncurry := hIntZ.indicator hSpos
      have hIntU : Measurable fun q : ℝ × Space d × Space d => ∫ u, G q u :=
        (hG.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))).measurable
      rw [show (fun q : ℝ × Space d × Space d => dysonTermPos v (n + 1) q.1 q.2.1 q.2.2) =
          fun q => ∫ u, G q u from funext fun q => by
        dsimp only [G]
        by_cases hq : 0 < q.1
        · dsimp only [dysonTermPos]
          rw [ite_eq_left_iff.mpr fun h => (h hq).elim, ← integral_indicator measurableSet_Ioc]
          congr 1 with u
        · dsimp only [dysonTermPos]
          rw [ite_eq_right_iff.mpr fun h => (hq h).elim]
          have h0 : (fun u : ℝ => Spos.indicator (fun qs => ∫ z, F qs z) (q, u)) = fun _ => 0 := by
            ext u; simp only [Spos, indicator_apply, mem_ofPred_eq, ite_eq_right_iff]
            intro ⟨h1, h2⟩; exfalso; linarith
          simp [h0]]
      exact hIntU

private noncomputable def dysonKernelPos {d : ℕ} (v : Space d → ℝ) (s : ℝ)
    (x y : Space d) : ℝ :=
  ∑' n : ℕ, dysonTermPos v n s x y

private lemma dysonKernelPos_eq_of_pos {d : ℕ} (v : Space d → ℝ) {s : ℝ} (hs : 0 < s)
    (x y : Space d) : dysonKernelPos v s x y = dysonKernel v s x y := by
  dsimp only [dysonKernelPos]
  rw [dysonKernel_def]
  congr 1 with n; exact dysonTermPos_eq_of_pos v n hs x y

private lemma measurable_dysonKernelPos {d : ℕ} {v : Space d → ℝ} (hv : Measurable v) :
    Measurable fun q : ℝ × Space d × Space d => dysonKernelPos v q.1 q.2.1 q.2.2 :=
  Measurable.tsum fun n => measurable_dysonTermPos hv n

private lemma dyson_slice_abs_le {d : ℕ} {R M θ s : ℝ} {v : Space d → ℝ}
    (hM : 0 ≤ M) (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hθ : 0 ≤ θ) {α y : Space d} (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) (hs : 0 < s) :
    |∫ z : Space d,
        Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y| ≤
      M * Real.exp (2 * R * θ + (M - θ ^ 2 / 2) * s) := by
  let B : ℝ := M * Real.exp (2 * R * θ + (M - θ ^ 2 / 2) * s)
  have hdom : ∀ z : Space d,
      ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖ ≤
        B * p0 s (z - y) := fun z => by
    by_cases hz : ‖z‖ ≤ R
    · rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h_in : -(θ * ⟪α, y - z⟫_ℝ) ≤ 2 * R * θ := by
        have h1 : |⟪α, y - z⟫_ℝ| ≤ 2 * R := calc
          |⟪α, y - z⟫_ℝ| ≤ ‖α‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖y‖ + ‖z‖) := by rw [hα]; gcongr; exact norm_sub_le y z
          _ ≤ 2 * R := by linarith
        linarith [mul_le_mul_of_nonneg_left
          (show -⟪α, y - z⟫_ℝ ≤ 2 * R by linarith [(abs_le.mp h1).1]) hθ]
      have hexp : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
          Real.exp (2 * R * θ - θ ^ 2 / 2 * s) := Real.exp_le_exp.mpr (by linarith)
      have hk := abs_dysonKernel_le_exp_mul_p0 hv hM hvM hs z y
      calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * (|v z| * |dysonKernel v s z y|)
          ≤ Real.exp (2 * R * θ - θ ^ 2 / 2 * s) * (M * (Real.exp (M * s) * p0 s (z - y))) :=
            mul_le_mul hexp (mul_le_mul (hvM z) hk (abs_nonneg _) hM) (by positivity)
              (Real.exp_pos _).le
        _ = B * p0 s (z - y) := by
            dsimp [B]; rw [show 2 * R * θ + (M - θ ^ 2 / 2) * s =
              (2 * R * θ - θ ^ 2 / 2 * s) + M * s by ring, Real.exp_add]; ring
    · push Not at hz; rw [hv_supp z hz, mul_zero, zero_mul, norm_zero]
      have h1 : 0 ≤ p0 s (z - y) := (p0_pos hs (z - y)).le
      have h2 : 0 ≤ B := by dsimp [B]; positivity
      positivity
  have hle := norm_integral_le_of_norm_le ((integrable_p0_shift hs y).const_mul B)
    (ae_of_all _ hdom)
  rwa [Real.norm_eq_abs, integral_const_mul, integral_p0_shift hs y, mul_one] at hle

private lemma integrable_g0_slice {d : ℕ} {M θ s : ℝ} {v : Space d → ℝ}
    (hv : Measurable v) (hvM : ∀ z, |v z| ≤ M) (hs : 0 < s)
    {α y : Space d} (hα : ‖α‖ = 1) :
    Integrable fun z : Space d =>
      Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y) := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  have hp0_m : Measurable fun q : ℝ × Space d × Space d =>
      (fun a b c => p0 a (b - c)) q.1 q.2.1 q.2.2 :=
    measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd))
  have hm : Measurable fun z : Space d =>
      Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y) :=
    (measurable_duhamel_integrand hv (K := fun a b c => p0 a (b - c)) hp0_m θ α y).comp
      (measurable_const (a := s).prodMk measurable_id)
  refine ((integrable_p0_shift hs (y + (θ * s) • α)).const_mul M).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (p0_pos hs _)]
  calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| * p0 s (z - y)
      ≤ M * (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) := by
        have hp : 0 ≤ Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y) :=
          mul_nonneg (Real.exp_pos _).le (p0_pos hs _).le
        have := mul_le_mul_of_nonneg_right (hvM z) hp; linarith
    _ = M * p0 s (z - (y + (θ * s) • α)) := by rw [exp_mul_p0_eq_p0_shift hs hα y z]

private lemma g0_slice_eq_integral_u {d : ℕ} {θ s : ℝ} (hs : 0 < s)
    {α : Space d} (hα : ‖α‖ = 1) (y : Space d) (v : Space d → ℝ) :
    (∫ z : Space d, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y)) =
      ∫ u : Space d, p0 1 u * v (y + (θ * s) • α + Real.sqrt s • u) := by
  have heq : (fun z : Space d =>
      Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y)) =
      fun z => v z * p0 s (z - (y + (θ * s) • α)) := by
    ext z
    calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y)
        = v z * (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) := by ring
      _ = v z * p0 s (z - (y + (θ * s) • α)) := by rw [exp_mul_p0_eq_p0_shift hs hα y z]
  rw [heq, integral_change_of_vars_shift_sqrt hs (y + (θ * s) • α)
    (fun z => v z * p0 s (z - (y + (θ * s) • α))), ← integral_const_mul]
  congr 1 with u
  rw [add_sub_cancel_left, ← mul_assoc, mul_comm (s ^ ((d : ℝ) / 2)), mul_assoc,
    p0_shift_sqrt_mul hs u, mul_comm]

private lemma exteriorAmplitude_sub_one_sub_main_le {d : ℕ} {R M : ℝ}
    {v : Space d → ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hv_cont : Continuous v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0) :
    let Θ₀ : ℝ := max (8 * R + 1) (Real.sqrt (8 * M) + 1)
    let C_err : ℝ := (8 / 3 : ℝ) * M + Real.exp M * M ^ 2 * (8 * R + 1) ^ 2 / 2
    ∀ {θ : ℝ} {α y : Space d}, Θ₀ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Ioi (0 : ℝ), v (y + s • α)| ≤
        C_err / θ ^ 2 +
          θ⁻¹ * |∫ r in Ioc 0 (8 * R + 1), ∫ u : Space d,
            p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))| := by
  intro Θ₀ C_err θ α y hθ hα hy
  have hv_meas : Measurable v := hv_cont.measurable
  have hθ_ge1 : 8 * R + 1 ≤ θ := (le_max_left _ _).trans hθ
  have hθ_ge2 : Real.sqrt (8 * M) + 1 ≤ θ := (le_max_right _ _).trans hθ
  have hθ_pos : 0 < θ := by linarith
  have hM_le : M ≤ θ ^ 2 / 8 := by
    have hsq : 8 * M ≤ Real.sqrt (8 * M) ^ 2 := (Real.sq_sqrt (by positivity)).ge
    nlinarith [Real.sqrt_nonneg (8 * M)]
  set L : ℝ := 8 * R + 1
  set γ : ℝ := L / θ
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hγ_pos : 0 < γ := div_pos hL_pos hθ_pos
  have hγ_le1 : γ ≤ 1 := (div_le_one hθ_pos).mpr hθ_ge1
  let g : ℝ → ℝ := fun s =>
    ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y
  let gPos : ℝ → ℝ := fun s =>
    ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernelPos v s z y
  let g₀ : ℝ → ℝ := fun s =>
    ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * p0 s (z - y)
  have hgPos_meas : Measurable gPos :=
    (measurable_duhamel_integrand hv_meas (measurable_dysonKernelPos hv_meas) θ α y
      |>.stronglyMeasurable.integral_prod_right.measurable)
  have hg_ae_eq : g =ᵐ[volume.restrict (Ioi 0)] gPos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp only [g, gPos]; simp_rw [dysonKernelPos_eq_of_pos v hs]
  have hg_asm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hgPos_meas.aestronglyMeasurable.congr hg_ae_eq.symm
  let b : ℝ := (3 / 8 : ℝ) * θ ^ 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hg_Ioi : IntegrableOn g (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 hb_pos).const_mul (M * Real.exp (2 * R * θ))).mono'
      hg_asm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    refine (dyson_slice_abs_le hM hv_meas hvM hv_supp hθ_pos.le hα hy hs).trans ?_
    have hexp_s : (M - θ ^ 2 / 2) * s ≤ -b * s :=
      mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (le_of_lt hs)
    calc M * Real.exp (2 * R * θ + (M - θ ^ 2 / 2) * s)
        = M * Real.exp (2 * R * θ) * Real.exp ((M - θ ^ 2 / 2) * s) := by
          rw [Real.exp_add, ← mul_assoc]
      _ ≤ M * Real.exp (2 * R * θ) * Real.exp (-b * s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (by positivity)
  have hsplit_ext : exteriorAmplitude v θ α y - 1 =
      (∫ s in Ioc 0 γ, g s) + (∫ s in Ioi γ, g s) := by
    rw [exteriorAmplitude_def, add_sub_cancel_left, duhamelAmplitude_def,
      ← Ioc_union_Ioi_eq_Ioi hγ_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_Ioi.mono_set Ioc_subset_Ioi_self) (hg_Ioi.mono_set (Ioi_subset_Ioi hγ_pos.le))]
  have hI2_bd : |∫ s in Ioi γ, g s| ≤ (8 / 3 : ℝ) * M / θ ^ 2 := by
    have hle := norm_integral_le_of_norm_le
      ((exp_neg_integrableOn_Ioi γ hb_pos).const_mul (M * Real.exp (2 * R * θ)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        rw [Real.norm_eq_abs]
        refine (dyson_slice_abs_le hM hv_meas hvM hv_supp hθ_pos.le hα hy
          (hγ_pos.trans hs)).trans ?_
        have hexp_s : (M - θ ^ 2 / 2) * s ≤ -b * s :=
          mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (hγ_pos.trans hs).le
        calc M * Real.exp (2 * R * θ + (M - θ ^ 2 / 2) * s)
            = M * Real.exp (2 * R * θ) * Real.exp ((M - θ ^ 2 / 2) * s) := by
              rw [Real.exp_add, ← mul_assoc]
          _ ≤ M * Real.exp (2 * R * θ) * Real.exp (-b * s) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (by positivity))
    rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul hb_pos] at hle
    have hexp_γ : Real.exp (2 * R * θ) * Real.exp (-b * γ) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hprod : b * γ = (3 / 8 : ℝ) * θ * L := by dsimp [b, γ]; field_simp
      rw [neg_mul, hprod]; dsimp [L]; nlinarith
    calc |∫ s in Ioi γ, g s|
        ≤ M * Real.exp (2 * R * θ) * (Real.exp (-b * γ) / b) := hle
      _ = M * (Real.exp (2 * R * θ) * Real.exp (-b * γ)) / b := by ring
      _ ≤ M * 1 / b := by gcongr
      _ = (8 / 3 : ℝ) * M / θ ^ 2 := by dsimp [b]; field_simp
  let h_r : ℝ → ℝ := fun r => ∫ u : Space d, p0 1 u * v (y + r • α + Real.sqrt (r / θ) • u)
  have hh_r_meas : Measurable h_r := by
    have hm_pair : Measurable fun p : ℝ × Space d =>
        p0 1 p.2 * v (y + p.1 • α + Real.sqrt (p.1 / θ) • p.2) := by
      have h1 : Measurable fun p : ℝ × Space d => p0 1 p.2 :=
        measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_snd)
      have h2 : Continuous fun p : ℝ × Space d => y + p.1 • α + Real.sqrt (p.1 / θ) • p.2 :=
        (continuous_const.add (continuous_fst.smul continuous_const)).add
          ((Real.continuous_sqrt.comp (continuous_fst.div_const θ)).smul continuous_snd)
      exact h1.mul (hv_cont.measurable.comp h2.measurable)
    exact hm_pair.stronglyMeasurable.integral_prod_right.measurable
  have hh_r_bd : ∀ r : ℝ, |h_r r| ≤ M := fun r => by
    have hdom : ∀ u : Space d, ‖p0 1 u * v (y + r • α + Real.sqrt (r / θ) • u)‖ ≤
        M * p0 1 (u - 0) := fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u), sub_zero]
      exact (mul_le_mul_of_nonneg_left (hvM _) (p0_pos zero_lt_one u).le).trans_eq (by ring)
    have hle := norm_integral_le_of_norm_le ((integrable_p0_shift zero_lt_one 0).const_mul M)
      (ae_of_all _ hdom)
    rwa [Real.norm_eq_abs, integral_const_mul, integral_sub_right_eq_self (f := p0 1) 0,
      integral_p0 zero_lt_one, mul_one] at hle
  have hg₀_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 γ), g₀ s = h_r (θ * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [g₀, h_r]
    rw [g0_slice_eq_integral_u hs.1 hα y v]
    congr 1 with u; rw [show θ * s / θ = s by field_simp]
  have hg₀_Ioc : IntegrableOn g₀ (Ioc 0 γ) := by
    have hcomp : IntegrableOn (fun s => h_r (θ * s)) (Ioc 0 γ) :=
      (integrableOn_const (s := Ioc 0 γ) (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
        (hh_r_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ => hh_r_bd _)
    exact hcomp.congr_fun_ae (hg₀_ae.mono fun _ h => h.symm)
  have hI1_sub : |(∫ s in Ioc 0 γ, g s) - (∫ s in Ioc 0 γ, g₀ s)| ≤
      Real.exp M * M ^ 2 * L ^ 2 / 2 / θ ^ 2 := by
    have hsub : (∫ s in Ioc 0 γ, g s) - (∫ s in Ioc 0 γ, g₀ s) =
        ∫ s in Ioc 0 γ, (g s - g₀ s) :=
      (integral_sub (hg_Ioi.mono_set Ioc_subset_Ioi_self) hg₀_Ioc).symm
    rw [hsub]
    have hslice : ∀ᵐ s ∂volume.restrict (Ioc 0 γ), ‖g s - g₀ s‖ ≤ Real.exp M * M ^ 2 * s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs1 : s ≤ 1 := hs.2.trans hγ_le1
      have hf1 : Integrable fun z : Space d =>
          Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y := by
        have hm : Measurable fun z : Space d =>
            Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernelPos v s z y :=
          (measurable_duhamel_integrand hv_meas (measurable_dysonKernelPos hv_meas) θ α y).comp
            (measurable_const (a := s).prodMk measurable_id)
        have hm' : Measurable fun z : Space d =>
            Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y := by
          simpa only [dysonKernelPos_eq_of_pos v hs.1] using hm
        let B : ℝ := M * Real.exp (2 * R * θ + (M - θ ^ 2 / 2) * s)
        refine ((integrable_p0_shift hs.1 y).const_mul B).mono' hm'.aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        by_cases hz : ‖z‖ ≤ R
        · rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h_in : -(θ * ⟪α, y - z⟫_ℝ) ≤ 2 * R * θ := by
            have h1 : |⟪α, y - z⟫_ℝ| ≤ 2 * R := calc
              |⟪α, y - z⟫_ℝ| ≤ ‖α‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (‖y‖ + ‖z‖) := by rw [hα]; gcongr; exact norm_sub_le y z
              _ ≤ 2 * R := by linarith
            linarith [mul_le_mul_of_nonneg_left
              (show -⟪α, y - z⟫_ℝ ≤ 2 * R by linarith [(abs_le.mp h1).1]) hθ_pos.le]
          have hexp : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
              Real.exp (2 * R * θ - θ ^ 2 / 2 * s) := Real.exp_le_exp.mpr (by linarith)
          have hk := abs_dysonKernel_le_exp_mul_p0 hv_meas hM hvM hs.1 z y
          calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * (|v z| * |dysonKernel v s z y|)
              ≤ Real.exp (2 * R * θ - θ ^ 2 / 2 * s) * (M * (Real.exp (M * s) * p0 s (z - y))) :=
                mul_le_mul hexp (mul_le_mul (hvM z) hk (abs_nonneg _) hM) (by positivity)
                  (Real.exp_pos _).le
            _ = B * p0 s (z - y) := by
                dsimp [B]; rw [show 2 * R * θ + (M - θ ^ 2 / 2) * s =
                  (2 * R * θ - θ ^ 2 / 2 * s) + M * s by ring, Real.exp_add]; ring
        · push Not at hz; rw [hv_supp z hz, mul_zero, zero_mul, norm_zero]
          have h1 : 0 ≤ p0 s (z - y) := (p0_pos hs.1 (z - y)).le
          have h2 : 0 ≤ B := by dsimp [B]; positivity
          positivity
      have hf2 := integrable_g0_slice hv_meas hvM hs.1 hα (θ := θ) (y := y)
      rw [Real.norm_eq_abs, show g s - g₀ s = ∫ z : Space d,
          Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z *
            (dysonKernel v s z y - p0 s (z - y)) by
          dsimp only [g, g₀]; rw [← integral_sub hf1 hf2]; congr 1 with z; ring]
      have hdom_z : ∀ z : Space d,
          ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z *
            (dysonKernel v s z y - p0 s (z - y))‖ ≤
          (Real.exp M * M ^ 2 * s) * p0 s (z - (y + (θ * s) • α)) := by
        intro z
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hk := abs_dysonKernel_sub_p0_le_shortTime hv_meas hM hvM hs.1 hs1 z y
        calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z| *
              |dysonKernel v s z y - p0 s (z - y)|
            ≤ Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * M *
                (Real.exp M * M * s * p0 s (z - y)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hvM z) (Real.exp_pos _).le) hk
                (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
          _ = (Real.exp M * M ^ 2 * s) *
                (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) := by ring
          _ = (Real.exp M * M ^ 2 * s) * p0 s (z - (y + (θ * s) • α)) := by
              rw [exp_mul_p0_eq_p0_shift hs.1 hα y z]
      refine (norm_integral_le_of_norm_le ((integrable_p0_shift hs.1 _).const_mul _)
        (ae_of_all _ hdom_z)).trans_eq ?_
      rw [integral_const_mul, integral_p0_shift hs.1 _, mul_one]
    have hint_s : IntegrableOn (fun s : ℝ => Real.exp M * M ^ 2 * s) (Ioc 0 γ) :=
      (continuous_const.mul continuous_id).integrableOn_Ioc
    have hle := norm_integral_le_of_norm_le hint_s hslice
    have hrhs : ∫ s in Ioc 0 γ, Real.exp M * M ^ 2 * s =
        Real.exp M * M ^ 2 * γ ^ 2 / 2 := by
      rw [← intervalIntegral.integral_of_le hγ_pos.le,
        intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    rw [Real.norm_eq_abs, hrhs] at hle
    refine hle.trans_eq ?_
    dsimp only [γ]; ring
  have hg₀_rescale : (∫ s in Ioc 0 γ, g₀ s) = θ⁻¹ * ∫ r in Ioc 0 L, h_r r := by
    have hg₀_eq : ∫ s in Ioc 0 γ, g₀ s = ∫ s in Ioc 0 γ, h_r (θ * s) :=
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hg₀_ae)
    rw [hg₀_eq, ← intervalIntegral.integral_of_le hγ_pos.le,
      intervalIntegral.integral_comp_mul_left h_r hθ_pos.ne',
      mul_zero, show θ * γ = L by dsimp [γ]; field_simp,
      intervalIntegral.integral_of_le hL_pos.le, smul_eq_mul]
  have hray_vanish : ∀ r : ℝ, L < r → v (y + r • α) = 0 := fun r hr => by
    apply hv_supp
    have hr2 : 2 * R < r := by dsimp [L] at hr; linarith
    have htri : ‖r • α‖ ≤ ‖y + r • α‖ + ‖y‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (y + r • α) y
    have hnorm : ‖r • α‖ = r := by
      rw [norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hray_Ioc : IntegrableOn (fun r => v (y + r • α)) (Ioc 0 L) :=
    (hv_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Ioc
  have hray_eq : (∫ s in Ioi (0 : ℝ), v (y + s • α)) = ∫ r in Ioc 0 L, v (y + r • α) := by
    rw [← Ioc_union_Ioi_eq_Ioi hL_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hray_Ioc]
    · have h0 : ∫ r in Ioi L, v (y + r • α) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
        hray_vanish r hr
      rw [h0, add_zero]
    · exact integrableOn_zero.congr_fun (fun r hr => (hray_vanish r hr).symm) measurableSet_Ioi
  have hh_r_Ioc : IntegrableOn h_r (Ioc 0 L) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      hh_r_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ => hh_r_bd r)
  have hmain_eq : (∫ r in Ioc 0 L, h_r r) - ∫ s in Ioi (0 : ℝ), v (y + s • α) =
      ∫ r in Ioc 0 L, ∫ u : Space d,
        p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α)) := by
    rw [hray_eq, ← integral_sub hh_r_Ioc hray_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    have hc1 : Continuous fun u : Space d => y + r • α + Real.sqrt (r / θ) • u :=
      continuous_const.add (continuous_const_smul _)
    have hm1 : Measurable fun u : Space d => p0 1 u * v (y + r • α + Real.sqrt (r / θ) • u) :=
      (measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
        (hv_cont.measurable.comp hc1.measurable)
    have hi1 : Integrable fun u : Space d => p0 1 u * v (y + r • α + Real.sqrt (r / θ) • u) :=
      ((integrable_p0_shift zero_lt_one 0).const_mul M).mono' hm1.aestronglyMeasurable
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u), sub_zero]
          exact (mul_le_mul_of_nonneg_left (hvM _) (p0_pos zero_lt_one u).le).trans_eq (by ring))
    have hi2 : Integrable fun u : Space d => p0 1 u * v (y + r • α) :=
      (integrable_p0_shift zero_lt_one 0).congr (ae_of_all _ fun u => by simp) |>.mul_const _
    have hv_eq : v (y + r • α) = ∫ u : Space d, p0 1 u * v (y + r • α) := by
      rw [integral_mul_const, integral_p0 zero_lt_one, one_mul]
    dsimp only [h_r]
    conv_lhs => rw [hv_eq, ← integral_sub hi1 hi2]
    congr 1 with u; ring
  have hcomb : exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Ioi (0 : ℝ), v (y + s • α) =
      (∫ s in Ioi γ, g s) + ((∫ s in Ioc 0 γ, g s) - ∫ s in Ioc 0 γ, g₀ s) +
        θ⁻¹ * ((∫ r in Ioc 0 L, h_r r) - ∫ s in Ioi (0 : ℝ), v (y + s • α)) := by
    rw [hsplit_ext, hg₀_rescale]; ring
  rw [hcomb, hmain_eq]
  calc |(∫ s in Ioi γ, g s) + ((∫ s in Ioc 0 γ, g s) - ∫ s in Ioc 0 γ, g₀ s) +
        θ⁻¹ * ∫ r in Ioc 0 L, ∫ u : Space d,
          p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))|
      ≤ |∫ s in Ioi γ, g s| + |(∫ s in Ioc 0 γ, g s) - ∫ s in Ioc 0 γ, g₀ s| +
          |θ⁻¹ * ∫ r in Ioc 0 L, ∫ u : Space d,
            p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (8 / 3 : ℝ) * M / θ ^ 2 + Real.exp M * M ^ 2 * L ^ 2 / 2 / θ ^ 2 +
          θ⁻¹ * |∫ r in Ioc 0 L, ∫ u : Space d,
            p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hθ_pos)]
        exact add_le_add (add_le_add hI2_bd hI1_sub) le_rfl
    _ = _ := by dsimp [C_err, L]; ring

/-! ### Part 3: Large-`θ` Asymptotics for `C⁰`, `C¹`, and `C²` Potentials (`\label{asa}`) -/

private lemma integral_p0_one_mul_clm_eq_zero {d : ℕ} (L : Space d →L[ℝ] ℝ) :
    ∫ u : Space d, p0 1 u * L u = 0 := by
  let f : Space d → ℝ := fun u => p0 1 u * L u
  have hf_neg : ∀ u : Space d, f (-u) = -f u := fun u => by
    dsimp only [f]
    rw [p0_eq, p0_eq, norm_neg, L.map_neg]; ring
  have h1 : ∫ u : Space d, f (-u) = ∫ u : Space d, f u :=
    MeasureTheory.integral_neg_eq_self f volume
  have h2 : ∫ u : Space d, f (-u) = -∫ u : Space d, f u := by
    simp_rw [hf_neg]; exact integral_neg f
  linarith

private lemma integrable_largeTheta_F_r {d : ℕ} {M : ℝ} {v : Space d → ℝ}
    (hv_cont : Continuous v) (hvM : ∀ z, |v z| ≤ M) (a : Space d) (c : ℝ) :
    Integrable fun u : Space d => p0 1 u * (v (a + c • u) - v a) := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0)
  have hc : Continuous fun u : Space d => v (a + c • u) - v a :=
    (hv_cont.comp (continuous_const.add (continuous_const_smul _))).sub
      continuous_const
  have hm : Measurable fun u : Space d => p0 1 u * (v (a + c • u) - v a) :=
    (measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
      hc.measurable
  have hdom : ∀ u : Space d, ‖p0 1 u * (v (a + c • u) - v a)‖ ≤ (2 * M) * p0 1 (u - 0) :=
    fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u), sub_zero]
      have h1 : |v (a + c • u) - v a| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hvM (a + c • u), hvM a])
      exact (mul_le_mul_of_nonneg_left h1 (p0_pos zero_lt_one u).le).trans_eq (by ring)
  exact ((integrable_p0_shift zero_lt_one 0).const_mul (2 * M)).mono' hm.aestronglyMeasurable
    (ae_of_all _ hdom)

private lemma exists_tail_integral_p0_one_lt {d : ℕ} (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∫ u : Space d, (if U₀ < ‖u‖ then p0 1 u * ‖u‖ ^ k else 0) ≤ η := by
  let F : ℕ → Space d → ℝ := fun n u => if (n : ℝ) < ‖u‖ then p0 1 u * ‖u‖ ^ k else 0
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
      (continuous_norm.measurable.pow_const k)).ite
      (measurableSet_lt measurable_const continuous_norm.measurable)
      measurable_const).aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ u : Space d, ‖F n u‖ ≤ p0 1 u * ‖u‖ ^ k := fun n => ae_of_all _ fun u => by
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (p0_pos zero_lt_one u).le (pow_nonneg (norm_nonneg u) k))]
    · rw [norm_zero]; exact mul_nonneg (p0_pos zero_lt_one u).le (pow_nonneg (norm_nonneg u) k)
  have hlim : ∀ᵐ u : Space d, Tendsto (fun n : ℕ => F n u) atTop (𝓝 0) :=
    ae_of_all _ fun u => by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hnot : ¬((n : ℝ) < ‖u‖) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn))
      simp [F, hnot]
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : Space d => p0 1 u * ‖u‖ ^ k) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbd) (integrable_p0_one_mul_norm_pow k) hlim
  simp only [integral_zero] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (Iic_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨max (N : ℝ) 1, le_max_right _ _, ?_⟩
  have hle : ∀ u : Space d,
      (if max (N : ℝ) 1 < ‖u‖ then p0 1 u * ‖u‖ ^ k else 0) ≤ F N u := fun u => by
    dsimp only [F]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ((le_max_left (N : ℝ) 1).trans_lt h1)
    · exact mul_nonneg (p0_pos zero_lt_one u).le (pow_nonneg (norm_nonneg u) k)
    · exact le_rfl
  have hi1 : Integrable fun u : Space d =>
      if max (N : ℝ) 1 < ‖u‖ then p0 1 u * ‖u‖ ^ k else 0 :=
    (integrable_p0_one_mul_norm_pow k).mono'
      (((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
        (continuous_norm.measurable.pow_const k)).ite
        (measurableSet_lt measurable_const continuous_norm.measurable)
        measurable_const).aestronglyMeasurable
      (ae_of_all _ fun u => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (p0_pos zero_lt_one u).le (pow_nonneg (norm_nonneg u) k))]
        · rw [norm_zero]
          exact mul_nonneg (p0_pos zero_lt_one u).le (pow_nonneg (norm_nonneg u) k))
  have hi2 : Integrable (F N) :=
    (integrable_p0_one_mul_norm_pow k).mono' (hmeas N) (hbd N)
  exact (integral_mono hi1 hi2 hle).trans (hN N le_rfl)

/-- Large-`θ` asymptotic expansion of `exteriorAmplitude v θ α y - 1` (`\label{asa}`) for a
compactly supported continuous potential `v`, with remainder `o(θ⁻¹)` uniformly in `‖α‖ = 1` and
`‖y‖ ≤ R`. -/
theorem exteriorAmplitude_largeTheta_c0 {d : ℕ} {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_cont : Continuous v) (hv_supp : ∀ z, R < ‖z‖ → v z = 0) :
    ∀ ε > 0, ∃ Θ > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤ ε / θ := by
  intro ε hε
  obtain ⟨M, hM, hvM⟩ := bounded_of_continuous_support hv_cont hv_supp
  set L : ℝ := 8 * R + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  set Θ₀ : ℝ := max L (Real.sqrt (8 * M) + 1)
  have hΘ₀_ge1 : 1 ≤ Θ₀ := le_max_of_le_right (by linarith [Real.sqrt_nonneg (8 * M)])
  set C_err : ℝ := (8 / 3 : ℝ) * M + Real.exp M * M ^ 2 * L ^ 2 / 2
  have hC_err_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
  obtain ⟨U₀, hU₀, htail⟩ := exists_tail_integral_p0_one_lt (d := d) 0 (by positivity :
    0 < ε / (8 * L * (M + 1)))
  have hsupp_cpt : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) R)
      fun z hz => by
        by_contra hmem
        have hzR : R < ‖z‖ := not_le.mp fun h =>
          hmem (by simpa [mem_closedBall, dist_zero_right] using h)
        exact hz (hv_supp z hzR)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp
    (hsupp_cpt.uniformContinuous_of_continuous hv_cont) (ε / (4 * L)) (by positivity)
  let Θ : ℝ := max (max Θ₀ (2 * C_err / ε + 1)) (L * U₀ ^ 2 / δ ^ 2 + 1)
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le zero_lt_one (hΘ₀_ge1.trans ((le_max_left _ _).trans
    (le_max_left _ _)))
  refine ⟨Θ, hΘ_pos, fun {θ α y} hθ hα hy => ?_⟩
  have hθ_ge_Θ₀ : Θ₀ ≤ θ := ((le_max_left _ _).trans (le_max_left _ _)).trans hθ
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one (hΘ₀_ge1.trans hθ_ge_Θ₀)
  have hθ_err : 2 * C_err / ε < θ :=
    lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_left _ _)).trans hθ)
  have hθ_unif : L * U₀ ^ 2 / δ ^ 2 < θ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hθ)
  have h_base := exteriorAmplitude_sub_one_sub_main_le hR hM hv_cont hvM hv_supp hθ_ge_Θ₀ hα hy
  have hC_bd : C_err / θ ^ 2 ≤ (ε / 2) / θ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hθ_pos) hθ_pos]
    have hmul := (div_lt_iff₀ hε).mp hθ_err
    nlinarith [hθ_pos]
  let F : ℝ → Space d → ℝ := fun r u =>
    p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))
  have hp0_one : Integrable fun u : Space d => p0 1 u :=
    (integrable_p0_shift zero_lt_one 0).congr (ae_of_all _ fun u => by dsimp only; rw [sub_zero])
  have hF_bd : ∀ r ∈ Ioc 0 L, |∫ u : Space d, F r u| ≤ ε / (2 * L) := fun r hr => by
    let maj : Space d → ℝ := fun u =>
      p0 1 u * (ε / (4 * L)) + 2 * (M + 1) * (if U₀ < ‖u‖ then p0 1 u else 0)
    have hiA : Integrable fun u : Space d => p0 1 u * (ε / (4 * L)) := hp0_one.mul_const _
    have hiB : Integrable fun u : Space d =>
        2 * (M + 1) * (if U₀ < ‖u‖ then p0 1 u else 0) := by
      refine (hp0_one.const_mul (2 * (M + 1))).mono'
        ((((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).ite
          (measurableSet_lt measurable_const continuous_norm.measurable)
          measurable_const)).const_mul _).aestronglyMeasurable
        (ae_of_all _ fun u => by
          split_ifs
          · rw [Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by positivity) (p0_pos zero_lt_one u).le)]
          · rw [mul_zero, norm_zero]; exact mul_nonneg (by positivity) (p0_pos zero_lt_one u).le)
    have hpt : ∀ u : Space d, ‖F r u‖ ≤ maj u := fun u => by
      dsimp only [F, maj]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u)]
      by_cases hu : ‖u‖ ≤ U₀
      · have hdist : dist (y + r • α + Real.sqrt (r / θ) • u) (y + r • α) < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hsq : (Real.sqrt (r / θ) * ‖u‖) ^ 2 < δ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hr.1.le hθ_pos.le)]
            have h1 : (r / θ) * ‖u‖ ^ 2 ≤ (L / θ) * U₀ ^ 2 :=
              mul_le_mul (div_le_div_of_nonneg_right hr.2 hθ_pos.le)
                (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (by positivity)
            have h2 : L * U₀ ^ 2 / θ < δ ^ 2 := (div_lt_iff₀ hθ_pos).mpr <| by
              calc L * U₀ ^ 2 = δ ^ 2 * (L * U₀ ^ 2 / δ ^ 2) := by field_simp
                _ < δ ^ 2 * θ := mul_lt_mul_of_pos_left hθ_unif (sq_pos_of_pos hδ)
            linarith [show (L / θ) * U₀ ^ 2 = L * U₀ ^ 2 / θ by ring]
          nlinarith [Real.sqrt_nonneg (r / θ), norm_nonneg u]
        have hv_d := (hδ_unif hdist).le
        rw [Real.dist_eq] at hv_d
        have h1 : p0 1 u * |v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α)| ≤
            p0 1 u * (ε / (4 * L)) := mul_le_mul_of_nonneg_left hv_d (p0_pos zero_lt_one u).le
        have h2 : 0 ≤ 2 * (M + 1) * (if U₀ < ‖u‖ then p0 1 u else 0) := by
          split_ifs
          · exact mul_nonneg (by positivity) (p0_pos zero_lt_one u).le
          · positivity
        linarith
      · push Not at hu
        rw [ite_eq_left_iff.mpr fun h => (h hu).elim]
        have hv_d : |v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α)| ≤ 2 * (M + 1) := by
          calc |v _ - v _| ≤ |v _| + |v _| := abs_sub _ _
            _ ≤ M + M := add_le_add (hvM _) (hvM _)
            _ ≤ 2 * (M + 1) := by linarith
        have h1 : p0 1 u * |v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α)| ≤
            2 * (M + 1) * p0 1 u := by
          nlinarith [p0_pos zero_lt_one u]
        have h2 : 0 ≤ p0 1 u * (ε / (4 * L)) := mul_nonneg (p0_pos zero_lt_one u).le (by positivity)
        linarith
    have hle := norm_integral_le_of_norm_le (hiA.add hiB) (ae_of_all _ hpt)
    rw [Real.norm_eq_abs] at hle
    simp only [Pi.add_apply] at hle
    refine hle.trans ?_
    rw [integral_add hiA hiB, integral_mul_const, integral_const_mul, integral_p0 zero_lt_one,
      one_mul]
    have htail' : (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u else 0) ≤ ε / (8 * L * (M + 1)) := by
      simpa using htail
    have hB_le : 2 * (M + 1) * (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u else 0) ≤ ε / (4 * L) := by
      calc 2 * (M + 1) * (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u else 0)
          ≤ 2 * (M + 1) * (ε / (8 * L * (M + 1))) :=
            mul_le_mul_of_nonneg_left htail' (by positivity)
        _ = ε / (4 * L) := by field_simp; ring
    calc ε / (4 * L) + 2 * (M + 1) * (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u else 0)
        ≤ ε / (4 * L) + ε / (4 * L) := add_le_add le_rfl hB_le
      _ = ε / (2 * L) := by ring
  have houter_bd : |∫ r in Ioc 0 L, ∫ u : Space d, F r u| ≤ ε / 2 := by
    have hle := norm_integral_le_of_norm_le
      (integrableOn_const (s := Ioc 0 L) (μ := (volume : Measure ℝ))
        (hs := measure_Ioc_lt_top.ne) (C := ε / (2 * L)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs]; exact hF_bd r hr)
    rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left hL_pos.le, smul_eq_mul] at hle
    exact hle.trans_eq (by field_simp)
  calc |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)|
      ≤ C_err / θ ^ 2 + θ⁻¹ * |∫ r in Ioc 0 L, ∫ u : Space d, F r u| := h_base
    _ ≤ (ε / 2) / θ + θ⁻¹ * (ε / 2) :=
        add_le_add hC_bd (mul_le_mul_of_nonneg_left houter_bd (inv_nonneg.mpr hθ_pos.le))
    _ = ε / θ := by rw [← div_eq_inv_mul]; ring

/-- Large-`θ` asymptotic expansion of `exteriorAmplitude v θ α y - 1` (`\label{asa}`) for a
compactly supported `C¹` potential `v`, with remainder `o(θ^{-3/2})` uniformly in `‖α‖ = 1` and
`‖y‖ ≤ R`. -/
theorem exteriorAmplitude_largeTheta_c1 {d : ℕ} {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_c1 : ContDiff ℝ 1 v) (hv_supp : ∀ z, R < ‖z‖ → v z = 0) :
    ∀ ε > 0, ∃ Θ > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤
        ε / θ ^ (3 / 2 : ℝ) := by
  intro ε hε
  have hv_cont : Continuous v := hv_c1.continuous
  have hv_diff : Differentiable ℝ v := hv_c1.differentiable (by norm_num)
  have hf1_cont : Continuous (fderiv ℝ v) := hv_c1.continuous_fderiv (by norm_num)
  have hf1_supp : ∀ z, R < ‖z‖ → fderiv ℝ v z = 0 :=
    fun z hz => fderiv_eq_zero_of_support hv_supp hz
  obtain ⟨M, hM, hvM⟩ := bounded_of_continuous_support hv_cont hv_supp
  obtain ⟨M₁, hM₁, hvM₁⟩ := bounded_of_continuous_support hf1_cont hf1_supp
  set L : ℝ := 8 * R + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  set Θ₀ : ℝ := max L (Real.sqrt (8 * M) + 1)
  have hΘ₀_ge1 : 1 ≤ Θ₀ := le_max_of_le_right (by linarith [Real.sqrt_nonneg (8 * M)])
  set C_err : ℝ := (8 / 3 : ℝ) * M + Real.exp M * M ^ 2 * L ^ 2 / 2
  have hC_err_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
  let I1 : ℝ := ∫ u : Space d, p0 1 u * ‖u‖
  have hI1_nn : 0 ≤ I1 :=
    integral_nonneg fun u => mul_nonneg (p0_pos zero_lt_one u).le (norm_nonneg u)
  let Cu : ℝ := I1 + 1
  have hCu_pos : 0 < Cu := by positivity
  obtain ⟨U₀, hU₀, htail⟩ := exists_tail_integral_p0_one_lt (d := d) 1
    (by positivity : 0 < ε / (8 * L * Real.sqrt L * (M₁ + 1)))
  have hsupp1 : HasCompactSupport (fderiv ℝ v) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) R)
      fun z hz => by
        by_contra hmem
        have hzR : R < ‖z‖ := not_le.mp fun h =>
          hmem (by simpa [mem_closedBall, dist_zero_right] using h)
        exact hz (hf1_supp z hzR)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp
    (hsupp1.uniformContinuous_of_continuous hf1_cont) (ε / (4 * L * Real.sqrt L * Cu))
    (by positivity)
  let Θ : ℝ := max (max Θ₀ ((2 * C_err / ε) ^ 2 + 1)) (L * U₀ ^ 2 / δ ^ 2 + 1)
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le zero_lt_one (hΘ₀_ge1.trans ((le_max_left _ _).trans
    (le_max_left _ _)))
  refine ⟨Θ, hΘ_pos, fun {θ α y} hθ hα hy => ?_⟩
  have hθ_ge_Θ₀ : Θ₀ ≤ θ := ((le_max_left _ _).trans (le_max_left _ _)).trans hθ
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one (hΘ₀_ge1.trans hθ_ge_Θ₀)
  have hθ_err : (2 * C_err / ε) ^ 2 < θ :=
    lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_left _ _)).trans hθ)
  have hθ_unif : L * U₀ ^ 2 / δ ^ 2 < θ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hθ)
  have hrpow32 : θ ^ (3 / 2 : ℝ) = θ * Real.sqrt θ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hθ_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hC_bd : C_err / θ ^ 2 ≤ (ε / 2) / θ ^ (3 / 2 : ℝ) := by
    have hsqrt : 2 * C_err / ε ≤ Real.sqrt θ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_err / ε)]
      exact Real.sqrt_le_sqrt hθ_err.le
    have h1 : C_err ≤ (ε / 2) * Real.sqrt θ := by
      have := mul_le_mul_of_nonneg_left hsqrt hε.le
      linarith [show ε * (2 * C_err / ε) = 2 * C_err by field_simp]
    have h2 : C_err * (θ * Real.sqrt θ) ≤ (ε / 2) * Real.sqrt θ * (θ * Real.sqrt θ) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hθ_pos.le (Real.sqrt_nonneg θ))
    have h3 : (ε / 2) * Real.sqrt θ * (θ * Real.sqrt θ) = (ε / 2) * θ ^ 2 := by
      calc (ε / 2) * Real.sqrt θ * (θ * Real.sqrt θ)
          = (ε / 2) * θ * (Real.sqrt θ * Real.sqrt θ) := by ring
        _ = (ε / 2) * θ * θ := by rw [Real.mul_self_sqrt hθ_pos.le]
        _ = (ε / 2) * θ ^ 2 := by ring
    rw [hrpow32, div_le_div_iff₀ (sq_pos_of_pos hθ_pos) (mul_pos hθ_pos (Real.sqrt_pos.mpr hθ_pos))]
    linarith [h2, h3]
  have h_base := exteriorAmplitude_sub_one_sub_main_le hR hM hv_cont hvM hv_supp hθ_ge_Θ₀ hα hy
  let F : ℝ → Space d → ℝ := fun r u =>
    p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))
  have hF_bd : ∀ r ∈ Ioc 0 L, |∫ u : Space d, F r u| ≤
      (ε / (2 * L)) * (Real.sqrt θ)⁻¹ := fun r hr => by
    let a : Space d := y + r • α
    let Lφ : Space d →L[ℝ] ℝ := Real.sqrt (r / θ) • fderiv ℝ v a
    have hlin_int : Integrable fun u : Space d => p0 1 u * Lφ u := by
      refine ((integrable_p0_one_mul_norm_pow (d := d) 1).const_mul ‖Lφ‖).mono'
        (((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
          Lφ.continuous.measurable).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u), pow_one,
        ← Real.norm_eq_abs (Lφ u)]
      exact (mul_le_mul_of_nonneg_left (Lφ.le_opNorm u)
        (p0_pos zero_lt_one u).le).trans_eq (by ring)
    have hF_int : Integrable (F r) :=
      integrable_largeTheta_F_r hv_cont hvM a (Real.sqrt (r / θ))
    have hsub_eq : (∫ u : Space d, F r u) =
        ∫ u : Space d, p0 1 u *
          (v (a + Real.sqrt (r / θ) • u) - v a - (fderiv ℝ v a) (Real.sqrt (r / θ) • u)) := by
      have h0 : ∫ u : Space d, p0 1 u * Lφ u = 0 := integral_p0_one_mul_clm_eq_zero Lφ
      rw [← sub_zero (∫ u, F r u), ← h0, ← integral_sub hF_int hlin_int]
      congr 1 with u; dsimp only [F, Lφ, a]; simp only [smul_apply, smul_eq_mul, map_smul]; ring
    rw [hsub_eq]
    let maj : Space d → ℝ := fun u =>
      (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * (p0 1 u * ‖u‖) +
        2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ * (if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0)
    have hiA : Integrable fun u : Space d =>
        (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * (p0 1 u * ‖u‖) := by
      simpa [pow_one] using (integrable_p0_one_mul_norm_pow (d := d) 1).const_mul _
    have hiB : Integrable fun u : Space d =>
        2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ * (if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0) := by
      refine ((integrable_p0_one_mul_norm_pow (d := d) 1).const_mul
        (2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹)).mono' ?_ (ae_of_all _ fun u => ?_)
      · refine (((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk
          measurable_id)).mul continuous_norm.measurable).ite
          (measurableSet_lt measurable_const continuous_norm.measurable)
          measurable_const |>.const_mul _).aestronglyMeasurable
      · split_ifs
        · rw [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (p0_pos zero_lt_one u).le (norm_nonneg u)))]
        · rw [pow_one, mul_zero, norm_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (p0_pos zero_lt_one u).le (norm_nonneg u))
    have hpt : ∀ u : Space d,
        ‖p0 1 u * (v (a + Real.sqrt (r / θ) • u) - v a -
          (fderiv ℝ v a) (Real.sqrt (r / θ) • u))‖ ≤ maj u := fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u)]
      let h : Space d := Real.sqrt (r / θ) • u
      have hh_norm : ‖h‖ = Real.sqrt r * (Real.sqrt θ)⁻¹ * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sqrt_div hr.1.le, div_eq_mul_inv]
      have hsr_r : Real.sqrt r ≤ Real.sqrt L := Real.sqrt_le_sqrt hr.2
      by_cases hu : ‖u‖ ≤ U₀
      · have hmvt := (convex_closedBall a ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
          (f := v) (φ := fderiv ℝ v a) (C := ε / (4 * L * Real.sqrt L * Cu))
          (fun x _ => hv_diff x) (fun x hx => by
            have hdist : dist x a < δ := by
              have hx' : dist x a ≤ ‖h‖ := mem_closedBall.mp hx
              refine hx'.trans_lt ?_
              rw [hh_norm]
              have hsq : (Real.sqrt r * (Real.sqrt θ)⁻¹ * ‖u‖) ^ 2 < δ ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hr.1.le, inv_pow, Real.sq_sqrt hθ_pos.le]
                have h1 : r * θ⁻¹ * ‖u‖ ^ 2 ≤ L * U₀ ^ 2 / θ := by
                  rw [div_eq_mul_inv]
                  have := mul_le_mul (mul_le_mul_of_nonneg_right hr.2 (inv_nonneg.mpr hθ_pos.le))
                    (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (by positivity)
                  linarith
                have h2 : L * U₀ ^ 2 / θ < δ ^ 2 := (div_lt_iff₀ hθ_pos).mpr <| by
                  calc L * U₀ ^ 2 = δ ^ 2 * (L * U₀ ^ 2 / δ ^ 2) := by field_simp
                    _ < δ ^ 2 * θ := mul_lt_mul_of_pos_left hθ_unif (sq_pos_of_pos hδ)
                linarith
              nlinarith [Real.sqrt_nonneg r, inv_nonneg.mpr (Real.sqrt_nonneg θ), norm_nonneg u]
            simpa [dist_eq_norm] using (hδ_unif hdist).le)
          (mem_closedBall_self (norm_nonneg h))
          (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] :
            a + h ∈ Metric.closedBall a ‖h‖)
        rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
        have hrem : |v (a + h) - v a - (fderiv ℝ v a) h| ≤
            (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * ‖u‖ :=
          hmvt.trans <| by
            rw [hh_norm]
            calc ε / (4 * L * Real.sqrt L * Cu) * (Real.sqrt r * (Real.sqrt θ)⁻¹ * ‖u‖)
                ≤ ε / (4 * L * Real.sqrt L * Cu) * (Real.sqrt L * (Real.sqrt θ)⁻¹ * ‖u‖) := by
                  gcongr
              _ = ε / (4 * L * Cu) * (Real.sqrt θ)⁻¹ * ‖u‖ := by
                  have := (Real.sqrt_pos.mpr hL_pos).ne'; field_simp
        have h1 : p0 1 u * |v (a + h) - v a - (fderiv ℝ v a) h| ≤
            (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * (p0 1 u * ‖u‖) := by
          have := mul_le_mul_of_nonneg_left hrem (p0_pos zero_lt_one u).le; linarith
        have h2 : 0 ≤ 2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ *
            (if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0) := by
          split_ifs
          · exact mul_nonneg (by positivity)
              (mul_nonneg (p0_pos zero_lt_one u).le (norm_nonneg u))
          · positivity
        dsimp only [maj]; linarith
      · push Not at hu
        have hmvt := (convex_univ).norm_image_sub_le_of_norm_fderiv_le'
          (f := v) (φ := fderiv ℝ v a) (C := 2 * (M₁ + 1))
          (fun x _ => hv_diff x) (fun x _ =>
            (norm_sub_le _ _).trans (by linarith [hvM₁ x, hvM₁ a]))
          (mem_univ a) (mem_univ (a + h))
        rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
        have hrem : |v (a + h) - v a - (fderiv ℝ v a) h| ≤
            2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ * ‖u‖ :=
          hmvt.trans <| by
            rw [hh_norm]
            calc 2 * (M₁ + 1) * (Real.sqrt r * (Real.sqrt θ)⁻¹ * ‖u‖)
                ≤ 2 * (M₁ + 1) * (Real.sqrt L * (Real.sqrt θ)⁻¹ * ‖u‖) := by gcongr
              _ = _ := by ring
        dsimp only [maj]
        rw [ite_eq_left_iff.mpr fun h => (h hu).elim]
        have h1 : p0 1 u * |v (a + h) - v a - (fderiv ℝ v a) h| ≤
            2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ * (p0 1 u * ‖u‖) := by
          have := mul_le_mul_of_nonneg_left hrem (p0_pos zero_lt_one u).le; linarith
        have h2 : 0 ≤ (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * (p0 1 u * ‖u‖) :=
          mul_nonneg (mul_nonneg (div_nonneg hε.le
            (mul_nonneg (mul_nonneg (by norm_num) hL_pos.le) hCu_pos.le))
            (inv_nonneg.mpr (Real.sqrt_nonneg _)))
            (mul_nonneg (p0_pos zero_lt_one u).le (norm_nonneg _))
        linarith
    have hle := norm_integral_le_of_norm_le (hiA.add hiB) (ae_of_all _ hpt)
    rw [Real.norm_eq_abs] at hle
    simp only [Pi.add_apply] at hle
    rw [integral_add hiA hiB, integral_const_mul, integral_const_mul] at hle
    refine hle.trans ?_
    have hA_le : (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * I1 ≤ (ε / (4 * L)) * (Real.sqrt θ)⁻¹ := by
      have : I1 / Cu ≤ 1 := (div_le_one hCu_pos).mpr (by dsimp [Cu]; linarith)
      calc (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * I1
          = (ε / (4 * L)) * (Real.sqrt θ)⁻¹ * (I1 / Cu) := by ring
        _ ≤ (ε / (4 * L)) * (Real.sqrt θ)⁻¹ * 1 := by gcongr
        _ = (ε / (4 * L)) * (Real.sqrt θ)⁻¹ := mul_one _
    have htail' : (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0) ≤
        ε / (8 * L * Real.sqrt L * (M₁ + 1)) := by
      simpa [pow_one] using htail
    have hB_le : 2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ *
        (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0) ≤
        (ε / (4 * L)) * (Real.sqrt θ)⁻¹ := by
      calc 2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ *
            (∫ u : Space d, if U₀ < ‖u‖ then p0 1 u * ‖u‖ else 0)
          ≤ 2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ *
              (ε / (8 * L * Real.sqrt L * (M₁ + 1))) :=
            mul_le_mul_of_nonneg_left htail' (by positivity)
        _ = (ε / (4 * L)) * (Real.sqrt θ)⁻¹ := by
            have := (Real.sqrt_pos.mpr hL_pos).ne'; field_simp; ring
    dsimp only [I1] at hA_le
    calc (ε / (4 * L * Cu)) * (Real.sqrt θ)⁻¹ * (∫ a : Space d, p0 1 a * ‖a‖) +
          2 * (M₁ + 1) * Real.sqrt L * (Real.sqrt θ)⁻¹ *
            (∫ a : Space d, if U₀ < ‖a‖ then p0 1 a * ‖a‖ else 0)
        ≤ (ε / (4 * L)) * (Real.sqrt θ)⁻¹ + (ε / (4 * L)) * (Real.sqrt θ)⁻¹ :=
          add_le_add hA_le hB_le
      _ = (ε / (2 * L)) * (Real.sqrt θ)⁻¹ := by ring
  have houter_bd : |∫ r in Ioc 0 L, ∫ u : Space d, F r u| ≤ (ε / 2) * (Real.sqrt θ)⁻¹ := by
    have hle := norm_integral_le_of_norm_le
      (integrableOn_const (s := Ioc 0 L) (μ := (volume : Measure ℝ))
        (hs := measure_Ioc_lt_top.ne) (C := (ε / (2 * L)) * (Real.sqrt θ)⁻¹))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs]; exact hF_bd r hr)
    rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left hL_pos.le, smul_eq_mul] at hle
    exact hle.trans_eq (by field_simp)
  calc |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)|
      ≤ C_err / θ ^ 2 + θ⁻¹ * |∫ r in Ioc 0 L, ∫ u : Space d, F r u| := h_base
    _ ≤ (ε / 2) / θ ^ (3 / 2 : ℝ) + θ⁻¹ * ((ε / 2) * (Real.sqrt θ)⁻¹) :=
        add_le_add hC_bd (mul_le_mul_of_nonneg_left houter_bd (inv_nonneg.mpr hθ_pos.le))
    _ = ε / θ ^ (3 / 2 : ℝ) := by
        rw [hrpow32, div_eq_mul_inv, mul_inv]; ring

/-- Large-`θ` asymptotic expansion of `exteriorAmplitude v θ α y - 1` (`\label{asa}`) for a
compactly supported `C²` potential `v`, with remainder `O(θ⁻²)` uniformly in `‖α‖ = 1` and
`‖y‖ ≤ R`. -/
theorem exteriorAmplitude_largeTheta_c2 {d : ℕ} {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_c2 : ContDiff ℝ 2 v) (hv_supp : ∀ z, R < ‖z‖ → v z = 0) :
    ∃ Θ > 0, ∃ C > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤
        C / θ ^ 2 := by
  have hv_c1 : ContDiff ℝ 1 v := hv_c2.of_le (by norm_num)
  have hv_cont : Continuous v := hv_c1.continuous
  have hv_diff : Differentiable ℝ v := hv_c1.differentiable (by norm_num)
  have hf1_c1 : ContDiff ℝ 1 (fderiv ℝ v) := hv_c2.fderiv_right (by norm_num)
  have hf1_diff : Differentiable ℝ (fderiv ℝ v) := hf1_c1.differentiable (by norm_num)
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ v)) := hf1_c1.continuous_fderiv (by norm_num)
  have hf1_supp : ∀ z, R < ‖z‖ → fderiv ℝ v z = 0 :=
    fun z hz => fderiv_eq_zero_of_support hv_supp hz
  have hf2_supp : ∀ z, R < ‖z‖ → fderiv ℝ (fderiv ℝ v) z = 0 :=
    fun z hz => fderiv_eq_zero_of_support hf1_supp hz
  obtain ⟨M, hM, hvM⟩ := bounded_of_continuous_support hv_cont hv_supp
  obtain ⟨M₂, hM₂, hvM₂⟩ := bounded_of_continuous_support hf2_cont hf2_supp
  set L : ℝ := 8 * R + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  set Θ : ℝ := max L (Real.sqrt (8 * M) + 1)
  have hΘ_ge1 : 1 ≤ Θ := le_max_of_le_right (by linarith [Real.sqrt_nonneg (8 * M)])
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le zero_lt_one hΘ_ge1
  set C_err : ℝ := (8 / 3 : ℝ) * M + Real.exp M * M ^ 2 * L ^ 2 / 2
  let I2 : ℝ := ∫ u : Space d, p0 1 u * ‖u‖ ^ 2
  have hI2_nn : 0 ≤ I2 :=
    integral_nonneg fun u => mul_nonneg (p0_pos zero_lt_one u).le (sq_nonneg _)
  let C : ℝ := C_err + M₂ * L ^ 2 * I2 + 1
  have hC_pos : 0 < C := by dsimp [C, C_err]; positivity
  refine ⟨Θ, hΘ_pos, C, hC_pos, fun {θ α y} hθ hα hy => ?_⟩
  have hθ_pos : 0 < θ := hΘ_pos.trans_le hθ
  have h_base := exteriorAmplitude_sub_one_sub_main_le hR hM hv_cont hvM hv_supp hθ hα hy
  let F : ℝ → Space d → ℝ := fun r u =>
    p0 1 u * (v (y + r • α + Real.sqrt (r / θ) • u) - v (y + r • α))
  have hF_bd : ∀ r ∈ Ioc 0 L, |∫ u : Space d, F r u| ≤ M₂ * L * I2 / θ := fun r hr => by
    let a : Space d := y + r • α
    let Lφ : Space d →L[ℝ] ℝ := Real.sqrt (r / θ) • fderiv ℝ v a
    have hlin_int : Integrable fun u : Space d => p0 1 u * Lφ u := by
      refine ((integrable_p0_one_mul_norm_pow (d := d) 1).const_mul ‖Lφ‖).mono'
        (((measurable_p0_pair.comp (measurable_const (a := (1 : ℝ)).prodMk measurable_id)).mul
          Lφ.continuous.measurable).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u), pow_one,
        ← Real.norm_eq_abs (Lφ u)]
      exact (mul_le_mul_of_nonneg_left (Lφ.le_opNorm u)
        (p0_pos zero_lt_one u).le).trans_eq (by ring)
    have hF_int : Integrable (F r) :=
      integrable_largeTheta_F_r hv_cont hvM a (Real.sqrt (r / θ))
    have hsub_eq : (∫ u : Space d, F r u) =
        ∫ u : Space d, p0 1 u *
          (v (a + Real.sqrt (r / θ) • u) - v a - (fderiv ℝ v a) (Real.sqrt (r / θ) • u)) := by
      have h0 : ∫ u : Space d, p0 1 u * Lφ u = 0 := integral_p0_one_mul_clm_eq_zero Lφ
      rw [← sub_zero (∫ u, F r u), ← h0, ← integral_sub hF_int hlin_int]
      congr 1 with u; dsimp only [F, Lφ, a]; simp only [smul_apply, smul_eq_mul, map_smul]; ring
    rw [hsub_eq]
    have hpt : ∀ u : Space d,
        ‖p0 1 u * (v (a + Real.sqrt (r / θ) • u) - v a -
          (fderiv ℝ v a) (Real.sqrt (r / θ) • u))‖ ≤
        (M₂ * L / θ) * (p0 1 u * ‖u‖ ^ 2) := fun u => by
      let h : Space d := Real.sqrt (r / θ) • u
      have hf1_lip : ∀ x : Space d, ‖fderiv ℝ v x - fderiv ℝ v a‖ ≤ M₂ * ‖x - a‖ := fun x =>
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ => hf1_diff w) (fun w _ => hvM₂ w) (mem_univ a) (mem_univ x)
      have hmvt := (convex_closedBall a ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
        (f := v) (φ := fderiv ℝ v a) (C := M₂ * ‖h‖)
        (fun x _ => hv_diff x) (fun x hx => by
          have hx' : ‖x - a‖ ≤ ‖h‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
          exact (hf1_lip x).trans (mul_le_mul_of_nonneg_left hx' hM₂))
        (mem_closedBall_self (norm_nonneg h))
        (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] :
          a + h ∈ Metric.closedBall a ‖h‖)
      rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
      have hh_sq : ‖h‖ ^ 2 = (r / θ) * ‖u‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (div_nonneg hr.1.le hθ_pos.le)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos zero_lt_one u)]
      calc p0 1 u * |v (a + h) - v a - (fderiv ℝ v a) h|
          ≤ p0 1 u * (M₂ * ‖h‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left hmvt (p0_pos zero_lt_one u).le
        _ = p0 1 u * (M₂ * (r / θ) * ‖u‖ ^ 2) := by
            rw [mul_assoc M₂, ← sq, hh_sq]; ring
        _ ≤ p0 1 u * (M₂ * (L / θ) * ‖u‖ ^ 2) := by
            have hp0 := (p0_pos zero_lt_one u).le
            have := hr.2
            gcongr
        _ = (M₂ * L / θ) * (p0 1 u * ‖u‖ ^ 2) := by ring
    have hle := norm_integral_le_of_norm_le
      ((integrable_p0_one_mul_norm_pow (d := d) 2).const_mul (M₂ * L / θ)) (ae_of_all _ hpt)
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    exact hle.trans_eq (by dsimp [I2]; ring)
  have houter_bd : |∫ r in Ioc 0 L, ∫ u : Space d, F r u| ≤ M₂ * L ^ 2 * I2 / θ := by
    have hle := norm_integral_le_of_norm_le
      (integrableOn_const (s := Ioc 0 L) (μ := (volume : Measure ℝ))
        (hs := measure_Ioc_lt_top.ne) (C := M₂ * L * I2 / θ))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs]; exact hF_bd r hr)
    rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left hL_pos.le, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  calc |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)|
      ≤ C_err / θ ^ 2 + θ⁻¹ * |∫ r in Ioc 0 L, ∫ u : Space d, F r u| := h_base
    _ ≤ C_err / θ ^ 2 + θ⁻¹ * (M₂ * L ^ 2 * I2 / θ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left houter_bd (inv_nonneg.mpr hθ_pos.le))
    _ = (C_err + M₂ * L ^ 2 * I2) / θ ^ 2 := by ring
    _ ≤ C / θ ^ 2 := by gcongr; dsimp [C]; linarith

end Papers.arxiv_2106_13307
