module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.TimeScaleFunctions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 1 Second-Derivative Boundary-Limit Errata (`README.md#formalization-notes`, Erratum 5a)

This module constructs compiling Lean 4 counterexamples on genuine mathematical carriers
satisfying all standing hypotheses of Shakouri and Assadian (`arXiv:2112.08496v1`), witnessing
the second-derivative boundary-limit discrepancies in Lemma 1 (`\label{lemma:1}`, items 1–2;
Erratum 5a in `README.md#formalization-notes`):

- `Papers.arxiv_2112_08496.erratum_lemma1_deriv2_limit_counterexample`: proves for all $n \ge 2$
  that:
  1. the smooth convex function
     $\kappa(t) = -5\ln(1 - t) + \frac{9}{4}\sin(-\frac{4}{3}\ln(1 - t))$
     belongs to $\mathcal{K}(n, 1)$ with $\ddot{\kappa}(t) \ge 0$ on $[0, 1)$, yet
     $\ddot{\kappa}(t_k) = 0$ along $t_k = 1 - \exp(-\frac{3}{4}(\arccos(-3/5) + 2\pi k)) \to 1^-$
     (refuting $\lim_{t \to \tau^-} \ddot{\kappa}(t) = \infty$ even under convexity);
  2. the smooth concave function constructed by double integration of
     $\psi(s) = e^{-s} + (1 + s^{10} \sin^2(\pi s))^{-1}$ belongs to $\mathcal{M}(n, 1)$ with
     $\ddot{\mu}(t) < 0$ on $[0, \infty)$, yet $\ddot{\mu}(k) \le -c < 0$ for all $k \in \mathbb{N}$
     (refuting $\lim_{t \to \infty} \ddot{\mu}(t) = 0$ even under concavity).

## Source correspondence

Corresponds to Erratum 5 in `README.md#formalization-notes` for
`root.tex` (`arXiv:2112.08496v1`, items 1–2).

## Formalization Notes

Theorem-level counterexamples on genuine carriers for Erratum 5a.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

section Lemma1SecondDerivativeLimits

private lemma two_mul_le_sin_pi_mul' {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  let g : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x) - 2 * x
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by fun_prop
  have hg_d1 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt g (Real.pi * Real.cos (Real.pi * x) - 2)
        (interior (Set.Icc 0 (1 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
        (Real.pi * Real.cos (Real.pi * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul Real.pi).sin
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_d2 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt (fun r ↦ Real.pi * Real.cos (Real.pi * r) - 2)
        (-(Real.pi ^ 2 * Real.sin (Real.pi * x))) (interior (Set.Icc 0 (1 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi * r))
        (-Real.pi * Real.sin (Real.pi * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul Real.pi).cos
    convert (h1.const_mul Real.pi).sub_const 2 |>.hasDerivWithinAt using 1
    ring
  have hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 2)) hg_cont hg_d1 hg_d2 ?_
    rw [interior_Icc]
    intro x hx
    have hx0 : 0 ≤ Real.pi * x := mul_nonneg Real.pi_pos.le hx.1.le
    have hxpi : Real.pi * x ≤ Real.pi := by nlinarith [Real.pi_pos, hx.2]
    have hsin : 0 ≤ Real.sin (Real.pi * x) := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
    have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hpt : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
    simp only [smul_eq_mul]
    ring
  have hconc := hg_conc.2 h0 h1
    (by linarith : (0 : ℝ) ≤ 1 - 2 * u) (by linarith : (0 : ℝ) ≤ 2 * u) (by ring)
  rw [hpt] at hconc
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g (1 / 2) = 0 := by
    dsimp [g]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  simp only [smul_eq_mul, hg0, hg1, mul_zero, add_zero] at hconc
  dsimp [g] at hconc
  linarith

private lemma four_mul_sq_le_sin_pi_sub_sq' {x x₀ : ℝ} (habs : |x - x₀| ≤ 1 / 2) :
    4 * (x - x₀) ^ 2 ≤ Real.sin (Real.pi * (x - x₀)) ^ 2 := by
  rw [abs_le] at habs
  rcases le_or_gt 0 (x - x₀) with hnn | hneg
  · have h1 := two_mul_le_sin_pi_mul' hnn habs.2
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    linarith
  · have h1 := two_mul_le_sin_pi_mul' (by linarith : 0 ≤ -(x - x₀)) (by linarith)
    have hsin_neg : Real.sin (Real.pi * -(x - x₀)) = -Real.sin (Real.pi * (x - x₀)) := by
      rw [mul_neg, Real.sin_neg]
    rw [hsin_neg] at h1
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    linarith

private lemma sum_inv_sq_Icc_two_le' (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  have htele : ∀ M : ℕ, 2 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hm_pos.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (mul_pos hm_pos (by positivity))]
        nlinarith
      linarith
  rcases lt_or_ge N 2 with hlt | hge
  · simp [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ N)]
  · have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith [htele N hge]

private lemma integrableOn_Ioi_of_block_bound' {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ s : ℝ, 0 ≤ f s) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ k : ℕ, 2 ≤ k →
      ∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), f s ≤ C / (k : ℝ) ^ 2) :
    IntegrableOn f (Set.Ioi 0) := by
  let I₀ : ℝ := ∫ s in (0 : ℝ)..(3 / 2 : ℝ), f s
  have hpart : ∀ N : ℕ,
      ∫ s in (0 : ℝ)..((N : ℝ) + 3 / 2), f s ≤
        I₀ + C * ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
    intro N
    induction N with
    | zero =>
      simp [I₀]
    | succ n ih =>
      have hsplit :
          ∫ s in (0 : ℝ)..(((n + 1 : ℕ) : ℝ) + 3 / 2), f s =
            (∫ s in (0 : ℝ)..((n : ℝ) + 3 / 2), f s) +
              ∫ s in ((n : ℝ) + 3 / 2)..(((n + 1 : ℕ) : ℝ) + 3 / 2), f s := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
          exact hf_cont.intervalIntegrable _ _
      have hshift :
          ∫ s in ((n : ℝ) + 3 / 2)..(((n + 1 : ℕ) : ℝ) + 3 / 2), f s =
            ∫ s in (((n + 2 : ℕ) : ℝ) - 1 / 2)..(((n + 2 : ℕ) : ℝ) + 1 / 2), f s := by
        congr 1 <;> (push_cast; ring)
      have hs : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum :
          I₀ + C * ∑ k ∈ Finset.Icc 2 (n + 2), (1 : ℝ) / (k : ℝ) ^ 2 =
            (I₀ + C * ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2) +
              C / ((n + 2 : ℕ) : ℝ) ^ 2 := by
        rw [hs, Finset.sum_insert (by simp), mul_add]
        ring
      have hb := hblock (n + 2) (by omega)
      linarith
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I₀ + C) 0
    (b := fun N : ℕ ↦ (N : ℝ) + 3 / 2)
    (fun N : ℕ ↦ hf_cont.integrableOn_Ioc)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (Eventually.of_forall fun N : ℕ ↦ ?_)
  have hnorm :
      ∫ s in (0 : ℝ)..((N : ℝ) + 3 / 2), ‖f s‖ =
        ∫ s in (0 : ℝ)..((N : ℝ) + 3 / 2), f s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (hf_nonneg s)]
  rw [hnorm]
  have hsum_le : C * ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ C := by
    simpa using mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_two_le' (N + 1)) hC
  linarith [hpart N]

private noncomputable def concaveSpikeBase (s : ℝ) : ℝ :=
  1 / (1 + s ^ 10 * Real.sin (Real.pi * s) ^ 2)

private noncomputable def concaveSpikeWeight (s : ℝ) : ℝ :=
  Real.exp (-s) + concaveSpikeBase s

private noncomputable def concaveSpikeMul (s : ℝ) : ℝ :=
  s * concaveSpikeWeight s

private lemma concaveSpikeBase_contDiff (n : ℕ) : ContDiff ℝ n concaveSpikeBase := by
  refine contDiff_const.div ?_ fun s ↦ ?_
  · fun_prop
  · have hnn : 0 ≤ s ^ 10 * Real.sin (Real.pi * s) ^ 2 := by positivity
    linarith

private lemma concaveSpikeWeight_contDiff (n : ℕ) : ContDiff ℝ n concaveSpikeWeight :=
  ((contDiff_id.neg).exp).add (concaveSpikeBase_contDiff n)

private lemma concaveSpikeMul_contDiff (n : ℕ) : ContDiff ℝ n concaveSpikeMul :=
  contDiff_id.mul (concaveSpikeWeight_contDiff n)

private lemma concaveSpikeBase_nonneg (s : ℝ) : 0 ≤ concaveSpikeBase s := by
  dsimp only [concaveSpikeBase]
  positivity

private lemma concaveSpikeBase_le_one (s : ℝ) : concaveSpikeBase s ≤ 1 := by
  dsimp only [concaveSpikeBase]
  have hnn : 0 ≤ s ^ 10 * Real.sin (Real.pi * s) ^ 2 := by positivity
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma concaveSpikeWeight_pos (s : ℝ) : 0 < concaveSpikeWeight s := by
  have h1 : 0 < Real.exp (-s) := Real.exp_pos _
  have h2 : 0 ≤ concaveSpikeBase s := concaveSpikeBase_nonneg s
  dsimp only [concaveSpikeWeight]
  linarith

private lemma concaveSpikeBase_block_integral_le {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), concaveSpikeBase s ≤ 514 / (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let δ : ℝ := 1 / (k : ℝ) ^ 5
  let c : ℝ := (k : ℝ) ^ 10 / 256
  have hδ_pos : 0 < δ := by positivity
  have hc_pos : 0 < c := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hk5 : (32 : ℝ) ≤ (k : ℝ) ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num) hk_ge2 5
      norm_num at h
      exact h
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ha : (k : ℝ) - 1 / 2 ≤ (k : ℝ) - δ := by linarith
  have hb : (k : ℝ) + δ ≤ (k : ℝ) + 1 / 2 := by linarith
  have hl_le_r : (k : ℝ) - δ ≤ (k : ℝ) + δ := by linarith
  have hf_cont : ContinuousOn concaveSpikeBase (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :=
    (concaveSpikeBase_contDiff 0).continuous.continuousOn
  have hint_al : IntervalIntegrable concaveSpikeBase volume ((k : ℝ) - 1 / 2) ((k : ℝ) - δ) :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ha
  have hint_lr : IntervalIntegrable concaveSpikeBase volume ((k : ℝ) - δ) ((k : ℝ) + δ) :=
    (hf_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hl_le_r
  have hint_rb : IntervalIntegrable concaveSpikeBase volume ((k : ℝ) + δ) ((k : ℝ) + 1 / 2) :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hb
  have hsplit :
      ∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), concaveSpikeBase s =
        (∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) - δ), concaveSpikeBase s) +
          (∫ s in ((k : ℝ) - δ)..((k : ℝ) + δ), concaveSpikeBase s) +
          ∫ s in ((k : ℝ) + δ)..((k : ℝ) + 1 / 2), concaveSpikeBase s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_al.trans hint_lr) hint_rb,
      ← intervalIntegral.integral_add_adjacent_intervals hint_al hint_lr]
  have hmid : ∫ s in ((k : ℝ) - δ)..((k : ℝ) + δ), concaveSpikeBase s ≤ 2 * δ := by
    have h1 := intervalIntegral.integral_mono_on hl_le_r hint_lr
      (Continuous.intervalIntegrable continuous_const ((k : ℝ) - δ) ((k : ℝ) + δ))
      (fun s _ ↦ concaveSpikeBase_le_one s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have htail : ∀ s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
      δ ≤ |s - (k : ℝ)| → concaveSpikeBase s ≤ (1 / c) * ((s - (k : ℝ)) ^ 2)⁻¹ := by
    intro s hs habs
    have habs_half : |s - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsin_sq : 4 * (s - (k : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 :=
      four_mul_sq_le_sin_pi_sub_sq' habs_half
    have hsin_shift : Real.sin (Real.pi * s) ^ 2 = Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 := by
      have heq : Real.pi * s = Real.pi * (s - (k : ℝ)) + k * Real.pi := by ring
      rw [heq, Real.sin_add_nat_mul_pi]
      rcases Nat.even_or_odd k with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    have hs_ge : (k : ℝ) / 2 ≤ s := by linarith [hs.1]
    have hs10 : (k : ℝ) ^ 10 / 1024 ≤ s ^ 10 := by
      have hpow := pow_le_pow_left₀ (by positivity) hs_ge 10
      linarith
    have hden_ge :
        c * (s - (k : ℝ)) ^ 2 ≤ 1 + s ^ 10 * Real.sin (Real.pi * s) ^ 2 := by
      rw [hsin_shift]
      have h1 : c * (s - (k : ℝ)) ^ 2 =
          ((k : ℝ) ^ 10 / 1024) * (4 * (s - (k : ℝ)) ^ 2) := by dsimp only [c]; ring
      have h2 : ((k : ℝ) ^ 10 / 1024) * (4 * (s - (k : ℝ)) ^ 2) ≤
          s ^ 10 * Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 :=
        mul_le_mul hs10 hsin_sq (by positivity) (by positivity)
      linarith
    have hpos : 0 < c * (s - (k : ℝ)) ^ 2 := by
      have hsq_pos : 0 < (s - (k : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact sq_pos_of_pos (lt_of_lt_of_le hδ_pos habs)
      exact mul_pos hc_pos hsq_pos
    dsimp only [concaveSpikeBase]
    have hc0 : c ≠ 0 := hc_pos.ne'
    have hs0 : (s - (k : ℝ)) ^ 2 ≠ 0 := by
      rw [← sq_abs]
      exact (sq_pos_of_pos (lt_of_lt_of_le hδ_pos habs)).ne'
    calc
      1 / (1 + s ^ 10 * Real.sin (Real.pi * s) ^ 2) ≤ 1 / (c * (s - (k : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos hden_ge
      _ = (1 / c) * ((s - (k : ℝ)) ^ 2)⁻¹ := by field_simp
  let g : ℝ → ℝ := fun s ↦ (1 / c) * ((s - (k : ℝ)) ^ 2)⁻¹
  have hright : ∫ s in ((k : ℝ) + δ)..((k : ℝ) + 1 / 2), concaveSpikeBase s ≤ 1 / (c * δ) := by
    have hg_cont : ContinuousOn g (Set.Icc ((k : ℝ) + δ) ((k : ℝ) + 1 / 2)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)
      exact pow_ne_zero 2 (by linarith [hs.1] : s - (k : ℝ) ≠ 0)
    have h1 := intervalIntegral.integral_mono_on hb hint_rb
      (hg_cont.intervalIntegrable_of_Icc hb) (fun s hs ↦
        htail s ⟨by linarith [hs.1], hs.2⟩ (by
          rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]))
    have hftc :
        ∫ s in ((k : ℝ) + δ)..((k : ℝ) + 1 / 2), g s =
          -(1 / c) * (((k : ℝ) + 1 / 2) - (k : ℝ))⁻¹ -
            -(1 / c) * (((k : ℝ) + δ) - (k : ℝ))⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -(1 / c) * (s - (k : ℝ))⁻¹) (f' := g) (fun s hs ↦ ?_)
        (hg_cont.intervalIntegrable_of_Icc hb)
      rw [Set.uIcc_of_le hb] at hs
      have hd : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ)) 1 s := (hasDerivAt_id' s).sub_const (k : ℝ)
      convert (hd.inv (by linarith [hs.1] : s - (k : ℝ) ≠ 0)).const_mul (-(1 / c)) using 1
      dsimp only [g]
      ring
    rw [hftc] at h1
    have hpos_b : 0 ≤ (1 / c) * (((k : ℝ) + 1 / 2) - (k : ℝ))⁻¹ := by
      have hsub : ((k : ℝ) + 1 / 2) - (k : ℝ) = 1 / 2 := by ring
      rw [hsub]
      positivity
    have hδ_eq : -(1 / c) * (((k : ℝ) + δ) - (k : ℝ))⁻¹ = -(1 / (c * δ)) := by
      simp only [add_sub_cancel_left]; field_simp
    rw [hδ_eq] at h1
    linarith
  have hleft : ∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) - δ), concaveSpikeBase s ≤ 1 / (c * δ) := by
    have hg_cont : ContinuousOn g (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) - δ)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)
      exact pow_ne_zero 2 (by linarith [hs.2] : s - (k : ℝ) ≠ 0)
    have h1 := intervalIntegral.integral_mono_on ha hint_al
      (hg_cont.intervalIntegrable_of_Icc ha) (fun s hs ↦
        htail s ⟨hs.1, by linarith [hs.2]⟩ (by
          rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]))
    have hftc :
        ∫ s in ((k : ℝ) - 1 / 2)..((k : ℝ) - δ), g s =
          -(1 / c) * (((k : ℝ) - δ) - (k : ℝ))⁻¹ -
            -(1 / c) * (((k : ℝ) - 1 / 2) - (k : ℝ))⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -(1 / c) * (s - (k : ℝ))⁻¹) (f' := g) (fun s hs ↦ ?_)
        (hg_cont.intervalIntegrable_of_Icc ha)
      rw [Set.uIcc_of_le ha] at hs
      have hd : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ)) 1 s := (hasDerivAt_id' s).sub_const (k : ℝ)
      convert (hd.inv (by linarith [hs.2] : s - (k : ℝ) ≠ 0)).const_mul (-(1 / c)) using 1
      dsimp only [g]
      ring
    rw [hftc] at h1
    have hpos_a : 0 ≤ -(1 / c) * (((k : ℝ) - 1 / 2) - (k : ℝ))⁻¹ := by
      have hsub : ((k : ℝ) - 1 / 2) - (k : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [hsub, inv_neg]
      have hsimp : -(1 / c) * -(1 / 2 : ℝ)⁻¹ = (1 / c) * (1 / 2 : ℝ)⁻¹ := by ring
      rw [hsimp]
      positivity
    have hδ_eq : -(1 / c) * (((k : ℝ) - δ) - (k : ℝ))⁻¹ = 1 / (c * δ) := by
      have hsub : ((k : ℝ) - δ) - (k : ℝ) = -δ := by ring
      rw [hsub, inv_neg]; field_simp
    rw [hδ_eq] at h1
    linarith
  have htot : 2 * δ + 2 / (c * δ) ≤ 514 / (k : ℝ) ^ 3 := by
    dsimp only [c, δ]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hcalc : 2 * (1 / (k : ℝ) ^ 5) + 2 / ((k : ℝ) ^ 10 / 256 * (1 / (k : ℝ) ^ 5)) =
        514 / (k : ℝ) ^ 5 := by
      field_simp
      ring
    rw [hcalc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hk_pos 3]
  have hsum2 : 1 / (c * δ) + 1 / (c * δ) = 2 / (c * δ) := by ring
  linarith

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-r * s)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / r) 0
    (fun N : ℕ ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-r * s)).integrableOn_Ioc)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun N : ℕ ↦ ?_)
  have hnorm :
      ∫ s in (0 : ℝ)..(N : ℝ), ‖Real.exp (-r * s)‖ =
        ∫ s in (0 : ℝ)..(N : ℝ), Real.exp (-r * s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hftc :
      ∫ s in (0 : ℝ)..(N : ℝ), Real.exp (-r * s) =
        -Real.exp (-r * (N : ℝ)) / r - -Real.exp (-r * 0) / r := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.exp (-r * s) / r) (f' := fun s : ℝ ↦ Real.exp (-r * s))
      (fun s _ ↦ ?_)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-r * s)).intervalIntegrable 0 N)
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (-r * Real.exp (-r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-r)).exp
    convert (he.neg.div_const r) using 1
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  rw [hnorm, hftc, mul_zero, Real.exp_zero]
  have hexp_nn : 0 ≤ Real.exp (-r * (N : ℝ)) / r := div_nonneg (Real.exp_pos _).le hr.le
  have h1 :
      -Real.exp (-r * (N : ℝ)) / r - -1 / r = 1 / r - Real.exp (-r * (N : ℝ)) / r := by
    ring
  linarith

private lemma integrableOn_concaveSpikeWeight : IntegrableOn concaveSpikeWeight (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_Ioi one_pos
  have hbase : IntegrableOn concaveSpikeBase (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_block_bound' (concaveSpikeBase_contDiff 0).continuous
      concaveSpikeBase_nonneg (by norm_num : (0 : ℝ) ≤ 514) fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    refine (concaveSpikeBase_block_integral_le hk).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hk_pos]
  exact hexp.add hbase

private lemma integrableOn_concaveSpikeMul : IntegrableOn concaveSpikeMul (Set.Ioi 0) := by
  have hexp_half : IntegrableOn (fun s : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * s)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Set.Ioi 0) := by
    refine hexp_half.mono'
      (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-s)).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.out.le
    rw [Real.norm_of_nonneg (mul_nonneg hs0 (Real.exp_pos _).le)]
    have hle : s ≤ 2 * Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
    have hexp_eq : Real.exp (s / 2) * Real.exp (-s) = Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      s * Real.exp (-s) ≤ (2 * Real.exp (s / 2)) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * s) := by rw [mul_assoc, hexp_eq]
  have h2 : IntegrableOn (fun s : ℝ ↦ max 0 s * concaveSpikeBase s) (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_block_bound'
      ((continuous_const.max continuous_id).mul (concaveSpikeBase_contDiff 0).continuous)
      (fun s ↦ mul_nonneg (le_max_left 0 s) (concaveSpikeBase_nonneg s))
      (by norm_num : (0 : ℝ) ≤ 1028) fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hb := concaveSpikeBase_block_integral_le hk
    have hmono := intervalIntegral.integral_mono_on
      (by linarith : (k : ℝ) - 1 / 2 ≤ (k : ℝ) + 1 / 2)
      (((continuous_const.max continuous_id).mul
        (concaveSpikeBase_contDiff 0).continuous).intervalIntegrable
          ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))
      (((concaveSpikeBase_contDiff 0).continuous.const_mul (2 * (k : ℝ))).intervalIntegrable
        (μ := volume) ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1, hk_ge2]
        have hs1 : s ≤ 2 * (k : ℝ) := by linarith [hs.2, hk_ge2]
        change max 0 s * concaveSpikeBase s ≤ 2 * (k : ℝ) * concaveSpikeBase s
        rw [max_eq_right hs0]
        exact mul_le_mul_of_nonneg_right hs1 (concaveSpikeBase_nonneg s))
    rw [intervalIntegral.integral_const_mul] at hmono
    dsimp only [Pi.mul_apply, id_eq] at hmono
    have hmul : (2 * (k : ℝ)) * (514 / (k : ℝ) ^ 3) = 1028 / (k : ℝ) ^ 2 := by
      have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
      ring
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * (k : ℝ))]
  have heq : EqOn (fun s : ℝ ↦ s * Real.exp (-s) + max 0 s * concaveSpikeBase s)
      concaveSpikeMul (Set.Ioi 0) := by
    intro s hs
    dsimp only [concaveSpikeMul, concaveSpikeWeight]
    rw [max_eq_right hs.out.le]
    ring
  exact (h1.add h2).congr_fun heq measurableSet_Ioi

private lemma integral_hasDerivAt_of_cont' {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    ⟨Set.univ, Filter.univ_mem, hg.aestronglyMeasurable⟩ hg.continuousAt

private lemma contDiff_integral_of_contDiff' {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ m g) :
    ContDiff ℝ (m + 1 : ℕ) (fun t ↦ ∫ s in (0 : ℝ)..t, g s) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (integral_hasDerivAt_of_cont' hg.continuous t).differentiableAt,
    by simp, ?_⟩
  have hderiv : deriv (fun u ↦ ∫ s in (0 : ℝ)..u, g s) = g :=
    funext fun t ↦ (integral_hasDerivAt_of_cont' hg.continuous t).deriv
  rwa [hderiv]

private lemma concaveMulTotal_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), concaveSpikeMul s := by
  have hint := integrableOn_concaveSpikeMul
  have h1 :
      (∫ s in (0 : ℝ)..(1 : ℝ), concaveSpikeMul s) ≤ ∫ s in Set.Ioi (0 : ℝ), concaveSpikeMul s := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        mul_nonneg hs.out.le (concaveSpikeWeight_pos s).le)
      (ae_of_all _ fun s hs ↦ hs.1)
  have h01 : 0 < ∫ s in (0 : ℝ)..(1 : ℝ), concaveSpikeMul s :=
    intervalIntegral.integral_pos zero_lt_one (concaveSpikeMul_contDiff 0).continuous.continuousOn
      (fun s hs ↦ mul_nonneg hs.1.le (concaveSpikeWeight_pos s).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (concaveSpikeWeight_pos _)⟩
  linarith

/-- **Erratum 5a (second-derivative boundary limits) counterexample** (`\label{lemma:1}`,
items 1–2): for all $n \ge 2$:
1. the smooth convex function
   $\kappa(t) = -5\ln(1 - t) + \frac{9}{4}\sin(-\frac{4}{3}\ln(1 - t))$
   belongs to $\mathcal{K}(n, 1)$ (`IsClassK n 1 κ` and `ConvexOn ℝ (Set.Ico 0 1) κ`), yet
   $t_k = 1 - \exp(-\frac{3}{4}(\arccos(-3/5) + 2\pi k)) \in [0, 1)$ satisfies $t_k \to 1^-$ and
   $\ddot{\kappa}(t_k) = 0$ for every $k \in \mathbb{N}$ (refuting
   $\lim_{t \to \tau^-} \ddot{\kappa}(t) = \infty$ even under convexity);
2. there exists a smooth concave class $\mathcal{M}(n, 1)$ function $\mu$ (`IsClassM n 1 μ` and
   `ConcaveOn ℝ (Set.Ici 0) μ`) and a constant $c < 0$ such that $\ddot{\mu}(k) \le c < 0$ for
   every $k \in \mathbb{N}$ (refuting $\lim_{t \to \infty} \ddot{\mu}(t) = 0$ even under
   concavity). -/
theorem erratum_lemma1_deriv2_limit_counterexample (n : ℕ) (hn : 2 ≤ n) :
    let κ : ℝ → ℝ := fun t ↦
      -5 * Real.log (1 - t) + (9 / 4 : ℝ) * Real.sin (-(4 / 3 : ℝ) * Real.log (1 - t))
    let tSeq : ℕ → ℝ := fun k ↦
      1 - Real.exp (-(3 / 4 : ℝ) * (Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ)))
    IsClassK n 1 κ ∧
    ConvexOn ℝ (Set.Ico 0 1) κ ∧
    (∀ k : ℕ,
      tSeq k ∈ Set.Ico (0 : ℝ) 1 ∧ iteratedDerivWithin 2 κ (Set.Ico 0 1) (tSeq k) = 0) ∧
    Tendsto tSeq atTop (nhdsWithin 1 (Set.Iio 1)) ∧
    ∃ μ : ℝ → ℝ,
      IsClassM n 1 μ ∧
      ConcaveOn ℝ (Set.Ici 0) μ ∧
      ∃ c : ℝ, c < 0 ∧ ∀ k : ℕ, iteratedDerivWithin 2 μ (Set.Ici 0) (k : ℝ) ≤ c := by
  intro κ tSeq
  let θ : ℝ → ℝ := fun t ↦ -(4 / 3 : ℝ) * Real.log (1 - t)
  have hθ_d1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt θ ((4 / 3 : ℝ) * (1 - t)⁻¹) t := by
    intro t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp t h1
    convert h2.const_mul (-(4 / 3 : ℝ)) using 1
    ring
  have hκ_d1 : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt κ ((5 + 3 * Real.cos (θ t)) * (1 - t)⁻¹) t := by
    intro t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    have hlog : HasDerivAt (fun s : ℝ ↦ -5 * Real.log (1 - s)) (5 * (1 - t)⁻¹) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp t h1
      convert hl.const_mul (-5 : ℝ) using 1
      ring
    have hsin :
        HasDerivAt (fun s : ℝ ↦ (9 / 4 : ℝ) * Real.sin (θ s))
          (3 * Real.cos (θ t) * (1 - t)⁻¹) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (θ s))
          (Real.cos (θ t) * ((4 / 3 : ℝ) * (1 - t)⁻¹)) t :=
        (Real.hasDerivAt_sin (θ t)).comp t (hθ_d1 t ht)
      convert hs.const_mul (9 / 4 : ℝ) using 1
      ring
    convert hlog.add hsin using 1
    ring
  have hκ_d2 : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (5 + 3 * Real.cos (θ s)) * (1 - s)⁻¹)
        ((5 + 3 * Real.cos (θ t) - 4 * Real.sin (θ t)) * ((1 - t)⁻¹) ^ 2) t := by
    intro t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
      convert h1.inv hpos.ne' using 1
      have hne : 1 - t ≠ 0 := hpos.ne'
      field_simp
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (θ s))
        (-Real.sin (θ t) * ((4 / 3 : ℝ) * (1 - t)⁻¹)) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ_d1 t ht)
    have hfac : HasDerivAt (fun s : ℝ ↦ 5 + 3 * Real.cos (θ s))
        (-4 * Real.sin (θ t) * (1 - t)⁻¹) t := by
      convert (hasDerivAt_const t (5 : ℝ)).add (hcos.const_mul (3 : ℝ)) using 1
      ring
    convert hfac.mul hinv using 1
    ring
  have hκ_d2_nonneg : ∀ t : ℝ, 0 ≤ 5 + 3 * Real.cos (θ t) - 4 * Real.sin (θ t) := by
    intro t
    have hcs :
        (3 * Real.cos (θ t) - 4 * Real.sin (θ t)) ^ 2 ≤
          25 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by
      nlinarith [sq_nonneg (4 * Real.cos (θ t) + 3 * Real.sin (θ t))]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
    nlinarith [sq_nonneg (5 + (3 * Real.cos (θ t) - 4 * Real.sin (θ t)))]
  have hK : IsClassK n 1 κ := by
    rw [isClassK_def]
    refine ⟨zero_lt_one, ?_, fun t ht ↦ ?_, by simp [κ], ?_⟩
    · intro t ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hlog : ContDiffAt ℝ n (fun s : ℝ ↦ Real.log (1 - s)) t :=
        (Real.contDiffAt_log.mpr hne).comp t (contDiffAt_const.sub contDiffAt_id)
      have hcd1 : ContDiffAt ℝ n (fun s : ℝ ↦ -5 * Real.log (1 - s)) t :=
        contDiffAt_const.mul hlog
      have hcd2 :
          ContDiffAt ℝ n (fun s : ℝ ↦ (9 / 4 : ℝ) * Real.sin (-(4 / 3 : ℝ) * Real.log (1 - s))) t :=
        contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp t (contDiffAt_const.mul hlog))
      exact (hcd1.add hcd2).contDiffWithinAt
    · rw [(hκ_d1 t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) t ht)]
      have hcos : -1 ≤ Real.cos (θ t) := Real.neg_one_le_cos _
      have hinv : 0 < (1 - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht.2)
      exact mul_pos (by linarith) hinv
    · have hlog_bot : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (nhdsWithin 1 (Set.Iio 1)) atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have hlim : Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
            (continuousAt_const.sub continuousAt_id).continuousWithinAt.tendsto
          simpa using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact sub_pos.mpr ht.out
      have hneg_top :
          Tendsto (fun t : ℝ ↦ -5 * Real.log (1 - t)) (nhdsWithin 1 (Set.Iio 1)) atTop :=
        tendsto_atTop_add_const_right (nhdsWithin 1 (Set.Iio 1)) 0
          (tendsto_neg_atBot_atTop.comp hlog_bot |>.const_mul_atTop (by norm_num : (0 : ℝ) < 5))
        |> fun h ↦ h.congr fun t ↦ by simp only [Function.comp_def]; ring
      have hκ_lower : ∀ t : ℝ, -5 * Real.log (1 - t) + (-3 : ℝ) ≤ κ t := fun t ↦ by
        have hsin := Real.abs_sin_le_one (θ t)
        rw [abs_le] at hsin
        dsimp [κ, θ]
        linarith
      exact tendsto_atTop_mono hκ_lower (hneg_top.atTop_add tendsto_const_nhds)
  have hκ_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) κ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico 0 1)
      ((isClassK_def n 1 κ).mp hK).2.1.continuousOn
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hκ_d1 t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hκ_d2 t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        have hpos : 0 < (1 - t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr ht.2))
        exact mul_nonneg (hκ_d2_nonneg t) hpos.le)
  have htSeq_prop : ∀ k : ℕ,
      tSeq k ∈ Set.Ico (0 : ℝ) 1 ∧ iteratedDerivWithin 2 κ (Set.Ico 0 1) (tSeq k) = 0 := by
    intro k
    let arg : ℝ := Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ)
    have harg_nn : 0 ≤ arg :=
      add_nonneg (Real.arccos_nonneg _) (mul_nonneg (by positivity) (Nat.cast_nonneg k))
    have hexp_pos : 0 < Real.exp (-(3 / 4 : ℝ) * arg) := Real.exp_pos _
    have hexp_le : Real.exp (-(3 / 4 : ℝ) * arg) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have htk_eq : tSeq k = 1 - Real.exp (-(3 / 4 : ℝ) * arg) := rfl
    have htk_mem : tSeq k ∈ Set.Ico (0 : ℝ) 1 := by
      rw [htk_eq]
      exact ⟨by linarith, by linarith⟩
    have hθ_tk : θ (tSeq k) = arg := by
      dsimp only [θ, tSeq, arg]
      have hsub : 1 - (1 - Real.exp (-(3 / 4 : ℝ) *
          (Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ)))) =
          Real.exp (-(3 / 4 : ℝ) * (Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ))) := by ring
      rw [hsub, Real.log_exp]
      ring
    have hcos_tk : Real.cos (θ (tSeq k)) = -3 / 5 := by
      rw [hθ_tk]
      dsimp only [arg]
      rw [show Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ) =
        Real.arccos (-3 / 5) + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_arccos (by norm_num) (by norm_num)]
    have hsin_tk : Real.sin (θ (tSeq k)) = 4 / 5 := by
      rw [hθ_tk]
      dsimp only [arg]
      rw [show Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ) =
        Real.arccos (-3 / 5) + (k : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_arccos]
      have hnum : (1 : ℝ) - (-3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
      rw [hnum, Real.sqrt_sq (by norm_num)]
    have hd2_eq :
        iteratedDerivWithin 2 κ (Set.Ico 0 1) (tSeq k) =
          (5 + 3 * Real.cos (θ (tSeq k)) - 4 * Real.sin (θ (tSeq k))) * ((1 - tSeq k)⁻¹) ^ 2 := by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
      have hcongr :
          derivWithin (derivWithin κ (Set.Ico 0 1)) (Set.Ico 0 1) (tSeq k) =
            derivWithin (fun s ↦ (5 + 3 * Real.cos (θ s)) * (1 - s)⁻¹) (Set.Ico 0 1) (tSeq k) :=
        derivWithin_congr
          (fun s hs ↦ (hκ_d1 s hs).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) s hs))
          ((hκ_d1 (tSeq k) htk_mem).hasDerivWithinAt.derivWithin
            ((uniqueDiffOn_Ico 0 1) (tSeq k) htk_mem))
      rw [hcongr]
      exact (hκ_d2 (tSeq k) htk_mem).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Ico 0 1) (tSeq k) htk_mem)
    refine ⟨htk_mem, ?_⟩
    rw [hd2_eq, hcos_tk, hsin_tk]
    ring
  have htSeq_lim : Tendsto tSeq atTop (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (htSeq_prop k).1.2⟩
    have hlin :
        Tendsto (fun k : ℕ ↦
          -(3 / 4 : ℝ) * (Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ)))
          atTop atBot := by
      have h1 :
          Tendsto (fun k : ℕ ↦ Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ))
            atTop atTop :=
        tendsto_atTop_add_const_left atTop _
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
      exact h1.const_mul_atTop_of_neg (by norm_num : -(3 / 4 : ℝ) < 0)
    have hexp :
        Tendsto (fun k : ℕ ↦ Real.exp
          (-(3 / 4 : ℝ) * (Real.arccos (-3 / 5) + 2 * Real.pi * (k : ℝ))))
          atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [tSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  let I₀ : ℝ := ∫ s in Set.Ioi (0 : ℝ), concaveSpikeWeight s
  let I₁ : ℝ := ∫ s in Set.Ioi (0 : ℝ), concaveSpikeMul s
  have hI₁_pos : 0 < I₁ := concaveMulTotal_pos
  let μ : ℝ → ℝ := fun t ↦
    ((∫ s in (0 : ℝ)..t, concaveSpikeMul s) +
      t * (I₀ - ∫ s in (0 : ℝ)..t, concaveSpikeWeight s)) / I₁
  have hμ_d1 : ∀ t : ℝ,
      HasDerivAt μ ((I₀ - ∫ s in (0 : ℝ)..t, concaveSpikeWeight s) / I₁) t := by
    intro t
    have h1 := integral_hasDerivAt_of_cont' (concaveSpikeMul_contDiff 0).continuous t
    have h2 : HasDerivAt (fun r : ℝ ↦ I₀ - ∫ s in (0 : ℝ)..r, concaveSpikeWeight s)
        (-concaveSpikeWeight t) t :=
      (integral_hasDerivAt_of_cont' (concaveSpikeWeight_contDiff 0).continuous t).const_sub I₀
    have hprod := (hasDerivAt_id' t).mul h2
    convert (h1.add hprod).div_const I₁ using 1
    dsimp only [concaveSpikeMul]
    ring
  have hμ_d2 : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ (I₀ - ∫ s in (0 : ℝ)..r, concaveSpikeWeight s) / I₁)
      (-concaveSpikeWeight t / I₁) t := by
    intro t
    have h2 : HasDerivAt (fun r : ℝ ↦ I₀ - ∫ s in (0 : ℝ)..r, concaveSpikeWeight s)
        (-concaveSpikeWeight t) t :=
      (integral_hasDerivAt_of_cont' (concaveSpikeWeight_contDiff 0).continuous t).const_sub I₀
    exact h2.div_const I₁
  have htail_pos : ∀ t : ℝ, 0 < I₀ - ∫ s in (0 : ℝ)..t, concaveSpikeWeight s := by
    intro t
    have h1 : (∫ s in (0 : ℝ)..t, concaveSpikeWeight s) < I₀ := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have hle0 : (∫ s in (0 : ℝ)..t, concaveSpikeWeight s) ≤ 0 := by
          rw [intervalIntegral.integral_symm]
          have hnn : 0 ≤ ∫ s in t..(0 : ℝ), concaveSpikeWeight s :=
            intervalIntegral.integral_nonneg (by linarith : t ≤ 0)
              (fun s _ ↦ (concaveSpikeWeight_pos s).le)
          linarith
        have hI₀_pos : 0 < I₀ := by
          have h01 : 0 < ∫ s in (0 : ℝ)..(1 : ℝ), concaveSpikeWeight s :=
            intervalIntegral.integral_pos zero_lt_one
              (concaveSpikeWeight_contDiff 0).continuous.continuousOn
              (fun s _ ↦ (concaveSpikeWeight_pos s).le)
              ⟨1 / 2, ⟨by norm_num, by norm_num⟩, concaveSpikeWeight_pos _⟩
          have hle : (∫ s in (0 : ℝ)..(1 : ℝ), concaveSpikeWeight s) ≤ I₀ := by
            rw [intervalIntegral.integral_of_le zero_le_one]
            exact setIntegral_mono_set integrableOn_concaveSpikeWeight
              (Eventually.of_forall fun s ↦ (concaveSpikeWeight_pos s).le)
              (ae_of_all _ fun s hs ↦ hs.1)
          linarith
        linarith
      · have hlt :
            (∫ s in (0 : ℝ)..t, concaveSpikeWeight s) <
              ∫ s in (0 : ℝ)..(t + 1), concaveSpikeWeight s := by
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            ((concaveSpikeWeight_contDiff 0).continuous.intervalIntegrable (μ := volume) 0 t)
            ((concaveSpikeWeight_contDiff 0).continuous.intervalIntegrable t (t + 1))
          have hpos1 : 0 < ∫ s in t..(t + 1), concaveSpikeWeight s :=
            intervalIntegral.integral_pos (by linarith)
              (concaveSpikeWeight_contDiff 0).continuous.continuousOn
              (fun s _ ↦ (concaveSpikeWeight_pos s).le)
              ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, concaveSpikeWeight_pos _⟩
          linarith
        have hle : (∫ s in (0 : ℝ)..(t + 1), concaveSpikeWeight s) ≤ I₀ := by
          rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ t + 1)]
          exact setIntegral_mono_set integrableOn_concaveSpikeWeight
            (Eventually.of_forall fun s ↦ (concaveSpikeWeight_pos s).le)
            (ae_of_all _ fun s hs ↦ hs.1)
        linarith
    linarith
  have hμ_cd : ContDiff ℝ n μ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have h1 := contDiff_integral_of_contDiff' (concaveSpikeMul_contDiff m)
    have h2 := contDiff_id.mul
      ((contDiff_const (c := I₀)).sub
        (contDiff_integral_of_contDiff' (concaveSpikeWeight_contDiff m)))
    exact (h1.add h2).div_const I₁
  have hμ_lim : Tendsto μ atTop (nhds 1) := by
    have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_concaveSpikeMul tendsto_id
    have hsqueeze :
        Tendsto (fun t : ℝ ↦ t * (I₀ - ∫ s in (0 : ℝ)..t, concaveSpikeWeight s))
          atTop (nhds 0) := by
      refine squeeze_zero' (g := fun t : ℝ ↦ I₁ - ∫ s in (0 : ℝ)..t, concaveSpikeMul s)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ mul_nonneg ht (htail_pos t).le)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) ?_
      · have htail_eq :
            I₀ - ∫ s in (0 : ℝ)..t, concaveSpikeWeight s =
              ∫ s in Set.Ioi t, concaveSpikeWeight s := by
          have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (integrableOn_concaveSpikeWeight.mono_set Ioc_subset_Ioi_self)
            (integrableOn_concaveSpikeWeight.mono_set (Ioi_subset_Ioi ht))
          rw [Set.Ioc_union_Ioi_eq_Ioi ht, ← intervalIntegral.integral_of_le ht] at hsplit
          dsimp only [I₀]
          linarith
        have hmul_eq :
            I₁ - ∫ s in (0 : ℝ)..t, concaveSpikeMul s =
              ∫ s in Set.Ioi t, concaveSpikeMul s := by
          have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (integrableOn_concaveSpikeMul.mono_set Ioc_subset_Ioi_self)
            (integrableOn_concaveSpikeMul.mono_set (Ioi_subset_Ioi ht))
          rw [Set.Ioc_union_Ioi_eq_Ioi ht, ← intervalIntegral.integral_of_le ht] at hsplit
          dsimp only [I₁]
          linarith
        rw [htail_eq, hmul_eq, ← integral_const_mul]
        refine setIntegral_mono_on
          ((integrableOn_concaveSpikeWeight.mono_set (Ioi_subset_Ioi ht)).const_mul t)
          (integrableOn_concaveSpikeMul.mono_set (Ioi_subset_Ioi ht))
          measurableSet_Ioi fun s hs ↦ ?_
        dsimp only [concaveSpikeMul]
        exact mul_le_mul_of_nonneg_right hs.out.le (concaveSpikeWeight_pos s).le
      · simpa [I₁] using (tendsto_const_nhds (x := I₁)).sub hlim1
    have hsum := hlim1.add hsqueeze
    rw [add_zero] at hsum
    have hdiv := hsum.div_const I₁
    rwa [div_self hI₁_pos.ne'] at hdiv
  have hM : IsClassM n 1 μ := by
    have hmono : StrictMonoOn μ (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hμ_cd.continuous.continuousOn fun t _ ↦ ?_
      rw [(hμ_d1 t).deriv]
      exact div_pos (htail_pos t) hI₁_pos
    rw [isClassM_def]
    refine ⟨zero_lt_one, hμ_cd.contDiffOn, fun t ht ↦ ?_, by simp [μ], fun t ht ↦ ⟨?_, ?_⟩, hμ_lim⟩
    · rw [(hμ_d1 t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
      exact div_pos (htail_pos t) hI₁_pos
    · rcases eq_or_lt_of_le ht with rfl | ht0
      · simp [μ]
      · simpa [μ] using (hmono self_mem_Ici ht ht0).le
    · have ht1 : μ t < μ (t + 1) :=
        hmono ht (by simp only [Set.mem_Ici]; linarith [ht.out]) (by linarith)
      have hge : ∀ s ∈ Set.Ici (t + 1), μ (t + 1) ≤ μ s := fun s hs ↦
        hmono.monotoneOn (by simp only [Set.mem_Ici]; linarith [ht.out])
          (show 0 ≤ s by linarith [ht.out, hs.out]) hs.out
      have hle1 : μ (t + 1) ≤ 1 :=
        ge_of_tendsto hμ_lim (eventually_atTop.mpr ⟨t + 1, hge⟩)
      exact ht1.trans_le hle1
  have hμ_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) μ := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hμ_cd.continuous.continuousOn
      (fun t _ ↦ (hμ_d1 t).hasDerivWithinAt) (fun t _ ↦ (hμ_d2 t).hasDerivWithinAt) fun t _ ↦ ?_
    have hpos : 0 < concaveSpikeWeight t := concaveSpikeWeight_pos t
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hI₁_pos.le
  refine ⟨hK, hκ_conv, htSeq_prop, htSeq_lim, μ, hM, hμ_conc, -1 / I₁,
    div_neg_of_neg_of_pos (by norm_num) hI₁_pos, fun k ↦ ?_⟩
  have hk_nn : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg k
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
  have hcongr :
      derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) (k : ℝ) =
        derivWithin (fun r : ℝ ↦ (I₀ - ∫ s in (0 : ℝ)..r, concaveSpikeWeight s) / I₁)
          (Set.Ici 0) (k : ℝ) :=
    derivWithin_congr
      (fun s hs ↦ (hμ_d1 s).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) s hs))
      ((hμ_d1 (k : ℝ)).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) (k : ℝ) hk_nn))
  rw [hcongr, (hμ_d2 (k : ℝ)).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) (k : ℝ) hk_nn)]
  have hsin_k : Real.sin (Real.pi * (k : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi k
  have hbase_k : concaveSpikeBase (k : ℝ) = 1 := by
    simp [concaveSpikeBase, hsin_k]
  have hw_k : 1 ≤ concaveSpikeWeight (k : ℝ) := by
    dsimp only [concaveSpikeWeight]
    rw [hbase_k]
    linarith [Real.exp_pos (-(k : ℝ))]
  exact div_le_div_of_nonneg_right (by linarith) hI₁_pos.le

end Lemma1SecondDerivativeLimits

end Papers.arxiv_2112_08496

end

