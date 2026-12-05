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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 1 Non-Integrability Erratum (`README.md#formalization-notes`, Erratum 5b)

This module constructs compiling Lean 4 counterexamples on genuine mathematical carriers
satisfying all standing hypotheses of Shakouri and Assadian (`arXiv:2112.08496v1`), witnessing
the $\dot{\mu}^\alpha$-integrability discrepancy in Lemma 1 (`\label{lemma:1}`, item 4; Erratum 5b
in `README.md#formalization-notes`; see `Lemma1LimitCounterexamples.lean` for Erratum 5a on
items 1–2):

- `Papers.arxiv_2112_08496.unboundedSpikeClassM`: constructive $C^\infty$ class
  $\mathcal{M}(n, 1)$ function whose first derivative $\dot{\mu}(t)$ has narrow integrable spikes
  satisfying $\dot{\mu}(k) \ge c k^2 \to \infty$ as $k \to \infty$.
- `Papers.arxiv_2112_08496.erratum_lemma1_item4_nonintegrable_counterexample`: proves for all
  $n \ge 1$ and $\alpha = 2 \ge 1$ that `unboundedSpikeClassM` belongs to $\mathcal{M}(n, 1)$
  while $\dot{\mu}^2$ is not integrable on $(0, \infty)$ (so $\int_0^t \dot{\mu}(s)^2\,\mathrm{d}s
  \to \infty$ and defines no class $\mathcal{M}(n, \tau')$ function).

## Source correspondence

Corresponds to Erratum 5b in `README.md#formalization-notes` for
`root.tex` (`arXiv:2112.08496v1`, item 4).

## Formalization Notes

Theorem-level counterexamples on genuine carriers for Erratum 5b.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

section Lemma1SpikeAndLimits

private lemma two_mul_le_sin_pi_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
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

private lemma four_mul_sq_le_sin_pi_sub_sq {x x₀ : ℝ} (habs : |x - x₀| ≤ 1 / 2) :
    4 * (x - x₀) ^ 2 ≤ Real.sin (Real.pi * (x - x₀)) ^ 2 := by
  rw [abs_le] at habs
  rcases le_or_gt 0 (x - x₀) with hnn | hneg
  · have h1 := two_mul_le_sin_pi_mul hnn habs.2
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    linarith
  · have h1 := two_mul_le_sin_pi_mul (by linarith : 0 ≤ -(x - x₀)) (by linarith)
    have hsin_neg : Real.sin (Real.pi * -(x - x₀)) = -Real.sin (Real.pi * (x - x₀)) := by
      rw [mul_neg, Real.sin_neg]
    rw [hsin_neg] at h1
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    linarith

private lemma spike_block_integral_le {c δ M A a b x₀ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (_hM : 0 ≤ M) (hA : 0 ≤ A) (ha : a ≤ x₀ - δ) (hb : x₀ + δ ≤ b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_top : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (hf_tail : ∀ x ∈ Set.Icc a b, δ ≤ |x - x₀| → f x ≤ A / (1 + c * (x - x₀) ^ 2)) :
    ∫ x in a..b, f x ≤ 2 * M * δ + 2 * A / (c * δ) := by
  have hl_le_r : x₀ - δ ≤ x₀ + δ := by linarith
  have hint_al : IntervalIntegrable f volume a (x₀ - δ) :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ha
  have hint_lr : IntervalIntegrable f volume (x₀ - δ) (x₀ + δ) :=
    (hf_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hl_le_r
  have hint_rb : IntervalIntegrable f volume (x₀ + δ) b :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hb
  have hsplit :
      ∫ x in a..b, f x =
        (∫ x in a..(x₀ - δ), f x) + (∫ x in (x₀ - δ)..(x₀ + δ), f x) +
          (∫ x in (x₀ + δ)..b, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_al.trans hint_lr) hint_rb,
      ← intervalIntegral.integral_add_adjacent_intervals hint_al hint_lr]
  have hmid : ∫ x in (x₀ - δ)..(x₀ + δ), f x ≤ 2 * M * δ := by
    have h1 := intervalIntegral.integral_mono_on hl_le_r hint_lr
      (Continuous.intervalIntegrable continuous_const _ _)
      (fun x hx ↦ hf_top x ⟨ha.trans hx.1, hx.2.trans hb⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  let g : ℝ → ℝ := fun x ↦ (A / c) * ((x - x₀) ^ 2)⁻¹
  have hright : ∫ x in (x₀ + δ)..b, f x ≤ A / (c * δ) := by
    have hg_cont : ContinuousOn g (Set.Icc (x₀ + δ) b) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (by linarith [hx.1] : x - x₀ ≠ 0)
    have h1 : ∫ x in (x₀ + δ)..b, f x ≤ ∫ x in (x₀ + δ)..b, g x := by
      refine intervalIntegral.integral_mono_on hb hint_rb
        (hg_cont.intervalIntegrable_of_Icc hb) (fun x hx ↦ ?_)
      have hx_ab : x ∈ Set.Icc a b := ⟨by linarith [hx.1], hx.2⟩
      have habs : δ ≤ |x - x₀| := by
        rw [abs_of_pos (by linarith [hx.1])]
        linarith [hx.1]
      have ht := hf_tail x hx_ab habs
      have hpos : 0 < c * (x - x₀) ^ 2 := mul_pos hc (sq_pos_of_pos (by linarith [hx.1]))
      refine ht.trans ?_
      dsimp only [g]
      have hc0 : c ≠ 0 := hc.ne'
      have hx0 : (x - x₀) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1] : x - x₀ ≠ 0)
      calc
        A / (1 + c * (x - x₀) ^ 2) ≤ A / (c * (x - x₀) ^ 2) :=
          div_le_div_of_nonneg_left hA hpos (by linarith)
        _ = (A / c) * ((x - x₀) ^ 2)⁻¹ := by field_simp
    have hftc : ∫ x in (x₀ + δ)..b, g x = -(A / c) * (b - x₀)⁻¹ - -(A / c) * ((x₀ + δ) - x₀)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -(A / c) * (x - x₀)⁻¹) (f' := g) (fun x hx ↦ ?_)
        (hg_cont.intervalIntegrable_of_Icc hb)
      rw [Set.uIcc_of_le hb] at hx
      have hd : HasDerivAt (fun u : ℝ ↦ u - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
      convert (hd.inv (by linarith [hx.1] : x - x₀ ≠ 0)).const_mul (-(A / c)) using 1
      dsimp only [g]
      ring
    have hneg_b : 0 ≤ (A / c) * (b - x₀)⁻¹ := by
      have hb_pos : 0 < b - x₀ := by linarith
      positivity
    rw [hftc] at h1
    have hδ_eq : -(A / c) * ((x₀ + δ) - x₀)⁻¹ = -(A / (c * δ)) := by
      simp only [add_sub_cancel_left]
      field_simp
    rw [hδ_eq] at h1
    linarith
  have hleft : ∫ x in a..(x₀ - δ), f x ≤ A / (c * δ) := by
    have hg_cont : ContinuousOn g (Set.Icc a (x₀ - δ)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (by linarith [hx.2] : x - x₀ ≠ 0)
    have h1 : ∫ x in a..(x₀ - δ), f x ≤ ∫ x in a..(x₀ - δ), g x := by
      refine intervalIntegral.integral_mono_on ha hint_al
        (hg_cont.intervalIntegrable_of_Icc ha) (fun x hx ↦ ?_)
      have hx_ab : x ∈ Set.Icc a b := ⟨hx.1, by linarith [hx.2]⟩
      have habs : δ ≤ |x - x₀| := by
        rw [abs_of_neg (by linarith [hx.2])]
        linarith [hx.2]
      have ht := hf_tail x hx_ab habs
      have hpos : 0 < c * (x - x₀) ^ 2 := mul_pos hc (sq_pos_of_ne_zero (by linarith [hx.2]))
      refine ht.trans ?_
      dsimp only [g]
      have hc0 : c ≠ 0 := hc.ne'
      have hx0 : (x - x₀) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.2] : x - x₀ ≠ 0)
      calc
        A / (1 + c * (x - x₀) ^ 2) ≤ A / (c * (x - x₀) ^ 2) :=
          div_le_div_of_nonneg_left hA hpos (by linarith)
        _ = (A / c) * ((x - x₀) ^ 2)⁻¹ := by field_simp
    have hftc : ∫ x in a..(x₀ - δ), g x = -(A / c) * ((x₀ - δ) - x₀)⁻¹ - -(A / c) * (a - x₀)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -(A / c) * (x - x₀)⁻¹) (f' := g) (fun x hx ↦ ?_)
        (hg_cont.intervalIntegrable_of_Icc ha)
      rw [Set.uIcc_of_le ha] at hx
      have hd : HasDerivAt (fun u : ℝ ↦ u - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
      convert (hd.inv (by linarith [hx.2] : x - x₀ ≠ 0)).const_mul (-(A / c)) using 1
      dsimp only [g]
      ring
    have hneg_a : 0 ≤ -(A / c) * (a - x₀)⁻¹ := by
      have ha_neg : a - x₀ < 0 := by linarith
      have hinv_neg : (a - x₀)⁻¹ < 0 := inv_lt_zero.mpr ha_neg
      nlinarith [div_nonneg hA hc.le]
    rw [hftc] at h1
    have hδ_eq : -(A / c) * ((x₀ - δ) - x₀)⁻¹ = A / (c * δ) := by
      have hsub : (x₀ - δ) - x₀ = -δ := by ring
      rw [hsub, inv_neg]
      field_simp
    rw [hδ_eq] at h1
    linarith
  have hsum_eq : A / (c * δ) + 2 * M * δ + A / (c * δ) = 2 * M * δ + 2 * A / (c * δ) := by ring
  linarith

private lemma sum_inv_sq_Icc_two_le (N : ℕ) :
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

private lemma integrableOn_Ioi_of_block_bound {f : ℝ → ℝ} (hf_cont : Continuous f)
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
    simpa using mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_two_le (N + 1)) hC
  linarith [hpart N]

private lemma sin_pi_sub_nat_sq (s : ℝ) (k : ℕ) :
    Real.sin (Real.pi * s) ^ 2 = Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 := by
  have heq : Real.pi * s = Real.pi * (s - (k : ℝ)) + k * Real.pi := by ring
  rw [heq, Real.sin_add_nat_mul_pi]
  rcases Nat.even_or_odd k with he | ho
  · simp [he.neg_one_pow]
  · simp [ho.neg_one_pow]

/-- Base oscillatory denominator $1 / (1 + s^8 \sin^2(\pi s))$ for the spike counterexample. -/
noncomputable def spikeBase (s : ℝ) : ℝ :=
  1 / (1 + s ^ 8 * Real.sin (Real.pi * s) ^ 2)

/-- Spike term $s^2 / (1 + s^8 \sin^2(\pi s))$ whose $L^1$ integral is finite while its $L^2$
integral diverges. -/
noncomputable def spikeTerm (s : ℝ) : ℝ :=
  s ^ 2 * spikeBase s

/-- Strictly positive integrable weight $e^{-s} + s^2 / (1 + s^8 \sin^2(\pi s))$. -/
noncomputable def spikeWeight (s : ℝ) : ℝ :=
  Real.exp (-s) + spikeTerm s

private lemma spikeBase_contDiff (n : ℕ) : ContDiff ℝ n spikeBase := by
  refine contDiff_const.div ?_ fun s ↦ ?_
  · fun_prop
  · have hnn : 0 ≤ s ^ 8 * Real.sin (Real.pi * s) ^ 2 := by positivity
    linarith

private lemma spikeTerm_contDiff (n : ℕ) : ContDiff ℝ n spikeTerm :=
  (contDiff_id.pow 2).mul (spikeBase_contDiff n)

private lemma spikeWeight_contDiff (n : ℕ) : ContDiff ℝ n spikeWeight :=
  ((contDiff_id.neg).exp).add (spikeTerm_contDiff n)

private lemma spikeBase_nonneg (s : ℝ) : 0 ≤ spikeBase s := by
  dsimp only [spikeBase]
  positivity

private lemma spikeBase_le_one (s : ℝ) : spikeBase s ≤ 1 := by
  dsimp only [spikeBase]
  have hnn : 0 ≤ s ^ 8 * Real.sin (Real.pi * s) ^ 2 := by positivity
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma spikeWeight_pos (s : ℝ) : 0 < spikeWeight s := by
  have h1 : 0 < Real.exp (-s) := Real.exp_pos _
  have h2 : 0 ≤ spikeTerm s := mul_nonneg (sq_nonneg s) (spikeBase_nonneg s)
  dsimp only [spikeWeight]
  linarith

private lemma spikeBase_block_tail {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    spikeBase s ≤ 1 / (1 + ((k : ℝ) ^ 8 / 64) * (s - (k : ℝ)) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have habs_half : |s - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsin_sq : 4 * (s - (k : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 :=
    four_mul_sq_le_sin_pi_sub_sq habs_half
  have hs_ge : (k : ℝ) / 2 ≤ s := by linarith [hs.1]
  have hs8 : (k : ℝ) ^ 8 / 256 ≤ s ^ 8 := by
    have hpow := pow_le_pow_left₀ (by positivity) hs_ge 8
    linarith
  have hden_ge :
      1 + ((k : ℝ) ^ 8 / 64) * (s - (k : ℝ)) ^ 2 ≤ 1 + s ^ 8 * Real.sin (Real.pi * s) ^ 2 := by
    rw [sin_pi_sub_nat_sq s k]
    have h1 : ((k : ℝ) ^ 8 / 64) * (s - (k : ℝ)) ^ 2 =
        ((k : ℝ) ^ 8 / 256) * (4 * (s - (k : ℝ)) ^ 2) := by ring
    have h2 : ((k : ℝ) ^ 8 / 256) * (4 * (s - (k : ℝ)) ^ 2) ≤
        s ^ 8 * Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 :=
      mul_le_mul hs8 hsin_sq (by positivity) (by positivity)
    linarith
  have hpos : 0 < 1 + ((k : ℝ) ^ 8 / 64) * (s - (k : ℝ)) ^ 2 := by positivity
  dsimp only [spikeBase]
  exact div_le_div_of_nonneg_left zero_le_one hpos hden_ge

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
    (fun N : ℕ ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).integrableOn_Ioc)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun N : ℕ ↦ ?_)
  have hnorm :
      ∫ s in (0 : ℝ)..(N : ℝ), ‖Real.exp (-s)‖ = ∫ s in (0 : ℝ)..(N : ℝ), Real.exp (-s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hftc : ∫ s in (0 : ℝ)..(N : ℝ), Real.exp (-s) = -Real.exp (-(N : ℝ)) - -Real.exp (-0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.exp (-s)) (f' := fun s : ℝ ↦ Real.exp (-s)) (fun s _ ↦ ?_)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).intervalIntegrable 0 N)
    convert ((hasDerivAt_id' s).neg.exp).neg using 1
    simp
  rw [hnorm, hftc, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(N : ℝ))]

private lemma integrableOn_spikeWeight : IntegrableOn spikeWeight (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi_zero
  have hterm : IntegrableOn spikeTerm (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_block_bound (spikeTerm_contDiff 0).continuous
      (fun s ↦ mul_nonneg (sq_nonneg s) (spikeBase_nonneg s)) (by norm_num : (0 : ℝ) ≤ 520)
      fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    let δ : ℝ := 1 / (k : ℝ) ^ 4
    let c : ℝ := (k : ℝ) ^ 8 / 64
    let A : ℝ := 4 * (k : ℝ) ^ 2
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp only [δ]
      have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num) hk_ge2 4
        norm_num at h
        exact h
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hb := spike_block_integral_le (c := c) (δ := δ) (M := A) (A := A)
      (a := (k : ℝ) - 1 / 2) (b := (k : ℝ) + 1 / 2) (x₀ := (k : ℝ))
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith) (by linarith)
      (spikeTerm_contDiff 0).continuous.continuousOn
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1, hk_ge2]
        have hs1 : s ≤ 2 * (k : ℝ) := by linarith [hs.2, hk_ge2]
        have hsq : s ^ 2 ≤ A := by dsimp only [A]; nlinarith
        dsimp only [spikeTerm]
        exact (mul_le_of_le_one_right (sq_nonneg s) (spikeBase_le_one s)).trans hsq)
      (fun s hs _ ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1, hk_ge2]
        have hs1 : s ≤ 2 * (k : ℝ) := by linarith [hs.2, hk_ge2]
        have hsq : s ^ 2 ≤ A := by dsimp only [A]; nlinarith
        have htail := spikeBase_block_tail hk hs
        rw [one_div] at htail
        dsimp only [spikeTerm, c]
        exact mul_le_mul hsq htail (spikeBase_nonneg s) (by positivity))
    refine hb.trans (le_of_eq ?_)
    dsimp only [A, c, δ]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
    ring
  exact hexp.add hterm

private lemma integral_hasDerivAt_of_cont {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    ⟨Set.univ, Filter.univ_mem, hg.aestronglyMeasurable⟩ hg.continuousAt

private lemma contDiff_integral_of_contDiff {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ m g) :
    ContDiff ℝ (m + 1 : ℕ) (fun t ↦ ∫ s in (0 : ℝ)..t, g s) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (integral_hasDerivAt_of_cont hg.continuous t).differentiableAt,
    by simp, ?_⟩
  have hderiv : deriv (fun u ↦ ∫ s in (0 : ℝ)..u, g s) = g :=
    funext fun t ↦ (integral_hasDerivAt_of_cont hg.continuous t).deriv
  rwa [hderiv]

/-- Constructive $C^\infty$ class $\mathcal{M}(n, 1)$ function whose derivative has unbounded
integrable spikes $\dot{\mu}(k) \ge c k^2 \to \infty$ as $k \to \infty$. -/
noncomputable def unboundedSpikeClassM (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, spikeWeight s) / (∫ s in Set.Ioi (0 : ℝ), spikeWeight s)

private lemma spikeTotal_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), spikeWeight s := by
  have hint := integrableOn_spikeWeight
  have h1 : (∫ s in (0 : ℝ)..(1 : ℝ), spikeWeight s) ≤ ∫ s in Set.Ioi (0 : ℝ), spikeWeight s := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hint (Eventually.of_forall fun s ↦ (spikeWeight_pos s).le)
      (ae_of_all _ fun s hs ↦ hs.1)
  have h01 : 0 < ∫ s in (0 : ℝ)..(1 : ℝ), spikeWeight s :=
    intervalIntegral.integral_pos zero_lt_one (spikeWeight_contDiff 0).continuous.continuousOn
      (fun s _ ↦ (spikeWeight_pos s).le) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, spikeWeight_pos _⟩
  linarith

private lemma unboundedSpikeClassM_isClassM (n : ℕ) :
    IsClassM n 1 unboundedSpikeClassM := by
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  have hI : 0 < I := spikeTotal_pos
  have hint : IntegrableOn spikeWeight (Set.Ioi 0) := integrableOn_spikeWeight
  have hcd : ContDiff ℝ n unboundedSpikeClassM := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ((contDiff_integral_of_contDiff (spikeWeight_contDiff 0)).div_const I).of_le
        (by decide)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      exact (contDiff_integral_of_contDiff (spikeWeight_contDiff m)).div_const I
  have hderiv : ∀ t : ℝ, HasDerivAt unboundedSpikeClassM (spikeWeight t / I) t := fun t ↦ by
    change HasDerivAt (fun x ↦ (∫ s in (0 : ℝ)..x, spikeWeight s) / I) (spikeWeight t / I) t
    exact (integral_hasDerivAt_of_cont (spikeWeight_contDiff 0).continuous t).div_const I
  have htend : Tendsto unboundedSpikeClassM atTop (nhds 1) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have h2 : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, spikeWeight s) / I) atTop (nhds (I / I)) :=
      h1.div_const I
    rw [div_self hI.ne'] at h2
    exact h2
  have hmono : StrictMonoOn unboundedSpikeClassM (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcd.continuous.continuousOn fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    exact div_pos (spikeWeight_pos t) hI
  rw [isClassM_def]
  refine ⟨zero_lt_one, hcd.contDiffOn, fun t ht ↦ ?_, by simp [unboundedSpikeClassM],
    fun t ht ↦ ⟨?_, ?_⟩, htend⟩
  · rw [(hderiv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
    exact div_pos (spikeWeight_pos t) hI
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [unboundedSpikeClassM]
    · simpa [unboundedSpikeClassM] using (hmono self_mem_Ici ht ht0).le
  · have ht1 : unboundedSpikeClassM t < unboundedSpikeClassM (t + 1) :=
      hmono ht (by simp only [Set.mem_Ici]; linarith [ht.out]) (by linarith)
    have hge : ∀ s ∈ Set.Ici (t + 1), unboundedSpikeClassM (t + 1) ≤ unboundedSpikeClassM s :=
      fun s hs ↦ hmono.monotoneOn (by simp only [Set.mem_Ici]; linarith [ht.out])
        (show 0 ≤ s by linarith [ht.out, hs.out]) hs.out
    have hle1 : unboundedSpikeClassM (t + 1) ≤ 1 :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨t + 1, hge⟩)
    exact ht1.trans_le hle1

/-- **Erratum 5b (non-integrability) counterexample** (`\label{lemma:1}`, item 4):
for any $n \ge 1$ and $\alpha = 2 \ge 1$, the smooth function `unboundedSpikeClassM` belongs to
$\mathcal{M}(n, 1)$, yet $\dot{\mu}(s)^2$ is not integrable on $(0, \infty)$ (so
$\int_0^t \dot{\mu}(s)^2\,\mathrm{d}s \to \infty$ and cannot define a class $\mathcal{M}$
function). -/
theorem erratum_lemma1_item4_nonintegrable_counterexample (n : ℕ) (_hn : 1 ≤ n) :
    IsClassM n 1 unboundedSpikeClassM ∧
    ¬ IntegrableOn (fun s ↦ (derivWithin unboundedSpikeClassM (Set.Ici 0) s) ^ (2 : ℝ))
      (Set.Ioi 0) := by
  refine ⟨unboundedSpikeClassM_isClassM n, fun hint_sq ↦ ?_⟩
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  have hI : 0 < I := spikeTotal_pos
  have hderiv_eq : ∀ s ∈ Set.Ici (0 : ℝ),
      derivWithin unboundedSpikeClassM (Set.Ici 0) s = spikeWeight s / I := by
    intro s hs
    have hd : HasDerivAt unboundedSpikeClassM (spikeWeight s / I) s := by
      change HasDerivAt (fun x ↦ (∫ r in (0 : ℝ)..x, spikeWeight r) / I) (spikeWeight s / I) s
      exact (integral_hasDerivAt_of_cont (spikeWeight_contDiff 0).continuous s).div_const I
    exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) s hs)
  have hblock_sq : ∀ k : ℕ, 2 ≤ k →
      (1 / 4097 ^ 2) / I ^ 2 ≤
        ∫ s in (k : ℝ)..((k : ℝ) + 1 / (k : ℝ) ^ 4),
          (derivWithin unboundedSpikeClassM (Set.Ici 0) s) ^ (2 : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    let δ : ℝ := 1 / (k : ℝ) ^ 4
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_one : δ ≤ 1 := by
      dsimp only [δ]
      have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num) hk_ge2 4
        norm_num at h
        exact h
      rw [div_le_one (by positivity)]
      linarith
    have hlow : ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + δ),
        (1 / 4097 ^ 2) / I ^ 2 * (k : ℝ) ^ 4 ≤
          (derivWithin unboundedSpikeClassM (Set.Ici 0) s) ^ (2 : ℝ) := by
      intro s hs
      have hs_nn : s ∈ Set.Ici (0 : ℝ) := hk_pos.le.trans hs.1
      rw [hderiv_eq s hs_nn, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsin_le : Real.sin (Real.pi * s) ^ 2 ≤ 16 / (k : ℝ) ^ 8 := by
        rw [sin_pi_sub_nat_sq s k]
        have habs1 : |Real.sin (Real.pi * (s - (k : ℝ)))| ≤ |Real.pi * (s - (k : ℝ))| :=
          Real.abs_sin_le_abs
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d2.le.trans (by norm_num)
        have hsub_nn : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr hs.1
        have hsub_le : s - (k : ℝ) ≤ δ := by linarith [hs.2]
        have habs2 : |Real.pi * (s - (k : ℝ))| ≤ 4 * δ := by
          rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hsub_nn)]
          exact mul_le_mul hpi4 hsub_le hsub_nn (by norm_num)
        have hsq : Real.sin (Real.pi * (s - (k : ℝ))) ^ 2 ≤ (4 * δ) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (habs1.trans habs2) 2
        refine hsq.trans (le_of_eq ?_)
        dsimp only [δ]
        field_simp
        ring
      have hs8_le : s ^ 8 ≤ 256 * (k : ℝ) ^ 8 := by
        have hs_le_2k : s ≤ 2 * (k : ℝ) := by linarith [hs.2]
        have hpow := pow_le_pow_left₀ (by linarith [hs.1]) hs_le_2k 8
        linarith
      have hden_le : 1 + s ^ 8 * Real.sin (Real.pi * s) ^ 2 ≤ 4097 := by
        have hprod :
            s ^ 8 * Real.sin (Real.pi * s) ^ 2 ≤ (256 * (k : ℝ) ^ 8) * (16 / (k : ℝ) ^ 8) :=
          mul_le_mul hs8_le hsin_le (sq_nonneg _) (by positivity)
        have hsimp : (256 * (k : ℝ) ^ 8) * (16 / (k : ℝ) ^ 8) = 4096 := by
          have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
          ring
        linarith
      have hbase_ge : (1 : ℝ) / 4097 ≤ spikeBase s := by
        dsimp only [spikeBase]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
      have hk2_le : (k : ℝ) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ hk_pos.le hs.1 2
      have hw_ge : (k : ℝ) ^ 2 / 4097 ≤ spikeWeight s := by
        dsimp only [spikeWeight, spikeTerm]
        have h1 : (k : ℝ) ^ 2 * (1 / 4097) ≤ s ^ 2 * spikeBase s :=
          mul_le_mul hk2_le hbase_ge (by norm_num) (sq_nonneg s)
        have hexp : 0 < Real.exp (-s) := Real.exp_pos _
        linarith
      have hdiv_ge : ((k : ℝ) ^ 2 / 4097) / I ≤ spikeWeight s / I :=
        div_le_div_of_nonneg_right hw_ge hI.le
      have hsq_ge := pow_le_pow_left₀ (by positivity) hdiv_ge 2
      refine (le_of_eq ?_).trans hsq_ge
      ring
    have hcont : ContinuousOn (fun s ↦ (derivWithin unboundedSpikeClassM (Set.Ici 0) s) ^ (2 : ℝ))
        (Set.Icc (k : ℝ) ((k : ℝ) + δ)) := by
      refine ContinuousOn.congr (f := fun s ↦ (spikeWeight s / I) ^ 2) ?_ (fun s hs ↦ ?_)
      · exact (((spikeWeight_contDiff 0).continuous.div_const I).pow 2).continuousOn
      · rw [hderiv_eq s (hk_pos.le.trans hs.1),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmono := intervalIntegral.integral_mono_on (by linarith : (k : ℝ) ≤ (k : ℝ) + δ)
      (Continuous.intervalIntegrable continuous_const (k : ℝ) ((k : ℝ) + δ))
      (hcont.intervalIntegrable_of_Icc (μ := volume) (by linarith)) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine (le_of_eq ?_).trans hmono
    simp only [add_sub_cancel_left]
    dsimp only [δ]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  let g : ℝ → ℝ := fun s ↦ (derivWithin unboundedSpikeClassM (Set.Ici 0) s) ^ (2 : ℝ)
  have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.congr (f := fun s ↦ (spikeWeight s / I) ^ 2) ?_ (fun s hs ↦ ?_)
    · exact (((spikeWeight_contDiff 0).continuous.div_const I).pow 2).continuousOn
    · dsimp only [g]
      rw [hderiv_eq s hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hg_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s := fun s hs ↦ by
    dsimp only [g]
    rw [hderiv_eq s hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact sq_nonneg _
  let c₀ : ℝ := (1 / 4097 ^ 2) / I ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hgrow : ∀ N : ℕ, (N : ℝ) * c₀ ≤ ∫ s in (0 : ℝ)..((N : ℝ) + 2), g s := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact intervalIntegral.integral_nonneg (by norm_num) (fun s hs ↦ hg_nn s hs.1)
    | succ m ih =>
      let k : ℕ := m + 2
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk_ge2 : (2 : ℝ) ≤ k := by dsimp [k]; push_cast; linarith
      let δ : ℝ := 1 / (k : ℝ) ^ 4
      have hδ_pos : 0 < δ := by positivity
      have hδ_le_one : δ ≤ 1 := by
        dsimp only [δ]
        have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
          have h := pow_le_pow_left₀ (by norm_num) hk_ge2 4
          norm_num at h
          exact h
        rw [div_le_one (by positivity)]
        linarith
      have h1 : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
      have h2 : (m : ℝ) + 2 = (k : ℝ) := by dsimp [k]; push_cast; ring
      have h3 : (k : ℝ) ≤ (k : ℝ) + δ := by linarith
      have h4 : (k : ℝ) + δ ≤ ((m + 1 : ℕ) : ℝ) + 2 := by
        dsimp [k]; push_cast; linarith
      have hint_0m : IntervalIntegrable g volume 0 ((m : ℝ) + 2) :=
        (hg_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc h1
      have hint_kδ : IntervalIntegrable g volume ((m : ℝ) + 2) ((k : ℝ) + δ) := by
        rw [h2]
        exact (hg_cont.mono (fun (s : ℝ) (hs : s ∈ Set.Icc (k : ℝ) ((k : ℝ) + δ)) ↦
          hk_pos.le.trans hs.1)).intervalIntegrable_of_Icc h3
      have hint_δend : IntervalIntegrable g volume ((k : ℝ) + δ) (((m + 1 : ℕ) : ℝ) + 2) :=
        (hg_cont.mono (fun (s : ℝ) (hs : s ∈ Set.Icc ((k : ℝ) + δ) (((m + 1 : ℕ) : ℝ) + 2)) ↦
          (by positivity : (0 : ℝ) ≤ (k : ℝ) + δ).trans hs.1)).intervalIntegrable_of_Icc h4
      have hsplit :
          ∫ s in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) + 2), g s =
            (∫ s in (0 : ℝ)..((m : ℝ) + 2), g s) +
              (∫ s in (k : ℝ)..((k : ℝ) + δ), g s) +
              ∫ s in ((k : ℝ) + δ)..(((m + 1 : ℕ) : ℝ) + 2), g s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_0m.trans hint_kδ) hint_δend,
          ← intervalIntegral.integral_add_adjacent_intervals hint_0m hint_kδ, h2]
      have htail_nn : 0 ≤ ∫ s in ((k : ℝ) + δ)..(((m + 1 : ℕ) : ℝ) + 2), g s :=
        intervalIntegral.integral_nonneg h4
          (fun s hs ↦ hg_nn s ((by positivity : (0 : ℝ) ≤ (k : ℝ) + δ).trans hs.1))
      have hb : c₀ ≤ ∫ s in (k : ℝ)..((k : ℝ) + δ), g s := hblock_sq k (by omega)
      push_cast at hsplit htail_nn ⊢
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ s in Set.Ioi (0 : ℝ), g s) / c₀)
  have hle_tot : ∫ s in (0 : ℝ)..((N : ℝ) + 2), g s ≤ ∫ s in Set.Ioi (0 : ℝ), g s := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)]
    exact setIntegral_mono_set hint_sq
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hg_nn s (le_of_lt hs))
      (ae_of_all _ fun s hs ↦ hs.1)
  have hgt : ∫ s in Set.Ioi (0 : ℝ), g s < (N : ℝ) * c₀ :=
    (div_lt_iff₀ hc₀_pos).mp hN
  linarith [hgrow N]

/-- `unboundedSpikeClassM` is $C^n$ on $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem unboundedSpikeClassM_contDiff (n : ℕ) : ContDiff ℝ n unboundedSpikeClassM := by
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ((contDiff_integral_of_contDiff (spikeWeight_contDiff 0)).div_const I).of_le
      (by decide)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    exact (contDiff_integral_of_contDiff (spikeWeight_contDiff m)).div_const I

/-- `unboundedSpikeClassM` has strictly positive derivative everywhere on $\mathbb{R}$. -/
theorem unboundedSpikeClassM_deriv_pos (t : ℝ) : 0 < deriv unboundedSpikeClassM t := by
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  have hd : HasDerivAt unboundedSpikeClassM (spikeWeight t / I) t :=
    (integral_hasDerivAt_of_cont (spikeWeight_contDiff 0).continuous t).div_const I
  rw [hd.deriv]
  exact div_pos (spikeWeight_pos t) spikeTotal_pos

/-- `unboundedSpikeClassM` is strictly increasing on $\mathbb{R}$. -/
theorem unboundedSpikeClassM_strictMono : StrictMono unboundedSpikeClassM :=
  strictMono_of_deriv_pos unboundedSpikeClassM_deriv_pos

@[simp]
theorem unboundedSpikeClassM_zero : unboundedSpikeClassM 0 = 0 := by
  simp [unboundedSpikeClassM]

/-- `unboundedSpikeClassM` converges to $1$ as $t \to \infty$. -/
theorem unboundedSpikeClassM_tendsto_one : Tendsto unboundedSpikeClassM atTop (nhds 1) := by
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_spikeWeight tendsto_id
  have h2 : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, spikeWeight s) / I) atTop (nhds (I / I)) :=
    h1.div_const I
  rwa [div_self spikeTotal_pos.ne'] at h2

/-- `unboundedSpikeClassM` belongs to class $\mathcal{M}(n, 1)$ for every $n \in \mathbb{N}$ and
satisfies $\dot{\mu}(k) \ge c k^2$ at every natural number $k \in \mathbb{N}$ for a fixed constant
$c > 0$. -/
theorem unboundedSpikeClassM_isClassM_and_spike_bound (n : ℕ) :
    IsClassM n 1 unboundedSpikeClassM ∧
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * (k : ℝ) ^ 2 ≤
      derivWithin unboundedSpikeClassM (Set.Ici 0) (k : ℝ) := by
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), spikeWeight s
  have hI : 0 < I := spikeTotal_pos
  refine ⟨unboundedSpikeClassM_isClassM n, 1 / I, one_div_pos.mpr hI, fun k ↦ ?_⟩
  have hk_nn : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg k
  have hd : HasDerivAt unboundedSpikeClassM (spikeWeight (k : ℝ) / I) (k : ℝ) :=
    (integral_hasDerivAt_of_cont (spikeWeight_contDiff 0).continuous (k : ℝ)).div_const I
  rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) (k : ℝ) hk_nn)]
  have hsin_k : Real.sin (Real.pi * (k : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi k
  have hbase_k : spikeBase (k : ℝ) = 1 := by
    simp [spikeBase, hsin_k]
  have hw_k : (k : ℝ) ^ 2 ≤ spikeWeight (k : ℝ) := by
    dsimp only [spikeWeight, spikeTerm]
    rw [hbase_k, mul_one]
    linarith [Real.exp_pos (-(k : ℝ))]
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hw_k hI.le

end Lemma1SpikeAndLimits

end Papers.arxiv_2112_08496

end
