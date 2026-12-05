module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs

import Papers.arxiv_2101_07867.JointDistributionBounds
import Papers.arxiv_2101_07867.MaximalKernelOperator
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Nonincreasing Profile Bounds for the Randomized Maximal Operator

Pointwise domination by the centered Hardy–Littlewood maximal function and weak type `(1, 1)`
inequalities for the randomized maximal operator `𝓜` when the radial profile `φ` is bounded,
nonincreasing on `(0, ∞)`, and satisfies `∫_{ℝⁿ} ‖x‖^n φ(‖x‖) dx < ∞` (`arXiv:2101.07867v1`,
Section 3, Theorem 3.8). In the dyadic tail comparison `dyadic_tail_summable_and_bound`, the
sharp geometric factor `20^n` is carried on every shifted index `l = k + 1` (`k ≥ 0`), establishing
convergence of the series. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `randomMaximalOperator_le_maximalFunction_nonincreasing`: Theorem 3.8 — pointwise domination
  `𝓜 f(x) ≤ C f^*(x)` for bounded nonincreasing radial profiles with finite `n`-th moment.
- `weakTypeOneOne_randomMaximalOperator_nonincreasing`: Weak type `(1, 1)` boundedness of `𝓜`
  under the hypotheses of Theorem 3.8.

## Source correspondence

- `main.tex`, Section 3 (lines 426–464, Theorem 3.8).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section NonincreasingProfile

private lemma averagedKernelENNReal_eq_indicator_Ioi
    {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : Measurable φ)
    {r : ℝ} {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) r ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r → γ p = 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal φ
        ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u =
      averagedKernelENNReal (Set.indicator (Set.Ioi (0 : ℝ)) φ)
        ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u := by
  let φ₀ := Set.indicator (Set.Ioi (0 : ℝ)) φ
  have hφ₀ : Measurable φ₀ := hφ.indicator measurableSet_Ioi
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  have hmeas_ker₀ : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ₀ p.1 (u - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const n).mul
      (hφ₀.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (γ p) * ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) :=
    (ENNReal.measurable_ofReal.comp hγ_meas).mul hmeas_ker
  have hmeas_prod₀ : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (γ p) * ENNReal.ofReal (dilateRadialKernel n φ₀ p.1 (u - p.2))) :=
    (ENNReal.measurable_ofReal.comp hγ_meas).mul hmeas_ker₀
  rw [averagedKernelENNReal_def, averagedKernelENNReal_def,
    lintegral_withDensity_eq_lintegral_mul (f := fun p ↦ ENNReal.ofReal (γ p)) _
      (ENNReal.measurable_ofReal.comp hγ_meas) hmeas_ker,
    lintegral_withDensity_eq_lintegral_mul (f := fun p ↦ ENNReal.ofReal (γ p)) _
      (ENNReal.measurable_ofReal.comp hγ_meas) hmeas_ker₀]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod _ hmeas_prod₀.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rcases lt_trichotomy s 0 with hs_lt | rfl | hs_pos
  · refine lintegral_congr fun y ↦ ?_
    have hγ0 : γ (s, y) = 0 := hγ_supp (s, y) (fun hmem ↦ not_le_of_gt hs_lt hmem.1.1)
    simp [hγ0]
  · refine lintegral_congr fun y ↦ ?_
    simp [NeZero.ne n]
  · have hsing : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({u} : Set _) = 0 := by
      rw [← Metric.closedBall_zero, EuclideanSpace.volume_closedBall, Fintype.card_fin]
      simp [NeZero.ne n]
    have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ u :=
      ae_iff.mpr (by simp [hsing])
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    have hpos : 0 < ‖u - y‖ / s := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) hs_pos
    have hφ_eq : φ₀ (‖u - y‖ / s) = φ (‖u - y‖ / s) := Set.indicator_of_mem hpos _
    simp [hφ_eq]

private lemma meanOperatorENNReal_eq_indicator_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℝ} {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hjoint : (jointLaw ℙ ε y hε hy : Measure _) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p)))
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) r ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r → γ p = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal φ ε y ℙ (fun z ↦ ‖f z‖ₑ) x =
      meanOperatorENNReal (Set.indicator (Set.Ioi (0 : ℝ)) φ) ε y ℙ (fun z ↦ ‖f z‖ₑ) x := by
  have hφ₀ : Measurable (Set.indicator (Set.Ioi (0 : ℝ)) φ) := hφ.indicator measurableSet_Ioi
  rw [meanOperatorENNReal_eq_lintegral_averagedKernel hφ hε hy ℙ hf.eNorm x,
    meanOperatorENNReal_eq_lintegral_averagedKernel hφ₀ hε hy ℙ hf.eNorm x]
  refine lintegral_congr fun z ↦ ?_
  rw [hjoint, averagedKernelENNReal_eq_indicator_Ioi hφ hγ_meas hγ_supp (x - z)]

private lemma exists_dyadic_interval_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ l : ℕ, (2 : ℝ) ^ l ≤ ρ ∧ ρ < (2 : ℝ) ^ (l + 1) := by
  classical
  have hex : ∃ l : ℕ, ρ < (2 : ℝ) ^ (l + 1) := by
    refine ⟨Nat.ceil ρ, ?_⟩
    have hceil : ρ ≤ (Nat.ceil ρ : ℝ) := Nat.le_ceil ρ
    have hpow : Nat.ceil ρ < 2 ^ (Nat.ceil ρ + 1) := by
      calc Nat.ceil ρ < Nat.ceil ρ + 1 := Nat.lt_succ_self _
        _ < 2 ^ (Nat.ceil ρ + 1) := Nat.lt_pow_self (by norm_num)
    exact lt_of_le_of_lt hceil (by exact_mod_cast hpow)
  let l := Nat.find hex
  refine ⟨l, ?_, Nat.find_spec hex⟩
  cases hl : l with
  | zero => simpa using hρ
  | succ m =>
      have hm : m < l := by simp [hl]
      have hnot := Nat.find_min hex hm
      exact not_lt.mp hnot

private lemma ofReal_indicator_Ioi_le_dyadic
    {φ : ℝ → ℝ} (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    {M : ℝ} (hM : ∀ ρ > 0, φ ρ ≤ M) (ρ : ℝ) :
    ENNReal.ofReal (Set.indicator (Set.Ioi (0 : ℝ)) φ ρ) ≤
      ENNReal.ofReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ max M 1) ρ) +
        ∑' l : ℕ, ENNReal.ofReal
          (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l)) ρ) := by
  by_cases hρ_pos : 0 < ρ
  · rw [Set.indicator_of_mem hρ_pos]
    by_cases hρ1 : ρ < 1
    · have hmem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ_pos, hρ1⟩
      refine le_add_of_le_of_nonneg ?_ zero_le
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal ((hM ρ hρ_pos).trans (le_max_left M 1))
    · have hρ_ge : 1 ≤ ρ := not_lt.mp hρ1
      obtain ⟨l, hl_le, hl_lt⟩ := exists_dyadic_interval_of_one_le hρ_ge
      have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
      have hφ_le : φ ρ ≤ φ ((2 : ℝ) ^ l) := hφ_mono h2l_pos hρ_pos hl_le
      have hmem : ρ ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1)) := ⟨hρ_pos, hl_lt⟩
      refine le_add_of_nonneg_of_le zero_le ?_
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (le_tsum (fun k : ℕ ↦ ENNReal.ofReal
          (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (k + 1))) (fun _ ↦ φ ((2 : ℝ) ^ k)) ρ)) l)
      rw [Set.indicator_of_mem hmem]
      exact hφ_le
  · have hnot : ρ ∉ Set.Ioi (0 : ℝ) := hρ_pos
    rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]
    exact zero_le

private lemma meanOperatorENNReal_indicator_Ioi_le_dyadic
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    {M : ℝ} (hM : ∀ ρ > 0, φ ρ ≤ M)
    {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal (Set.indicator (Set.Ioi (0 : ℝ)) φ) ε y ℙ (fun z ↦ ‖f z‖ₑ) x ≤
      meanOperatorENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ max M 1))
        ε y ℙ (fun z ↦ ‖f z‖ₑ) x +
      ∑' l : ℕ, meanOperatorENNReal
        (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l)))
        ε y ℙ (fun z ↦ ‖f z‖ₑ) x := by
  let ψ₀ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ max M 1)
  let ψ : ℕ → ℝ → ℝ :=
    fun l ↦ Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l))
  have hψ₀_meas : Measurable ψ₀ := measurable_const.indicator measurableSet_Ioo
  have hψ_meas : ∀ l, Measurable (ψ l) := fun _ ↦ measurable_const.indicator measurableSet_Ioo
  have hmeas_inner : ∀ (g : ℝ → ℝ), Measurable g → ∀ ω : Ω, Measurable (fun z ↦
      ENNReal.ofReal (dilateRadialKernel n g (ε ω) (x - y ω - z)) * ‖f z‖ₑ) := fun g hg ω ↦ by
    simp only [dilateRadialKernel_apply]
    refine (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hg.comp (((measurable_const.sub measurable_id).norm).div_const (ε ω))))).mul hf.eNorm
  have hmeas_outer : ∀ (g : ℝ → ℝ), Measurable g → Measurable (fun ω : Ω ↦
      ∫⁻ z, ENNReal.ofReal (dilateRadialKernel n g (ε ω) (x - y ω - z)) * ‖f z‖ₑ) :=
    fun g hg ↦ by
      refine Measurable.lintegral_prod_right ?_
      simp only [dilateRadialKernel_apply]
      refine (ENNReal.measurable_ofReal.comp ?_).mul (hf.eNorm.comp measurable_snd)
      exact ((hε.comp measurable_fst).inv.pow_const n).mul
        (hg.comp ((((measurable_const.sub (hy.comp measurable_fst)).sub
          measurable_snd).norm).div (hε.comp measurable_fst)))
  have hpt : ∀ ω z,
      ENNReal.ofReal (dilateRadialKernel n (Set.indicator (Set.Ioi (0 : ℝ)) φ) (ε ω)
          (x - y ω - z)) * ‖f z‖ₑ ≤
        ENNReal.ofReal (dilateRadialKernel n ψ₀ (ε ω) (x - y ω - z)) * ‖f z‖ₑ +
        ∑' l : ℕ, ENNReal.ofReal (dilateRadialKernel n (ψ l) (ε ω) (x - y ω - z)) * ‖f z‖ₑ := by
    intro ω z
    rcases le_or_gt (ε ω) 0 with hε0 | hε_pos
    · have hle0 : ‖x - y ω - z‖ / ε ω ≤ 0 := div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hε0
      have hnot0 : ‖x - y ω - z‖ / ε ω ∉ Set.Ioi (0 : ℝ) := not_lt_of_ge hle0
      simp [Set.indicator_of_notMem hnot0]
    · have hs_nonneg : 0 ≤ (ε ω)⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr hε_pos.le) n
      simp only [dilateRadialKernel_def, ENNReal.ofReal_mul hs_nonneg]
      rw [ENNReal.tsum_mul_right, ← add_mul, ENNReal.tsum_mul_left, ← mul_add]
      gcongr
      exact ofReal_indicator_Ioi_le_dyadic hφ_mono hM (‖x - y ω - z‖ / ε ω)
  have hinner_le : ∀ ω,
      (∫⁻ z, ENNReal.ofReal (dilateRadialKernel n (Set.indicator (Set.Ioi (0 : ℝ)) φ) (ε ω)
          (x - y ω - z)) * ‖f z‖ₑ) ≤
        (∫⁻ z, ENNReal.ofReal (dilateRadialKernel n ψ₀ (ε ω) (x - y ω - z)) * ‖f z‖ₑ) +
        ∑' l : ℕ, ∫⁻ z, ENNReal.ofReal (dilateRadialKernel n (ψ l) (ε ω) (x - y ω - z)) *
          ‖f z‖ₑ := fun ω ↦ by
    refine (lintegral_mono (hpt ω)).trans_eq ?_
    rw [lintegral_add_left (hmeas_inner ψ₀ hψ₀_meas ω),
      lintegral_tsum (fun l ↦ (hmeas_inner (ψ l) (hψ_meas l) ω).aemeasurable)]
  simp only [meanOperatorENNReal_def]
  refine (lintegral_mono hinner_le).trans_eq ?_
  rw [lintegral_add_left (hmeas_outer ψ₀ hψ₀_meas),
    lintegral_tsum (fun l ↦ (hmeas_outer (ψ l) (hψ_meas l)).aemeasurable)]

/-- Dyadic tail summability and bound for a nonnegative nonincreasing profile `φ` on `(0, ∞)` with
finite `n`-th moment `∫_{ℝⁿ} ‖x‖^n φ(‖x‖) dx < ∞`: the dyadic series
`∑' l, φ(2^l) 2^{n(l+1)} (2^{l+1} + 1)^n` converges and is bounded by
`φ(1) 6^n + 20^n ∫₀^∞ ρ^(2n - 1) φ(ρ) dρ`. -/
theorem dyadic_tail_summable_and_bound {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    (hφ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ n * φ ‖x‖)) :
    Summable (fun l : ℕ ↦ φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
        ((2 : ℝ) ^ (l + 1) + 1) ^ n) ∧
      (∑' l : ℕ, φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n * ((2 : ℝ) ^ (l + 1) + 1) ^ n) ≤
        φ 1 * (6 : ℝ) ^ n +
          (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := by
  have hint_mom : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * n - 1) * φ ρ) (Set.Ioi (0 : ℝ)) := by
    have h0 := (integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun ρ : ℝ ↦ ρ ^ n * φ ρ)).mp hφ_mom
    rw [finrank_euclideanSpace_fin] at h0
    have h_eq : (fun ρ : ℝ ↦ ρ ^ (n - 1) • (ρ ^ n * φ ρ)) =
        fun ρ : ℝ ↦ ρ ^ (2 * n - 1) * φ ρ := by
      ext ρ
      rw [smul_eq_mul, ← mul_assoc, ← pow_add]
      congr 2
      have hn : 1 ≤ n := NeZero.pos n
      omega
    rwa [h_eq] at h0
  have hdisj : Pairwise (fun k₁ k₂ : ℕ ↦
      Disjoint (Set.Ioc ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ (k₁ + 1)))
        (Set.Ioc ((2 : ℝ) ^ k₂) ((2 : ℝ) ^ (k₂ + 1)))) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_iff]
    intro ρ ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [h1.1, h2.2]
  have hpiece : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1)) ≤
      ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hsub : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hmem ↦ lt_trans h2k_pos hmem.1
    have hint_k : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * n - 1) * φ ρ)
        (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := hint_mom.mono_set hsub
    have hint_c : IntegrableOn
        (fun _ : ℝ ↦ ((2 : ℝ) ^ k) ^ (2 * n - 1) * φ ((2 : ℝ) ^ (k + 1)))
        (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono_int : (∫ _ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ((2 : ℝ) ^ k) ^ (2 * n - 1) * φ ((2 : ℝ) ^ (k + 1))) ≤
        ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ := by
      refine setIntegral_mono_on hint_c hint_k measurableSet_Ioc fun ρ hρ ↦ ?_
      have hρ_pos : 0 < ρ := lt_trans h2k_pos hρ.1
      have hpow_le : ((2 : ℝ) ^ k) ^ (2 * n - 1) ≤ ρ ^ (2 * n - 1) :=
        pow_le_pow_left₀ h2k_pos.le hρ.1.le (2 * n - 1)
      have hφ_le : φ ((2 : ℝ) ^ (k + 1)) ≤ φ ρ := hφ_mono hρ_pos h2k1_pos hρ.2
      exact mul_le_mul hpow_le hφ_le (hφ_nonneg _ h2k1_pos)
        (pow_nonneg (lt_trans h2k_pos hρ.1).le _)
    have hconst_eq : (∫ _ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ((2 : ℝ) ^ k) ^ (2 * n - 1) * φ ((2 : ℝ) ^ (k + 1))) =
        ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
      have hdiff : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k := by ring
      rw [hdiff, ENNReal.toReal_ofReal h2k_pos.le, ← mul_assoc]
      congr 1
      have h1 : 1 + (2 * n - 1) = 2 * n := by
        have hn : 1 ≤ n := NeZero.pos n
        omega
      calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (2 * n - 1)
          = ((2 : ℝ) ^ k) ^ (1 + (2 * n - 1)) := by rw [pow_add, pow_one]
        _ = ((2 : ℝ) ^ k) ^ (2 * n) := by rw [h1]
    exact hconst_eq.symm.trans_le hmono_int
  have hsum_u : ∀ u : Finset ℕ,
      ∑ k ∈ u, ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1)) ≤
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := fun u ↦ by
    have h1 : (∑ k ∈ u, ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) ≤
        ∑ k ∈ u, ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ :=
      Finset.sum_le_sum fun k _ ↦ hpiece k
    have h2 : (∑ k ∈ u, ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ρ ^ (2 * n - 1) * φ ρ) =
        ∫ ρ in ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ := by
      refine (integral_biUnion_finset u (fun _ _ ↦ measurableSet_Ioc)
        (fun _ _ _ _ hne ↦ hdisj hne) (fun k _ ↦ hint_mom.mono_set fun _ hmem ↦ ?_)).symm
      exact lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hmem.1
    have h3 : (∫ ρ in ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ρ ^ (2 * n - 1) * φ ρ) ≤
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := by
      have hsub_u : ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ioi (0 : ℝ) :=
        Set.iUnion₂_subset fun k _ _ hmem ↦
          lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hmem.1
      refine setIntegral_mono_set hint_mom ?_ hsub_u.eventuallySubset
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ρ hρ ↦ ?_
      exact mul_nonneg (pow_nonneg hρ.le _) (hφ_nonneg ρ hρ)
    exact (h1.trans_eq h2).trans h3
  have hnonneg_k : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1)) := fun k ↦
    mul_nonneg (pow_nonneg (by positivity) _) (hφ_nonneg _ (by positivity))
  have hsumm_k : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) :=
    summable_of_sum_le hnonneg_k hsum_u
  have htsum_k : (∑' k : ℕ, ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) ≤
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ :=
    Real.tsum_le_of_sum_le hnonneg_k hsum_u
  let a : ℕ → ℝ :=
    fun l ↦ φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n * ((2 : ℝ) ^ (l + 1) + 1) ^ n
  have ha_nonneg : ∀ l : ℕ, 0 ≤ a l := fun l ↦
    mul_nonneg (mul_nonneg (hφ_nonneg _ (by positivity)) (pow_nonneg (by positivity) _))
      (pow_nonneg (by positivity) _)
  have ha_shift : ∀ k : ℕ,
      a (k + 1) ≤ (20 : ℝ) ^ n * (((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) := fun k ↦ by
    dsimp only [a]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h4 : (2 : ℝ) ^ (k + 1 + 1) = 4 * (2 : ℝ) ^ k := by ring
    have h5 : (2 : ℝ) ^ (k + 1 + 1) + 1 ≤ 5 * (2 : ℝ) ^ k := by linarith
    have hp1 : ((2 : ℝ) ^ (k + 1 + 1)) ^ n = (4 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := by
      rw [h4, mul_pow]
    have hp2 : ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n ≤ (5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := by
      calc ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
          ≤ (5 * (2 : ℝ) ^ k) ^ n := pow_le_pow_left₀ (by positivity) h5 n
        _ = (5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := mul_pow _ _ _
    have hp12 : ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n ≤
        (20 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (2 * n) := by
      calc ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
          ≤ ((4 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n) * ((5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity) |>.trans_eq (by rw [hp1])
        _ = ((4 : ℝ) ^ n * (5 : ℝ) ^ n) * (((2 : ℝ) ^ k) ^ n * ((2 : ℝ) ^ k) ^ n) := by ring
        _ = (20 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (2 * n) := by
            rw [← mul_pow, show (4 : ℝ) * 5 = 20 by norm_num, ← pow_add,
              show n + n = 2 * n by ring]
    calc φ ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
        = φ ((2 : ℝ) ^ (k + 1)) *
            (((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n) := by ring
      _ ≤ φ ((2 : ℝ) ^ (k + 1)) * ((20 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hp12 (hφ_nonneg _ (by positivity))
      _ = (20 : ℝ) ^ n * (((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) := by ring
  have hsumm_shift : Summable (fun k : ℕ ↦ a (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ ha_nonneg (k + 1)) ha_shift
      (hsumm_k.mul_left ((20 : ℝ) ^ n))
  have hsumm_a : Summable a := (summable_nat_add_iff 1).mp hsumm_shift
  refine ⟨hsumm_a, ?_⟩
  rw [hsumm_a.tsum_eq_zero_add]
  have ha0 : a 0 = φ 1 * (6 : ℝ) ^ n := by
    dsimp only [a]
    rw [pow_zero, zero_add, pow_one,
      show φ 1 * (2 : ℝ) ^ n * ((2 : ℝ) + 1) ^ n = φ 1 * ((2 : ℝ) * 3) ^ n by
        rw [mul_pow]; ring]
    norm_num
  have htsum_shift : (∑' k : ℕ, a (k + 1)) ≤
      (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := by
    calc (∑' k : ℕ, a (k + 1))
        ≤ ∑' k : ℕ, (20 : ℝ) ^ n * (((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1))) :=
          hsumm_shift.tsum_le_tsum ha_shift (hsumm_k.mul_left ((20 : ℝ) ^ n))
      _ = (20 : ℝ) ^ n * ∑' k : ℕ, ((2 : ℝ) ^ k) ^ (2 * n) * φ ((2 : ℝ) ^ (k + 1)) :=
          tsum_mul_left
      _ ≤ (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ :=
          mul_le_mul_of_nonneg_left htsum_k (by positivity)
  linarith [ha0]

/-- If `φ` is measurable, nonnegative, bounded, and nonincreasing on `(0, ∞)` with finite `n`-th
moment `∫_{ℝⁿ} ‖x‖^n φ(‖x‖) dx < ∞`, and the joint densities `γ_j` are supported in
`[0, r_j] × closedBall 0 r_j` (`r_j > 0`) with `0 ≤ γ_j ≤ A / r_j^(n+1)` (`A > 0`), then there
exists `C > 0` such that `𝓜 f(x) ≤ C f^*(x)` for every measurable `f` and `x`. -/
theorem randomMaximalOperator_le_maximalFunction_nonincreasing
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_bdd : ∃ M : ℝ, ∀ ρ > 0, φ ρ ≤ M)
    (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    (hφ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ n * φ ‖x‖))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r j) →
        γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable f →
      ∀ x : EuclideanSpace ℝ (Fin n),
        randomMaximalOperator φ ε y ℙ f x ≤
          (C : ℝ≥0∞) * TauCeti.maximalFunction volume f x := by
  obtain ⟨M, hM⟩ := hφ_bdd
  obtain ⟨hsumm_a, htsum_a⟩ := dyadic_tail_summable_and_bound hφ_nonneg hφ_mono hφ_mom
  let C_real : ℝ :=
    (max M 1 * (2 : ℝ) ^ n + φ 1 * (6 : ℝ) ^ n +
      (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) *
      A * unitBallVolume n ^ 2
  have hint_nonneg : 0 ≤ ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ :=
    setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ mul_nonneg (pow_nonneg hρ.le _) (hφ_nonneg ρ hρ)
  have hM1_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hφ1_nonneg : 0 ≤ φ 1 := hφ_nonneg 1 zero_lt_one
  have hC_pos : 0 < C_real := by
    refine mul_pos (mul_pos ?_ hA) (pow_pos (unitBallVolume_pos n) 2)
    have h1 : 0 < max M 1 * (2 : ℝ) ^ n := mul_pos hM1_pos (pow_pos zero_lt_two n)
    have h2 : 0 ≤ φ 1 * (6 : ℝ) ^ n := mul_nonneg hφ1_nonneg (by positivity)
    have h3 : 0 ≤ (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ :=
      mul_nonneg (by positivity) hint_nonneg
    linarith
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C, hC_pos, fun {f} hf x ↦ ?_⟩
  rw [randomMaximalOperator_def]
  refine iSup₂_le fun j _ ↦ ?_
  rw [meanOperatorENNReal_eq_indicator_Ioi hφ_meas (hε j) (hy j) ℙ (hγ_meas j) (hjoint j)
    (hγ_supp j) hf x]
  have hdyad := meanOperatorENNReal_indicator_Ioi_le_dyadic hφ_mono hM (hε j) (hy j)
    ℙ hf x
  have hψ₀_le := meanOperatorENNReal_le_maximalFunction_scaledIndicator hM1_pos.le zero_lt_one
    (hε j) (hy j) ℙ (hr j) hA (hγ_meas j) (hjoint j) (hγ_supp j) (hγ_bound j) hf x
  have hψ_le : ∀ l : ℕ,
      meanOperatorENNReal
        (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l)))
        (ε j) (y j) ℙ (fun z ↦ ‖f z‖ₑ) x ≤
      ENNReal.ofReal (φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
          ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2) *
        TauCeti.maximalFunction volume f x := fun l ↦
    meanOperatorENNReal_le_maximalFunction_scaledIndicator (hφ_nonneg _ (by positivity))
      (by positivity) (hε j) (hy j) ℙ (hr j) hA (hγ_meas j) (hjoint j) (hγ_supp j)
      (hγ_bound j) hf x
  have htail_le :
      (∑' l : ℕ, meanOperatorENNReal
        (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l)))
        (ε j) (y j) ℙ (fun z ↦ ‖f z‖ₑ) x) ≤
      ENNReal.ofReal ((φ 1 * (6 : ℝ) ^ n +
        (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) *
        A * unitBallVolume n ^ 2) * TauCeti.maximalFunction volume f x := by
    calc (∑' l : ℕ, meanOperatorENNReal
          (Set.indicator (Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (l + 1))) (fun _ ↦ φ ((2 : ℝ) ^ l)))
          (ε j) (y j) ℙ (fun z ↦ ‖f z‖ₑ) x)
        ≤ ∑' l : ℕ, ENNReal.ofReal (φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
              ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2) *
            TauCeti.maximalFunction volume f x := tsum_le_tsum hψ_le
      _ = (∑' l : ℕ, ENNReal.ofReal (φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
              ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2)) *
            TauCeti.maximalFunction volume f x := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal ((φ 1 * (6 : ℝ) ^ n +
            (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) *
            A * unitBallVolume n ^ 2) * TauCeti.maximalFunction volume f x := by
          gcongr
          have hnonneg_term : ∀ l : ℕ, 0 ≤ φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
              ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2 := fun l ↦
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hφ_nonneg _ (by positivity))
              (pow_nonneg (by positivity) _)) (pow_nonneg (by positivity) _)) hA.le)
              (pow_nonneg (unitBallVolume_pos n).le 2)
          have hsumm_term : Summable (fun l : ℕ ↦ φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
              ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2) := by
            have h1 := hsumm_a.mul_right A
            have h2 := h1.mul_right (unitBallVolume n ^ 2)
            simpa only [mul_assoc] using h2
          rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_term hsumm_term]
          refine ENNReal.ofReal_le_ofReal ?_
          have htsum_eq : (∑' l : ℕ, φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
                ((2 : ℝ) ^ (l + 1) + 1) ^ n * A * unitBallVolume n ^ 2) =
              (∑' l : ℕ, φ ((2 : ℝ) ^ l) * ((2 : ℝ) ^ (l + 1)) ^ n *
                ((2 : ℝ) ^ (l + 1) + 1) ^ n) * A * unitBallVolume n ^ 2 := by
            simp_rw [← tsum_mul_right]
          rw [htsum_eq]
          gcongr
  calc meanOperatorENNReal (Set.indicator (Set.Ioi (0 : ℝ)) φ) (ε j) (y j) ℙ
        (fun z ↦ ‖f z‖ₑ) x
      ≤ ENNReal.ofReal (max M 1 * 1 ^ n * (1 + 1) ^ n * A * unitBallVolume n ^ 2) *
          TauCeti.maximalFunction volume f x +
        ENNReal.ofReal ((φ 1 * (6 : ℝ) ^ n +
          (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) *
          A * unitBallVolume n ^ 2) * TauCeti.maximalFunction volume f x :=
        hdyad.trans (add_le_add hψ₀_le htail_le)
    _ = (C : ℝ≥0∞) * TauCeti.maximalFunction volume f x := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have hsum_eq :
            max M 1 * 1 ^ n * (1 + 1) ^ n * A * unitBallVolume n ^ 2 +
              (φ 1 * (6 : ℝ) ^ n +
                (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) *
                A * unitBallVolume n ^ 2 = C_real := by
          norm_num
          dsimp only [C_real]
          ring
        rw [hsum_eq, ENNReal.ofReal_eq_coe_nnreal hC_pos.le]
        rfl

/-- If `φ` is measurable, nonnegative, bounded, and nonincreasing on `(0, ∞)` with finite `n`-th
moment `∫_{ℝⁿ} ‖x‖^n φ(‖x‖) dx < ∞`, and the joint densities `γ_j` are supported in
`[0, r_j] × closedBall 0 r_j` (`r_j > 0`) with `0 ≤ γ_j ≤ A / r_j^(n+1)` (`A > 0`), then `𝓜`
is of weak type `(1, 1)`. -/
theorem weakTypeOneOne_randomMaximalOperator_nonincreasing
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_bdd : ∃ M : ℝ, ∀ ρ > 0, φ ρ ≤ M)
    (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    (hφ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ n * φ ‖x‖))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r j) →
        γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1)) :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  obtain ⟨C, hC_pos, hdom⟩ := randomMaximalOperator_le_maximalFunction_nonincreasing
    hφ_meas hφ_nonneg hφ_bdd hφ_mono hφ_mom hε hy ℙ hr hA hγ_meas hjoint hγ_supp hγ_bound
  exact isWeakTypeOneOne_of_le_maximalFunction hC_pos (fun f hf x ↦ hdom hf x)

end NonincreasingProfile

end Papers.arxiv_2101_07867
