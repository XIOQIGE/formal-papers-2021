module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2103_05555.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2103_05555.DiophantineAndMajorArc
import Papers.arxiv_2103_05555.GaussSumBounds
import Papers.arxiv_2103_05555.OscillatoryIntegrals

/-!
# Sharp Upper Bound for $L^p$ Maximal Moments of Quadratic Weyl Sums (`arXiv:2103.05555v1`)

This module formalizes Section 3 (`main.tex:312-365`) of Roger Baker,
*$L^p$ maximal estimates for quadratic Weyl sums* (`arXiv:2103.05555v1`), establishing
$M_p(N) \ll_p N^{a(p)} (\log N)^{b(p)}$ for every real $p \ge 1$:

- `Papers.arxiv_2103_05555.majorSupportSet`: the superlevel set
  $F = \{x \in [0, 1] \mid |S(x, t(x))| > N^{3/4}\}$.
- `Papers.arxiv_2103_05555.setIntegral_compl_majorSupportSet_le`: off-support bound
  $\int_{[0, 1] \setminus F} \max_{0 \le t \le 1} |S(x, t)|^p \, dx \le N^{a(p)}$.
- `Papers.arxiv_2103_05555.exists_major_arc_of_mem_majorSupportSet`: Diophantine sharpening on
  $F$, showing $q \le 512 N^{1/2}$ and $|x - a_1/q| \le 512 q^{-1} N^{-1/2}$.
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_le_upper`: the main upper bound
  $M_p(N) \le C N^{a(p)} (\log N)^{b(p)}$ for all $p \ge 1$ and all $N \ge 2$.

## Main declarations

- `Papers.arxiv_2103_05555.majorSupportSet`
- `Papers.arxiv_2103_05555.measurableSet_majorSupportSet`
- `Papers.arxiv_2103_05555.setIntegral_compl_majorSupportSet_le`
- `Papers.arxiv_2103_05555.exists_major_arc_of_mem_majorSupportSet`
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_le_upper`

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`, Section 3):
  - Definition of $F$ and off-support estimate (lines 314--319):
    `Papers.arxiv_2103_05555.majorSupportSet`,
    `Papers.arxiv_2103_05555.setIntegral_compl_majorSupportSet_le`.
  - Diophantine sharpening Eq. (3.1) (lines 321--337):
    `Papers.arxiv_2103_05555.exists_major_arc_of_mem_majorSupportSet`.
  - Major-arc cover, 1D oscillatory integral bound, and $q$-summation
    Eqs. (3.2)--(3.6) and $p = 2$ comparison with $p = 3$ (lines 338--365):
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_le_upper`.

## Formalization Notes

- `Papers.arxiv_2103_05555.quadWeylMaxMoment_le_upper` states `2 ≤ N` explicitly: at $N = 1$ and
  $p = 4$, $M_4(1) = 1$ whereas $1^{a(4)} (\log 1)^{b(4)} = 0$, so $N \ge 2$ is required for the
  unified upper bound in Eq. (1.2).
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Superlevel set $F = \{x \in [0, 1] \mid |S(x, t(x))| > N^{3/4}\}$ -/

/-- The superlevel set $F = \{x \in [0, 1] \mid |S(x, t(x))| > N^{3/4}\}$ where the maximal
quadratic Weyl sum is large. -/
noncomputable def majorSupportSet (N : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | (N : ℝ) ^ (3 / 4 : ℝ) < ‖quadWeylSum N x (maxPhaseTime N x)‖}

/-- Definitional characterization of `Papers.arxiv_2103_05555.majorSupportSet`. -/
theorem majorSupportSet_def (N : ℕ) :
    majorSupportSet N =
      {x ∈ Set.Icc (0 : ℝ) 1 | (N : ℝ) ^ (3 / 4 : ℝ) < ‖quadWeylSum N x (maxPhaseTime N x)‖} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2103_05555.majorSupportSet`. -/
@[simp, grind =]
theorem mem_majorSupportSet_iff {N : ℕ} {x : ℝ} :
    x ∈ majorSupportSet N ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ (N : ℝ) ^ (3 / 4 : ℝ) < quadWeylMax N x := by
  simp only [majorSupportSet_def, Set.mem_ofPred_eq, norm_quadWeylSum_maxPhaseTime]

/-- `Papers.arxiv_2103_05555.majorSupportSet N` is Lebesgue measurable. -/
theorem measurableSet_majorSupportSet (N : ℕ) : MeasurableSet (majorSupportSet N) := by
  have heq : majorSupportSet N =
      Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | (N : ℝ) ^ (3 / 4 : ℝ) < quadWeylMax N x} := by
    ext x
    simp
  rw [heq]
  exact measurableSet_Icc.inter
    (isOpen_lt continuous_const (continuous_quadWeylMax N)).measurableSet

/-- Off-support upper bound: for all $p \ge 1$ and $N \ge 1$,
$\int_{[0, 1] \setminus F} \max_{0 \le t \le 1} |S(x, t)|^p \, dx \le N^{a(p)}$. -/
theorem setIntegral_compl_majorSupportSet_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in Set.Ioc (0 : ℝ) 1 \ majorSupportSet N, quadWeylMax N x ^ p ≤
      (N : ℝ) ^ upperExponent p := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp_pos : 0 < p := by linarith
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1 \ majorSupportSet N,
      quadWeylMax N x ^ p ≤ (N : ℝ) ^ upperExponent p := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx.1
    have hnot : ¬ (N : ℝ) ^ (3 / 4 : ℝ) < quadWeylMax N x := fun hlt ↦
      hx.2 (mem_majorSupportSet_iff.mpr ⟨hxIcc, hlt⟩)
    have hle : quadWeylMax N x ≤ (N : ℝ) ^ (3 / 4 : ℝ) := le_of_not_gt hnot
    have hpow1 : quadWeylMax N x ^ p ≤ ((N : ℝ) ^ (3 / 4 : ℝ)) ^ p :=
      Real.rpow_le_rpow (quadWeylMax_nonneg N x) hle hp_pos.le
    have hpow2 : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ p = (N : ℝ) ^ (3 * p / 4) := by
      rw [← Real.rpow_mul hNp.le]
      congr 1
      ring
    have hpow3 : (N : ℝ) ^ (3 * p / 4) ≤ (N : ℝ) ^ upperExponent p :=
      Real.rpow_le_rpow_of_exponent_le h1N (three_mul_div_four_le_upperExponent p)
    linarith [hpow1, hpow2, hpow3]
  have hf_int : MeasureTheory.IntegrableOn (fun x ↦ quadWeylMax N x ^ p)
      (Set.Ioc (0 : ℝ) 1 \ majorSupportSet N) :=
    ((continuous_quadWeylMax_rpow hp_pos.le N).continuousOn.integrableOn_Icc).mono_set
      (Set.sdiff_subset.trans Set.Ioc_subset_Icc_self)
  have hmeas_lt : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 \ majorSupportSet N) < ⊤ :=
    (MeasureTheory.measure_mono Set.sdiff_subset).trans_lt (by simp)
  have hmono := MeasureTheory.setIntegral_mono_on hf_int
    (MeasureTheory.integrableOn_const hmeas_lt.ne)
    (measurableSet_Ioc.diff (measurableSet_majorSupportSet N)) hpt
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
  have hIoc_ne_top : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    simp
  have hvol : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) 1 \ majorSupportSet N) ≤ 1 := by
    have h1 := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume)
      (Set.sdiff_subset : Set.Ioc (0 : ℝ) 1 \ majorSupportSet N ⊆ Set.Ioc (0 : ℝ) 1)
      hIoc_ne_top
    simpa using h1
  calc ∫ x in Set.Ioc (0 : ℝ) 1 \ majorSupportSet N, quadWeylMax N x ^ p
      ≤ MeasureTheory.volume.real (Set.Ioc (0 : ℝ) 1 \ majorSupportSet N) *
          (N : ℝ) ^ upperExponent p := hmono
    _ ≤ 1 * (N : ℝ) ^ upperExponent p :=
          mul_le_mul_of_nonneg_right hvol (Real.rpow_nonneg hNp.le _)
    _ = (N : ℝ) ^ upperExponent p := one_mul _

/-! ### Diophantine sharpening and major-arc pointwise bound on $F$ -/

/-- Major-arc neighborhood $[a_1/q - 512 q^{-1} N^{-1/2}, a_1/q + 512 q^{-1} N^{-1/2}]$. -/
noncomputable def majorArcInterval (N q : ℕ) (a₁ : ℤ) : Set ℝ :=
  Set.Icc
    ((a₁ : ℝ) / q - 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)))
    ((a₁ : ℝ) / q + 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)))

/-- Definitional formula for `Papers.arxiv_2103_05555.majorArcInterval`. -/
theorem majorArcInterval_def (N q : ℕ) (a₁ : ℤ) :
    majorArcInterval N q a₁ =
      Set.Icc
        ((a₁ : ℝ) / q - 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)))
        ((a₁ : ℝ) / q + 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rfl

/-- Diophantine sharpening on `Papers.arxiv_2103_05555.majorSupportSet`: for sufficiently
large $N$, every $x \in F$ lies in `majorArcInterval N q a₁` for some $1 \le q \le 512 N^{1/2}$
and $-q \le a_1 \le 2q$, with $|S(x, t(x))|^p$ bounded by the major-arc decay profile. -/
theorem exists_major_arc_of_mem_majorSupportSet :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ {N : ℕ}, N₁ ≤ N → ∀ {x : ℝ}, x ∈ majorSupportSet N →
      ∃ (q : ℕ) (a₁ : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 512 * (N : ℝ) ^ (1 / 2 : ℝ) ∧
        -(q : ℤ) ≤ a₁ ∧ a₁ ≤ 2 * (q : ℤ) ∧
        x ∈ majorArcInterval N q a₁ ∧
        ∀ {p : ℝ}, 1 ≤ p →
          quadWeylMax N x ^ p ≤
            (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
              (if x = (a₁ : ℝ) / q then (N : ℝ) ^ p
               else min ((N : ℝ) ^ p)
                 ((N : ℝ) ^ (p / 2) * |x - (a₁ : ℝ) / q| ^ (-(p / 2)))) := by
  obtain ⟨C₁, hC₁_pos, hdioph⟩ :=
    exists_rat_approx_of_norm_quadWeylSum_ge (show (0 : ℝ) < 1 / 16 by norm_num)
  let N₁ : ℕ := max 1 (max (⌈(78 * C₁) ^ (16 / 3 : ℝ)⌉₊ + 1) (⌈(512 : ℝ) ^ 2⌉₊ + 1))
  refine ⟨N₁, le_max_left _ _, fun {N} hN {x} hx ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  have hN_err : 78 * C₁ ≤ (N : ℝ) ^ (3 / 16 : ℝ) := by
    have h1 : ⌈(78 * C₁) ^ (16 / 3 : ℝ)⌉₊ ≤ N := by
      have : ⌈(78 * C₁) ^ (16 / 3 : ℝ)⌉₊ + 1 ≤ N :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      omega
    have h2 : (78 * C₁) ^ (16 / 3 : ℝ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 3 / 16 by norm_num)
    rwa [← Real.rpow_mul (by positivity),
      show (16 / 3 : ℝ) * (3 / 16 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  have hN_512 : 512 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ⌈(512 : ℝ) ^ 2⌉₊ ≤ N := by
      have : ⌈(512 : ℝ) ^ 2⌉₊ + 1 ≤ N :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hN
      omega
    have h2 : (512 : ℝ) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : (512 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le h2
    rwa [Real.sqrt_eq_rpow] at h3
  obtain ⟨hxIcc, hx_gt⟩ := mem_majorSupportSet_iff.mp hx
  let t : ℝ := maxPhaseTime N x
  have hP_lo : (N : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  have hP_norm : (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖quadWeylSum N x t‖ := by
    dsimp [t]
    rw [norm_quadWeylSum_maxPhaseTime]
    exact hx_gt.le
  obtain ⟨q, a₁, a₂, hq_pos, hcop, hq_bd, hqx_bd, hqt_bd⟩ :=
    hdioph hN_ge1 hP_lo hP_norm
  have hq_cast_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
  have hNP_sq : ((N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hdiv : (N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hNp]
      congr 1
      norm_num
    rw [hdiv, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNp.le]
    congr 1
    norm_num
  have hq_916 : (q : ℝ) ≤ C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
    calc (q : ℝ) ≤ C₁ * ((N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 16 : ℝ) := hq_bd
      _ = C₁ * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) := by rw [hNP_sq]; ring
      _ = C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
            rw [← Real.rpow_add hNp]
            congr 2
            norm_num
  have hqx_716 : |(q : ℝ) * x - (a₁ : ℝ)| ≤ C₁ * (N : ℝ) ^ (-(7 / 16 : ℝ)) := by
    calc |(q : ℝ) * x - (a₁ : ℝ)|
        ≤ C₁ * ((N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 16 - 1 : ℝ) := hqx_bd
      _ = C₁ * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 - 1 : ℝ)) := by rw [hNP_sq]; ring
      _ = C₁ * (N : ℝ) ^ (-(7 / 16 : ℝ)) := by
            rw [← Real.rpow_add hNp]
            congr 2
            norm_num
  have hqt_2316 : |(q : ℝ) * t - (a₂ : ℝ)| ≤ C₁ * (N : ℝ) ^ (-(23 / 16 : ℝ)) := by
    calc |(q : ℝ) * t - (a₂ : ℝ)|
        ≤ C₁ * ((N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 16 - 2 : ℝ) := hqt_bd
      _ = C₁ * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 - 2 : ℝ)) := by rw [hNP_sq]; ring
      _ = C₁ * (N : ℝ) ^ (-(23 / 16 : ℝ)) := by
            rw [← Real.rpow_add hNp]
            congr 2
            norm_num
  let β₁ : ℝ := x - (a₁ : ℝ) / q
  let β₂ : ℝ := t - (a₂ : ℝ) / q
  have hx_eq : x = (a₁ : ℝ) / q + β₁ := by dsimp [β₁]; ring
  have ht_eq : t = (a₂ : ℝ) / q + β₂ := by dsimp [β₂]; ring
  have hqβ₁ : (q : ℝ) * |β₁| = |(q : ℝ) * x - (a₁ : ℝ)| := by
    calc (q : ℝ) * |β₁| = |(q : ℝ) * β₁| := by rw [abs_mul, abs_of_pos hq_cast_pos]
      _ = |(q : ℝ) * x - (a₁ : ℝ)| := by congr 1; dsimp [β₁]; field_simp [hq_cast_pos.ne']
  have hqβ₂ : (q : ℝ) * |β₂| = |(q : ℝ) * t - (a₂ : ℝ)| := by
    calc (q : ℝ) * |β₂| = |(q : ℝ) * β₂| := by rw [abs_mul, abs_of_pos hq_cast_pos]
      _ = |(q : ℝ) * t - (a₂ : ℝ)| := by congr 1; dsimp [β₂]; field_simp [hq_cast_pos.ne']
  have hmaj := norm_quadWeylSum_sub_major_approx_le N hq_pos a₁ a₂ hx_eq ht_eq
  have herr_expand :
      13 * (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) =
        (q : ℝ) + |(q : ℝ) * x - (a₁ : ℝ)| * (N : ℝ) + |(q : ℝ) * t - (a₂ : ℝ)| * (N : ℝ) ^ 2 := by
      rw [← hqβ₁, ← hqβ₂]
      ring
    have h2 : |(q : ℝ) * x - (a₁ : ℝ)| * (N : ℝ) ≤ C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
      calc |(q : ℝ) * x - (a₁ : ℝ)| * (N : ℝ)
          ≤ (C₁ * (N : ℝ) ^ (-(7 / 16 : ℝ))) * (N : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hqx_716 hNp.le
        _ = C₁ * ((N : ℝ) ^ (-(7 / 16 : ℝ)) * (N : ℝ) ^ (1 : ℝ)) := by ring
        _ = C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
              rw [← Real.rpow_add hNp]
              congr 2
              norm_num
    have h3 : |(q : ℝ) * t - (a₂ : ℝ)| * (N : ℝ) ^ 2 ≤ C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
      calc |(q : ℝ) * t - (a₂ : ℝ)| * (N : ℝ) ^ 2
          ≤ (C₁ * (N : ℝ) ^ (-(23 / 16 : ℝ))) * (N : ℝ) ^ (2 : ℝ) := by
              rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by norm_cast]
              exact mul_le_mul_of_nonneg_right hqt_2316 (by positivity)
        _ = C₁ * ((N : ℝ) ^ (-(23 / 16 : ℝ)) * (N : ℝ) ^ (2 : ℝ)) := by ring
        _ = C₁ * (N : ℝ) ^ (9 / 16 : ℝ) := by
              rw [← Real.rpow_add hNp]
              congr 2
              norm_num
    have h4 : 13 * (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ≤
        (78 * C₁) * (N : ℝ) ^ (9 / 16 : ℝ) * (1 / 2 : ℝ) := by
      linarith [show 13 * (3 * C₁ * (N : ℝ) ^ (9 / 16 : ℝ)) =
        (78 * C₁) * (N : ℝ) ^ (9 / 16 : ℝ) * (1 / 2 : ℝ) by ring]
    have h5 : (78 * C₁) * (N : ℝ) ^ (9 / 16 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      calc (78 * C₁) * (N : ℝ) ^ (9 / 16 : ℝ)
          ≤ (N : ℝ) ^ (3 / 16 : ℝ) * (N : ℝ) ^ (9 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hN_err (by positivity)
        _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hNp]
              congr 1
              norm_num
    linarith
  set M : ℂ := (q : ℂ)⁻¹ * quadModSum q a₁ a₂ * quadOscIntegral N β₁ β₂
  have hM_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖M‖ := by
    have htri := norm_add_le (quadWeylSum N x t - M) M
    simp only [sub_add_cancel] at htri
    linarith [hmaj.trans herr_expand]
  have hmax_le_2M : quadWeylMax N x ≤ 2 * ‖M‖ := by
    have htri := norm_add_le (quadWeylSum N x t - M) M
    simp only [sub_add_cancel] at htri
    have heq_max : ‖quadWeylSum N x t‖ = quadWeylMax N x := norm_quadWeylSum_maxPhaseTime N x
    linarith [hmaj.trans herr_expand]
  have hM_bd1 : ‖M‖ ≤ 8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) := by
    dsimp [M]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hmod := norm_quadModSum_le hq_pos hcop
    have hosc := norm_quadOscIntegral_le N β₁ β₂
    have h1M_ge1 : (1 : ℝ) ≤ 1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 := by
      linarith [show (0 : ℝ) ≤ |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 by positivity]
    have hosc1 : ‖quadOscIntegral N β₁ β₂‖ ≤ 8 * (N : ℝ) := by
      have hrpow : (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1M_ge1 (by norm_num)
      calc ‖quadOscIntegral N β₁ β₂‖
          ≤ 8 * (N : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := hosc
        _ ≤ 8 * (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = 8 * (N : ℝ) := mul_one _
    have hq_rpow : (q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_neg_one (q : ℝ)]
      rw [← Real.rpow_add hq_cast_pos]
      congr 1
      norm_num
    calc (q : ℝ)⁻¹ * ‖quadModSum q a₁ a₂‖ * ‖quadOscIntegral N β₁ β₂‖
        ≤ (q : ℝ)⁻¹ * (Real.sqrt 2 * (q : ℝ) ^ (1 / 2 : ℝ)) * (8 * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod (by positivity)) hosc1
              (norm_nonneg _) (by positivity)
      _ = 8 * Real.sqrt 2 * ((q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) := by ring
      _ = 8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) := by rw [hq_rpow]
  have hq_sharp : (q : ℝ) ≤ 512 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
        8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) := hM_lo.trans hM_bd1
    have hq12_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq_cast_pos _
    have hq_neg : (q : ℝ) ^ (-(1 / 2 : ℝ)) = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hq_cast_pos.le _
    rw [hq_neg] at h1
    have h2 : (q : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ≤
        8 * Real.sqrt 2 * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hq12_pos.le
      have hcancel : (q : ℝ) ^ (1 / 2 : ℝ) *
          (8 * Real.sqrt 2 * ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (N : ℝ)) =
          8 * Real.sqrt 2 * (N : ℝ) := by
        field_simp [hq12_pos.ne']
      linarith
    have h3 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ 16 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hN34_pos : 0 < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hNp _
      have hN_split : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hNp, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      conv_rhs at h2 => rw [hN_split]
      have hmul : ((q : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
          (8 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) := by
        linarith only [h2]
      have h4 := le_of_mul_le_mul_right hmul hN34_pos
      linarith only [h4]
    have hsq := pow_le_pow_left₀ hq12_pos.le h3 2
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hq_cast_pos.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    have hrhs : (16 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 512 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc (16 * Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2
          = 256 * Real.sqrt 2 ^ 2 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 256 * 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sq_sqrt zero_le_two, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul hNp.le]
              congr 2
              norm_num
        _ = 512 * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hM_bd2 : x ≠ (a₁ : ℝ) / q →
      ‖M‖ ≤ 8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) := by
    intro hxne
    have hβ₁_ne : β₁ ≠ 0 := sub_ne_zero.mpr hxne
    have hβ₁_pos : 0 < |β₁| := abs_pos.mpr hβ₁_ne
    dsimp [M]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hmod := norm_quadModSum_le hq_pos hcop
    have hosc := norm_quadOscIntegral_le N β₁ β₂
    have hβ₁N_pos : 0 < |β₁| * (N : ℝ) := mul_pos hβ₁_pos hNp
    have hleM : |β₁| * (N : ℝ) ≤ 1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 := by
      linarith [show (0 : ℝ) ≤ 1 + |β₂| * (N : ℝ) ^ 2 by positivity]
    have hrpow_le : (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        (N : ℝ) ^ (-(1 / 2 : ℝ)) * |β₁| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hNp.le, Real.rpow_neg hβ₁_pos.le,
        ← mul_inv, mul_comm ((N : ℝ) ^ (1 / 2 : ℝ)), ← Real.mul_rpow hβ₁_pos.le hNp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hβ₁N_pos _)
        (Real.rpow_le_rpow hβ₁N_pos.le hleM (by norm_num))
    have hq_rpow : (q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_neg_one (q : ℝ)]
      rw [← Real.rpow_add hq_cast_pos]
      congr 1
      norm_num
    have hN_rpow : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNp]
      congr 1
      norm_num
    calc (q : ℝ)⁻¹ * ‖quadModSum q a₁ a₂‖ * ‖quadOscIntegral N β₁ β₂‖
        ≤ (q : ℝ)⁻¹ * (Real.sqrt 2 * (q : ℝ) ^ (1 / 2 : ℝ)) *
            (8 * (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * |β₁| ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod (by positivity))
              (hosc.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
              (norm_nonneg _) (by positivity)
      _ = 8 * Real.sqrt 2 * ((q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ)) *
            (((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) * |β₁| ^ (-(1 / 2 : ℝ))) := by ring
      _ = 8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) := by rw [hq_rpow, hN_rpow]
  have hβ₁_sharp : |β₁| ≤ 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    by_cases hxeq : x = (a₁ : ℝ) / q
    · have : |β₁| = 0 := by dsimp [β₁]; rw [hxeq, sub_self, abs_zero]
      rw [this]
      positivity
    · have hβ₁_pos : 0 < |β₁| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
      have h1 : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
          8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) :=
        hM_lo.trans (hM_bd2 hxeq)
      have hβ12_pos : 0 < |β₁| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ₁_pos _
      rw [Real.rpow_neg hβ₁_pos.le] at h1
      have h2 : |β₁| ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ≤
          8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hβ12_pos.le
        have hcancel : |β₁| ^ (1 / 2 : ℝ) *
            (8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((N : ℝ) ^ (1 / 2 : ℝ) * (|β₁| ^ (1 / 2 : ℝ))⁻¹)) =
            8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          field_simp [hβ12_pos.ne']
        linarith
      have hN_split : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hNp]
        congr 1
        norm_num
      rw [hN_split] at h2
      have hN12_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNp _
      have h3 : |β₁| ^ (1 / 2 : ℝ) ≤
          16 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hmul : (|β₁| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
            (16 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          linarith only [h2]
        have h4 := le_of_mul_le_mul_right hmul hN12_pos
        have hN14_pos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNp _
        rw [Real.rpow_neg hNp.le, ← div_eq_mul_inv, le_div_iff₀ hN14_pos]
        linarith only [h4]
      have hsq := pow_le_pow_left₀ hβ12_pos.le h3 2
      rw [← Real.rpow_natCast (|β₁| ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβ₁_pos.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
      have hrhs :
          (16 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 =
            512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc (16 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2
            = 256 * Real.sqrt 2 ^ 2 * ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) *
                ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) := by ring
          _ = 256 * 2 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.sq_sqrt zero_le_two,
                  ← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 2 : ℝ))) 2,
                  ← Real.rpow_mul hq_cast_pos.le,
                  show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
                  ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 4 : ℝ))) 2,
                  ← Real.rpow_mul hNp.le]
                congr 2
                norm_num
          _ = 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      linarith
  have hB_le_one : 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hq_inv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1q
    rw [Real.rpow_neg hNp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNp _)]
    nlinarith
  have ha₁_lo : -(q : ℤ) ≤ a₁ := by
    have h1 : -1 ≤ (a₁ : ℝ) / q := by
      have := (abs_le.mp hβ₁_sharp).2
      dsimp [β₁] at this
      linarith [hxIcc.1]
    have h2 : -(q : ℝ) ≤ (a₁ : ℝ) := by
      have := (le_div_iff₀ hq_cast_pos).mp (show -1 ≤ (a₁ : ℝ) / q from h1)
      linarith
    exact_mod_cast h2
  have ha₁_hi : a₁ ≤ 2 * (q : ℤ) := by
    have h1 : (a₁ : ℝ) / q ≤ 2 := by
      have := (abs_le.mp hβ₁_sharp).1
      dsimp [β₁] at this
      linarith [hxIcc.2]
    have h2 : (a₁ : ℝ) ≤ 2 * (q : ℝ) := (div_le_iff₀ hq_cast_pos).mp h1
    exact_mod_cast h2
  have hx_arc : x ∈ majorArcInterval N q a₁ := by
    rw [majorArcInterval_def, Set.mem_Icc]
    have h1 := abs_le.mp hβ₁_sharp
    dsimp [β₁] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨q, a₁, hq_pos, hq_sharp, ha₁_lo, ha₁_hi, hx_arc, fun {p} hp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hbase : quadWeylMax N x ≤
      16 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if x = (a₁ : ℝ) / q then (N : ℝ)
         else min (N : ℝ) ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ)))) := by
    split_ifs with hxeq
    · linarith [hmax_le_2M, hM_bd1]
    · have h2 := hM_bd2 hxeq
      have hmin : ‖M‖ ≤ 8 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
          min (N : ℝ) ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) := by
        rcases le_total (N : ℝ) ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) with hle | hle
        · rw [min_eq_left hle]; exact hM_bd1
        · rw [min_eq_right hle]; exact h2
      linarith [hmax_le_2M]
  have hpow := Real.rpow_le_rpow (quadWeylMax_nonneg N x) hbase hp_pos.le
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by split_ifs <;> positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hq_cast_pos.le,
    show -(1 / 2 : ℝ) * p = -(p / 2) by ring]
  congr 1
  split_ifs with hxeq
  · rfl
  · have hrpow_eq : ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) ^ p =
        (N : ℝ) ^ (p / 2) * |x - (a₁ : ℝ) / q| ^ (-(p / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hNp.le, ← Real.rpow_mul (abs_nonneg β₁),
        show (1 / 2 : ℝ) * p = p / 2 by ring,
        show -(1 / 2 : ℝ) * p = -(p / 2) by ring]
    rw [← hrpow_eq]
    rcases le_total (N : ℝ) ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) with hle | hle
    · have hle_p : (N : ℝ) ^ p ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) ^ p :=
        Real.rpow_le_rpow hNp.le hle hp_pos.le
      rw [min_eq_left hle, min_eq_left hle_p]
    · have hle_p : ((N : ℝ) ^ (1 / 2 : ℝ) * |β₁| ^ (-(1 / 2 : ℝ))) ^ p ≤ (N : ℝ) ^ p :=
        Real.rpow_le_rpow (by positivity) hle hp_pos.le
      rw [min_eq_right hle, min_eq_right hle_p]

/-! ### Major-arc integral, 1D oscillatory integral, and $q$-summation bounds -/

private noncomputable def arcIntegrand (N : ℕ) (p β : ℝ) : ℝ :=
  if β = 0 then (N : ℝ) ^ p
  else min ((N : ℝ) ^ p) ((N : ℝ) ^ (p / 2) * |β| ^ (-(p / 2)))

private lemma arcIntegrand_nonneg (N : ℕ) (p β : ℝ) : 0 ≤ arcIntegrand N p β := by
  rw [arcIntegrand]
  split_ifs <;> positivity

private lemma arcIntegrand_le_rpow (N : ℕ) (p β : ℝ) :
    arcIntegrand N p β ≤ (N : ℝ) ^ p := by
  rw [arcIntegrand]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma measurable_arcIntegrand (N : ℕ) (p : ℝ) : Measurable (arcIntegrand N p) := by
  rw [show arcIntegrand N p = fun β ↦
      if β = 0 then (N : ℝ) ^ p
      else min ((N : ℝ) ^ p) ((N : ℝ) ^ (p / 2) * |β| ^ (-(p / 2))) from funext fun _ ↦ rfl]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact measurable_const.min (measurable_const.mul (measurable_norm.pow_const _))

private lemma intervalIntegrable_arcIntegrand (N : ℕ) (p : ℝ) (a b : ℝ) :
    IntervalIntegrable (arcIntegrand N p) MeasureTheory.volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hmeas : MeasureTheory.AEStronglyMeasurable (arcIntegrand N p)
      (MeasureTheory.volume.restrict (Set.uIcc a b)) :=
    (measurable_arcIntegrand N p).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIcc a b)),
      ‖arcIntegrand N p x‖ ≤ (N : ℝ) ^ p :=
    MeasureTheory.ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (arcIntegrand_nonneg N p x)]
      exact arcIntegrand_le_rpow N p x
  exact MeasureTheory.IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hmeas ((N : ℝ) ^ p) hbd

private lemma integral_arcIntegrand_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {p : ℝ}
    (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ∫ β in (-(512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))))..
        (512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))), arcIntegrand N p β ≤
      (2 + 2 / |1 - p / 2| + 2 * 512 ^ (1 - p / 2) / |1 - p / 2|) *
        ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp_pos : 0 < p := by linarith
  let B : ℝ := 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have heven : ∫ β in (-B)..B, arcIntegrand N p β = 2 * ∫ β in (0 : ℝ)..B, arcIntegrand N p β := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_arcIntegrand N p (-B) 0)
      (intervalIntegrable_arcIntegrand N p 0 B)).symm
    have hneg : ∫ β in (-B)..0, arcIntegrand N p β = ∫ β in (0 : ℝ)..B, arcIntegrand N p β := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := B) (arcIntegrand N p)
      have hcongr : ∫ x in (-B)..(-0 : ℝ), arcIntegrand N p x =
          ∫ x in (-B)..0, arcIntegrand N p x := by simp
      rw [hcongr] at hc
      have hsymm : ∫ x in (0 : ℝ)..B, arcIntegrand N p (-x) =
          ∫ x in (0 : ℝ)..B, arcIntegrand N p x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [arcIntegrand]
        simp [abs_neg]
      rw [hsymm] at hc
      exact hc.symm
    rw [hsplit, hneg, two_mul]
  rw [heven]
  let c : ℝ := min B ((N : ℝ)⁻¹)
  have hc_nonneg : 0 ≤ c := le_min hB_pos.le (by positivity)
  have hc_le_B : c ≤ B := min_le_left _ _
  have hc_le_inv : c ≤ (N : ℝ)⁻¹ := min_le_right _ _
  have hsplit_c := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_arcIntegrand N p 0 c)
    (intervalIntegrable_arcIntegrand N p c B)).symm
  have hpart1 : ∫ β in (0 : ℝ)..c, arcIntegrand N p β ≤ (N : ℝ) ^ (p - 1) := by
    have h1 := intervalIntegral.integral_mono_on hc_nonneg
      (intervalIntegrable_arcIntegrand N p 0 c) intervalIntegrable_const
      fun β _ ↦ arcIntegrand_le_rpow N p β
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    calc ∫ β in (0 : ℝ)..c, arcIntegrand N p β
        ≤ c * (N : ℝ) ^ p := h1
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ p := mul_le_mul_of_nonneg_right hc_le_inv (by positivity)
      _ = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ p := by rw [Real.rpow_neg_one]
      _ = (N : ℝ) ^ (p - 1) := by
            rw [← Real.rpow_add hNp]
            congr 1
            ring
  have hpart2 : ∫ β in c..B, arcIntegrand N p β ≤
      (1 / |1 - p / 2| + 512 ^ (1 - p / 2) / |1 - p / 2|) *
        ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
    rcases le_or_gt B ((N : ℝ)⁻¹) with hB_small | hB_large
    · have hcB : c = B := min_eq_left hB_small
      rw [hcB, intervalIntegral.integral_same]
      positivity
    · have hc_eq : c = (N : ℝ)⁻¹ := min_eq_right hB_large.le
      rw [hc_eq]
      have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNp
      have hne_m1 : -(p / 2) ≠ -1 := by
        intro h
        exact hp2 (by linarith)
      have hnot_mem : (0 : ℝ) ∉ Set.uIcc ((N : ℝ)⁻¹) B := by
        rw [Set.uIcc_of_le hB_large.le, Set.mem_Icc]
        rintro ⟨h0, _⟩
        linarith
      have hpow_int : IntervalIntegrable (fun β : ℝ ↦ (N : ℝ) ^ (p / 2) * β ^ (-(p / 2)))
          MeasureTheory.volume ((N : ℝ)⁻¹) B := by
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB_large.le).mpr ?_).const_mul _
        refine (ContinuousOn.integrableOn_Icc (μ := MeasureTheory.volume)
          (ContinuousOn.rpow_const continuousOn_id fun β hβ ↦ ?_)).mono_set
            Set.Ioc_subset_Icc_self
        rw [Set.mem_Icc] at hβ
        dsimp
        exact Or.inl (lt_of_lt_of_le hinv_pos hβ.1).ne'
      have hmono := intervalIntegral.integral_mono_on hB_large.le
        (intervalIntegrable_arcIntegrand N p ((N : ℝ)⁻¹) B) hpow_int fun β hβ ↦ by
          have hβ_pos : 0 < β := lt_of_lt_of_le hinv_pos hβ.1
          dsimp [arcIntegrand]
          rw [ite_eq_right hβ_pos.ne', abs_of_pos hβ_pos]
          exact min_le_right _ _
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne_m1, hnot_mem⟩)] at hmono
      have hexp_eq : -(p / 2) + 1 = 1 - p / 2 := by ring
      rw [hexp_eq] at hmono
      rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
      · have hpos_den : 0 < 1 - p / 2 := by linarith
        have habs_den : |1 - p / 2| = 1 - p / 2 := abs_of_pos hpos_den
        have hnum_le : B ^ (1 - p / 2) - ((N : ℝ)⁻¹) ^ (1 - p / 2) ≤ B ^ (1 - p / 2) := by
          linarith [Real.rpow_nonneg hinv_pos.le (1 - p / 2)]
        have hB_pow : (N : ℝ) ^ (p / 2) * (B ^ (1 - p / 2) / (1 - p / 2)) =
            (512 ^ (1 - p / 2) / |1 - p / 2|) *
              ((N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
          dsimp [B]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_mul hqp.le,
            ← Real.rpow_mul hNp.le, habs_den]
          have hN_comb : (N : ℝ) ^ (p / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ) * (1 - p / 2)) =
              (N : ℝ) ^ (3 * p / 4 - 1 / 2) := by
            rw [← Real.rpow_add hNp]
            congr 1
            ring
          have hq_comb : (q : ℝ) ^ (-1 * (1 - p / 2)) = (q : ℝ) ^ (p / 2 - 1) := by
            congr 1
            ring
          calc (N : ℝ) ^ (p / 2) *
                (512 ^ (1 - p / 2) * (q : ℝ) ^ (-1 * (1 - p / 2)) *
                  (N : ℝ) ^ (-(1 / 2 : ℝ) * (1 - p / 2)) / (1 - p / 2))
              = (512 ^ (1 - p / 2) / (1 - p / 2)) *
                  (((N : ℝ) ^ (p / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ) * (1 - p / 2))) *
                    (q : ℝ) ^ (-1 * (1 - p / 2))) := by ring
            _ = (512 ^ (1 - p / 2) / (1 - p / 2)) *
                  ((N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
                  rw [hN_comb, hq_comb]
        calc ∫ β in ((N : ℝ)⁻¹)..B, arcIntegrand N p β
            ≤ (N : ℝ) ^ (p / 2) * ((B ^ (1 - p / 2) - ((N : ℝ)⁻¹) ^ (1 - p / 2)) / (1 - p / 2)) :=
                hmono
          _ ≤ (N : ℝ) ^ (p / 2) * (B ^ (1 - p / 2) / (1 - p / 2)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hnum_le hpos_den.le) (by positivity)
          _ = (512 ^ (1 - p / 2) / |1 - p / 2|) *
                ((N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := hB_pow
          _ ≤ (1 / |1 - p / 2| + 512 ^ (1 - p / 2) / |1 - p / 2|) *
                ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
                nlinarith [show (0 : ℝ) ≤ 1 / |1 - p / 2| by positivity,
                  show (0 : ℝ) ≤ 512 ^ (1 - p / 2) / |1 - p / 2| by positivity,
                  show (0 : ℝ) ≤ (N : ℝ) ^ (p - 1) by positivity,
                  show (0 : ℝ) ≤ (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1) by
                    positivity]
      · have hneg_den : 1 - p / 2 < 0 := by linarith
        have hpos_den : 0 < p / 2 - 1 := by linarith
        have habs_den : |1 - p / 2| = p / 2 - 1 := by
          rw [abs_of_neg hneg_den]
          ring
        have hrew_div :
            (B ^ (1 - p / 2) - ((N : ℝ)⁻¹) ^ (1 - p / 2)) / (1 - p / 2) =
              (((N : ℝ)⁻¹) ^ (1 - p / 2) - B ^ (1 - p / 2)) / (p / 2 - 1) := by
          have hne1 : 1 - p / 2 ≠ 0 := hneg_den.ne
          have hne2 : p / 2 - 1 ≠ 0 := hpos_den.ne'
          field_simp [hne1, hne2]
          ring
        have hnum_le : ((N : ℝ)⁻¹) ^ (1 - p / 2) - B ^ (1 - p / 2) ≤
            ((N : ℝ)⁻¹) ^ (1 - p / 2) := by
          linarith [Real.rpow_nonneg hB_pos.le (1 - p / 2)]
        have hN_pow : (N : ℝ) ^ (p / 2) * (((N : ℝ)⁻¹) ^ (1 - p / 2) / (p / 2 - 1)) =
            (1 / |1 - p / 2|) * (N : ℝ) ^ (p - 1) := by
          rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hNp.le, habs_den]
          have hN_comb : (N : ℝ) ^ (p / 2) * (N : ℝ) ^ (-1 * (1 - p / 2)) =
              (N : ℝ) ^ (p - 1) := by
            rw [← Real.rpow_add hNp]
            congr 1
            ring
          calc (N : ℝ) ^ (p / 2) * ((N : ℝ) ^ (-1 * (1 - p / 2)) / (p / 2 - 1))
              = (1 / (p / 2 - 1)) * ((N : ℝ) ^ (p / 2) * (N : ℝ) ^ (-1 * (1 - p / 2))) := by ring
            _ = (1 / (p / 2 - 1)) * (N : ℝ) ^ (p - 1) := by rw [hN_comb]
        calc ∫ β in ((N : ℝ)⁻¹)..B, arcIntegrand N p β
            ≤ (N : ℝ) ^ (p / 2) * ((B ^ (1 - p / 2) - ((N : ℝ)⁻¹) ^ (1 - p / 2)) / (1 - p / 2)) :=
                hmono
          _ = (N : ℝ) ^ (p / 2) *
                ((((N : ℝ)⁻¹) ^ (1 - p / 2) - B ^ (1 - p / 2)) / (p / 2 - 1)) := by rw [hrew_div]
          _ ≤ (N : ℝ) ^ (p / 2) * (((N : ℝ)⁻¹) ^ (1 - p / 2) / (p / 2 - 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hnum_le hpos_den.le) (by positivity)
          _ = (1 / |1 - p / 2|) * (N : ℝ) ^ (p - 1) := hN_pow
          _ ≤ (1 / |1 - p / 2| + 512 ^ (1 - p / 2) / |1 - p / 2|) *
                ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
                nlinarith [show (0 : ℝ) ≤ 1 / |1 - p / 2| by positivity,
                  show (0 : ℝ) ≤ 512 ^ (1 - p / 2) / |1 - p / 2| by positivity,
                  show (0 : ℝ) ≤ (N : ℝ) ^ (p - 1) by positivity,
                  show (0 : ℝ) ≤ (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1) by
                    positivity]
  rw [hsplit_c]
  have hsum := add_le_add hpart1 hpart2
  have hrhs : 2 * ((N : ℝ) ^ (p - 1) +
        (1 / |1 - p / 2| + 512 ^ (1 - p / 2) / |1 - p / 2|) *
          ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1))) ≤
      (2 + 2 / |1 - p / 2| + 2 * 512 ^ (1 - p / 2) / |1 - p / 2|) *
        ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) := by
    have hnn : 0 ≤ (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1) := by positivity
    linarith [show 2 * ((N : ℝ) ^ (p - 1) +
        (1 / |1 - p / 2| + 512 ^ (1 - p / 2) / |1 - p / 2|) *
          ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1))) =
      (2 + 2 / |1 - p / 2| + 2 * 512 ^ (1 - p / 2) / |1 - p / 2|) *
        ((N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) -
      2 * ((N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)) by ring]
  linarith

private lemma setIntegral_biUnion_le_sum_of_nonneg {ι : Type*} (s : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ i ∈ s, MeasureTheory.IntegrableOn f (A i)) :
    ∫ x in ⋃ i ∈ s, A i, f x ≤ ∑ i ∈ s, ∫ x in A i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_meas : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s)
    have hs_meas : MeasurableSet (⋃ i ∈ s, A i) :=
      s.measurableSet_biUnion fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have ha_int : MeasureTheory.IntegrableOn f (A a) := hf_int a (Finset.mem_insert_self a s)
    have hs_int : MeasureTheory.IntegrableOn f (⋃ i ∈ s, A i) := by
      rw [MeasureTheory.integrableOn_finset_iUnion]
      exact fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
    have hunion_eq : A a ∪ ⋃ i ∈ s, A i = A a ∪ ((⋃ i ∈ s, A i) \ A a) :=
      Set.union_sdiff_self.symm
    have hunion_le : ∫ x in A a ∪ ⋃ i ∈ s, A i, f x ≤
        (∫ x in A a, f x) + ∫ x in ⋃ i ∈ s, A i, f x := by
      rw [hunion_eq, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        (hs_meas.diff ha_meas) ha_int (hs_int.mono_set Set.sdiff_subset)]
      refine add_le_add_right ?_ _
      exact MeasureTheory.setIntegral_mono_set hs_int (MeasureTheory.ae_of_all _ hf_nn)
        (MeasureTheory.ae_of_all _ fun _ hx ↦ hx.1)
    exact hunion_le.trans (add_le_add_right (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi))) _)

private lemma sum_Icc_rpow_le_of_lt_four {p : ℝ} (hp4 : p < 4) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2) ≤
      (2 / (2 - p / 2)) * ((Q : ℝ) + 1) ^ (2 - p / 2) := by
  have hpos : 0 < 2 - p / 2 := by linarith
  have hne : 1 - p / 2 ≠ -1 := by linarith
  have hterm : ∀ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2) ≤
      (2 / (2 - p / 2)) * (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (q : ℝ) ((q : ℝ) + 1) := by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]
      rintro ⟨h0, _⟩
      linarith
    have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - p / 2))
        MeasureTheory.volume (q : ℝ) ((q : ℝ) + 1) := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ?_)
      refine (ContinuousOn.integrableOn_Icc (μ := MeasureTheory.volume)
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)).mono_set
          Set.Ioc_subset_Icc_self
      rw [Set.mem_Icc] at ht
      dsimp
      exact Or.inl (lt_of_lt_of_le hqp ht.1).ne'
    have heval := integral_rpow (a := (q : ℝ)) (b := (q : ℝ) + 1) (Or.inr ⟨hne, hnot0⟩)
    rw [show 1 - p / 2 + 1 = 2 - p / 2 by ring] at heval
    rcases le_or_gt p 2 with hp2 | hp2
    · have hexp_nn : 0 ≤ 1 - p / 2 := by linarith
      have hmono := intervalIntegral.integral_mono_on (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)
        intervalIntegrable_const hint_pow fun t ht ↦ Real.rpow_le_rpow hqp.le ht.1 hexp_nn
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul, heval]
        at hmono
      have hdiff_nn : 0 ≤ ((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2) :=
        sub_nonneg.mpr (Real.rpow_le_rpow hqp.le (by linarith) hpos.le)
      have hmul : (q : ℝ) ^ (1 - p / 2) ≤
          (1 / (2 - p / 2)) * (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) := by
        linarith [show (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) / (2 - p / 2) =
          (1 / (2 - p / 2)) * (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) by ring]
      exact hmul.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right one_le_two hpos.le) hdiff_nn)
    · have hexp_neg : 1 - p / 2 < 0 := by linarith
      have hpt : ∀ t ∈ Set.Icc (q : ℝ) ((q : ℝ) + 1),
          ((q : ℝ) + 1) ^ (1 - p / 2) ≤ t ^ (1 - p / 2) := fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hqp ht.1) ht.2 hexp_neg.le
      have hmono := intervalIntegral.integral_mono_on (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)
        intervalIntegrable_const hint_pow hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul, heval]
        at hmono
      have hratio :
          ((q : ℝ) + 1) ^ (1 - p / 2) ≥ (2 : ℝ) ^ (1 - p / 2) * (q : ℝ) ^ (1 - p / 2) := by
        have hle2q : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
          have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
          linarith
        have h1 : (2 * (q : ℝ)) ^ (1 - p / 2) ≤ ((q : ℝ) + 1) ^ (1 - p / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle2q hexp_neg.le
        rw [Real.mul_rpow zero_le_two hqp.le] at h1
        linarith
      have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - p / 2) := by
        simpa [Real.rpow_neg_one, one_div] using
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (-1 : ℝ) ≤ 1 - p / 2)
      have hq_le_2next : (q : ℝ) ^ (1 - p / 2) ≤ 2 * ((q : ℝ) + 1) ^ (1 - p / 2) := by
        calc (q : ℝ) ^ (1 - p / 2)
            = 2 * ((1 / 2 : ℝ) * (q : ℝ) ^ (1 - p / 2)) := by ring
          _ ≤ 2 * ((2 : ℝ) ^ (1 - p / 2) * (q : ℝ) ^ (1 - p / 2)) := by gcongr
          _ ≤ 2 * ((q : ℝ) + 1) ^ (1 - p / 2) := by linarith [hratio]
      calc (q : ℝ) ^ (1 - p / 2)
          ≤ 2 * ((q : ℝ) + 1) ^ (1 - p / 2) := hq_le_2next
        _ ≤ 2 * ((((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) / (2 - p / 2)) :=
              mul_le_mul_of_nonneg_left hmono zero_le_two
        _ = (2 / (2 - p / 2)) * (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) := by ring
  have htel_eq : ∑ q ∈ Finset.Icc 1 Q,
      (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) =
      ((Q : ℝ) + 1) ^ (2 - p / 2) - 1 := by
    suffices h : ∀ n : ℕ, ∑ q ∈ Finset.Icc 1 n,
        (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) =
        ((n : ℝ) + 1) ^ (2 - p / 2) - 1 from h Q
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast
      ring
  have htel : ∑ q ∈ Finset.Icc 1 Q,
      (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) ≤ ((Q : ℝ) + 1) ^ (2 - p / 2) :=
    htel_eq.le.trans (sub_le_self _ zero_le_one)
  calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          (2 / (2 - p / 2)) * (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) :=
          Finset.sum_le_sum hterm
    _ = (2 / (2 - p / 2)) *
          ∑ q ∈ Finset.Icc 1 Q, (((q : ℝ) + 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / (2 - p / 2)) * ((Q : ℝ) + 1) ^ (2 - p / 2) :=
          mul_le_mul_of_nonneg_left htel (by positivity)

private lemma sum_Icc_rpow_le_of_gt_four {p : ℝ} (hp4 : 4 < p) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2) ≤ 1 + 1 / (p / 2 - 2) := by
  have hpos : 0 < p / 2 - 2 := by linarith
  have hneg : 1 - p / 2 < 0 := by linarith
  have hne : 1 - p / 2 ≠ -1 := by linarith
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    positivity
  · have hIcc : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hterm : ∀ q ∈ Finset.Icc 2 Q, (q : ℝ) ^ (1 - p / 2) ≤
        (1 / (p / 2 - 2)) * (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) := by
      intro q hq
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      have hnot0 : (0 : ℝ) ∉ Set.uIcc ((q : ℝ) - 1) (q : ℝ) := by
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]
        rintro ⟨h0, _⟩
        linarith
      have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - p / 2))
          MeasureTheory.volume ((q : ℝ) - 1) (q : ℝ) := by
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ?_)
        refine (ContinuousOn.integrableOn_Icc (μ := MeasureTheory.volume)
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)).mono_set
            Set.Ioc_subset_Icc_self
        rw [Set.mem_Icc] at ht
        dsimp
        exact Or.inl (lt_of_lt_of_le hqm1_pos ht.1).ne'
      have hpt : ∀ t ∈ Set.Icc ((q : ℝ) - 1) (q : ℝ),
          (q : ℝ) ^ (1 - p / 2) ≤ t ^ (1 - p / 2) := fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hqm1_pos ht.1) ht.2 hneg.le
      have hmono := intervalIntegral.integral_mono_on (by linarith : (q : ℝ) - 1 ≤ (q : ℝ))
        intervalIntegrable_const hint_pow hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul,
        integral_rpow (Or.inr ⟨hne, hnot0⟩), show 1 - p / 2 + 1 = 2 - p / 2 by ring] at hmono
      have hrew : ((q : ℝ) ^ (2 - p / 2) - ((q : ℝ) - 1) ^ (2 - p / 2)) / (2 - p / 2) =
          (1 / (p / 2 - 2)) * (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) := by
        have hneg_eq : p / 2 - 2 = -(2 - p / 2) := by ring
        rw [hneg_eq, div_eq_mul_inv, one_div, inv_neg]
        ring
      linarith
    have htel_eq : ∀ {M : ℕ}, 1 ≤ M →
        ∑ q ∈ Finset.Icc 2 M, (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) =
          1 - (M : ℝ) ^ (2 - p / 2) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M _ ih =>
        have hIcc2 : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc2, Finset.sum_insert (by simp), ih]
        push_cast
        rw [add_sub_cancel_right]
        ring
    have htel : ∑ q ∈ Finset.Icc 2 Q,
        (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) ≤ 1 := by
      rw [htel_eq hQ]
      exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg Q) _)
    have hsum2 : ∑ q ∈ Finset.Icc 2 Q, (q : ℝ) ^ (1 - p / 2) ≤ 1 / (p / 2 - 2) := by
      calc ∑ q ∈ Finset.Icc 2 Q, (q : ℝ) ^ (1 - p / 2)
          ≤ ∑ q ∈ Finset.Icc 2 Q,
              (1 / (p / 2 - 2)) * (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) :=
              Finset.sum_le_sum hterm
        _ = (1 / (p / 2 - 2)) *
              ∑ q ∈ Finset.Icc 2 Q, (((q : ℝ) - 1) ^ (2 - p / 2) - (q : ℝ) ^ (2 - p / 2)) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (p / 2 - 2)) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
        _ = 1 / (p / 2 - 2) := mul_one _
    linarith

private lemma integrableOn_arcIntegrand_majorArc (N q : ℕ) (a₁ : ℤ) (p : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
        arcIntegrand N p (x - (a₁ : ℝ) / q))
      (majorArcInterval N q a₁) := by
  have hm : Measurable (fun x : ℝ ↦
      (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) * arcIntegrand N p (x - (a₁ : ℝ) / q)) :=
    measurable_const.mul ((measurable_arcIntegrand N p).comp (measurable_id.sub_const _))
  refine MeasureTheory.IntegrableOn.of_bound isCompact_Icc.measure_lt_top hm.aestronglyMeasurable
    ((16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) * (N : ℝ) ^ p)
    (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
      arcIntegrand N p (x - (a₁ : ℝ) / q) :=
    mul_nonneg (by positivity) (arcIntegrand_nonneg N p _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (arcIntegrand_le_rpow N p _) (by positivity)

private lemma setIntegral_majorSupportSet_le_sum {N Q : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hcover : ∀ x ∈ majorSupportSet N,
      ∃ q ∈ Finset.Icc 1 Q, ∃ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        x ∈ majorArcInterval N q a₁ ∧
        quadWeylMax N x ^ p ≤
          (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            arcIntegrand N p (x - (a₁ : ℝ) / q)) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        ∫ x in majorArcInterval N q a₁,
          (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            arcIntegrand N p (x - (a₁ : ℝ) / q) := by
  let A : ℕ → ℤ → Set ℝ := fun q a₁ ↦
    majorSupportSet N ∩ majorArcInterval N q a₁ ∩
      {x : ℝ | quadWeylMax N x ^ p ≤
        (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
          arcIntegrand N p (x - (a₁ : ℝ) / q)}
  have hA_meas : ∀ q a₁, MeasurableSet (A q a₁) := fun q a₁ ↦ by
    refine ((measurableSet_majorSupportSet N).inter measurableSet_Icc).inter ?_
    have hm1 : Measurable (fun x : ℝ ↦ quadWeylMax N x ^ p) :=
      (continuous_quadWeylMax_rpow hp N).measurable
    have hm2 : Measurable (fun x : ℝ ↦
        (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
          arcIntegrand N p (x - (a₁ : ℝ) / q)) :=
      measurable_const.mul ((measurable_arcIntegrand N p).comp (measurable_id.sub_const _))
    exact measurableSet_le hm1 hm2
  have hA_int : ∀ q a₁,
      MeasureTheory.IntegrableOn (fun x ↦ quadWeylMax N x ^ p) (A q a₁) := fun q a₁ ↦
    ((continuous_quadWeylMax_rpow hp N).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      fun _ hy ↦ (mem_majorSupportSet_iff.mp hy.1.1).1
  have hcoverA : Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N ⊆
      ⋃ q ∈ Finset.Icc 1 Q, ⋃ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)), A q a₁ := by
    intro x hx
    obtain ⟨q, hq, a₁, ha₁, hx_arc, hpt⟩ := hcover x hx.2
    exact Set.mem_iUnion₂.mpr ⟨q, hq, Set.mem_iUnion₂.mpr ⟨a₁, ha₁, ⟨⟨hx.2, hx_arc⟩, hpt⟩⟩⟩
  have hf_int_U : MeasureTheory.IntegrableOn (fun x ↦ quadWeylMax N x ^ p)
      (⋃ q ∈ Finset.Icc 1 Q, ⋃ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)), A q a₁) := by
    rw [MeasureTheory.integrableOn_finset_iUnion]
    intro q _
    rw [MeasureTheory.integrableOn_finset_iUnion]
    intro a₁ _
    exact hA_int q a₁
  have hstep1 :
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p) ≤
        ∫ x in ⋃ q ∈ Finset.Icc 1 Q, ⋃ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)), A q a₁,
          quadWeylMax N x ^ p :=
    MeasureTheory.setIntegral_mono_set hf_int_U
      (MeasureTheory.ae_of_all _ fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p)
      (Filter.Eventually.of_forall fun x hx ↦ hcoverA hx)
  have hstep2 := setIntegral_biUnion_le_sum_of_nonneg (Finset.Icc 1 Q)
    (fun q _ ↦ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).measurableSet_biUnion fun a₁ _ ↦
      hA_meas q a₁)
    (fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p)
    (fun q _ ↦ (MeasureTheory.integrableOn_finset_iUnion).mpr fun a₁ _ ↦ hA_int q a₁)
  have hstep3 : (∑ q ∈ Finset.Icc 1 Q,
      ∫ x in ⋃ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)), A q a₁, quadWeylMax N x ^ p) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        ∫ x in A q a₁, quadWeylMax N x ^ p := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    exact setIntegral_biUnion_le_sum_of_nonneg (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)))
      (fun a₁ _ ↦ hA_meas q a₁)
      (fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p)
      (fun a₁ _ ↦ hA_int q a₁)
  have hstep4 : (∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      ∫ x in A q a₁, quadWeylMax N x ^ p) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        ∫ x in majorArcInterval N q a₁,
          (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            arcIntegrand N p (x - (a₁ : ℝ) / q) := by
    refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun a₁ _ ↦ ?_
    have hg_int_arc := integrableOn_arcIntegrand_majorArc N q a₁ p
    have hA_sub : A q a₁ ⊆ majorArcInterval N q a₁ := fun _ hx ↦ hx.1.2
    have h1 := MeasureTheory.setIntegral_mono_on (hA_int q a₁) (hg_int_arc.mono_set hA_sub)
      (hA_meas q a₁) fun x hx ↦ hx.2
    have h2 := MeasureTheory.setIntegral_mono_set hg_int_arc
      (MeasureTheory.ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (arcIntegrand_nonneg N p (x - (a₁ : ℝ) / q)))
      (Filter.Eventually.of_forall fun x hx ↦ hA_sub hx)
    exact h1.trans h2
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

private lemma quadWeylMaxMoment_le_upper_of_ne_two {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      quadWeylMaxMoment p N ≤
        C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
  obtain ⟨N₁, hN₁_ge1, hsharp⟩ := exists_major_arc_of_mem_majorSupportSet
  let N₀ : ℕ := max N₁ 4
  have hp_pos : 0 < p := by linarith
  let K₁ : ℝ := 4 * (16 * Real.sqrt 2) ^ p *
    (2 + 2 / |1 - p / 2| + 2 * 512 ^ (1 - p / 2) / |1 - p / 2|)
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let K₂ : ℝ := if p < 4 then (2 / (2 - p / 2)) * (513 : ℝ) ^ (2 - p / 2)
    else if p = 4 then 12
    else 1 + 1 / (p / 2 - 2)
  have hK₂_pos : 0 < K₂ := by
    dsimp [K₂]
    split_ifs with hlt heq
    · have : 0 < 2 - p / 2 := by linarith
      positivity
    · norm_num
    · have hp_gt4 : 4 < p := by
        rcases lt_trichotomy p 4 with h1 | h2 | h3
        · exact False.elim (hlt h1)
        · exact False.elim (heq h2)
        · exact h3
      have : 0 < p / 2 - 2 := by linarith
      positivity
  refine ⟨1 + K₁ * (K₂ + 512), by positivity, N₀, le_trans (by norm_num) (le_max_right _ _),
    fun {N} hN ↦ ?_⟩
  have hN_geN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_ge4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN_ge4
    have hexp : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) (hexp.trans h4)
  have hlog_pow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ logExponent p := by
    rw [logExponent_def]
    split_ifs
    · simpa using hlogN_ge1
    · simp
  have hsplit_int : quadWeylMaxMoment p N =
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p) +
        ∫ x in Set.Ioc (0 : ℝ) 1 \ majorSupportSet N, quadWeylMax N x ^ p := by
    rw [quadWeylMaxMoment_def, intervalIntegral.integral_of_le zero_le_one]
    exact (MeasureTheory.integral_inter_add_sdiff (μ := MeasureTheory.volume)
      (measurableSet_majorSupportSet N)
      (((continuous_quadWeylMax_rpow hp_pos.le N).continuousOn.integrableOn_Icc (a := 0) (b := 1)
        ).mono_set Set.Ioc_subset_Icc_self)).symm
  let Q : ℕ := ⌊512 * (N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hQ_pos : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ 512 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1N (by norm_num)
      linarith
    exact Nat.le_floor (by simpa using h1)
  have hQ_le : (Q : ℝ) ≤ 512 * (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hsub_union :
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          ∫ x in majorArcInterval N q a₁,
            (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
              arcIntegrand N p (x - (a₁ : ℝ) / q) := by
    refine setIntegral_majorSupportSet_le_sum hp_pos.le fun x hx ↦ ?_
    obtain ⟨q, a₁, hq_pos, hq_bd, ha₁_lo, ha₁_hi, hx_arc, hbd⟩ := hsharp hN_geN₁ hx
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, Nat.le_floor hq_bd⟩,
      a₁, Finset.mem_Icc.mpr ⟨ha₁_lo, ha₁_hi⟩, hx_arc, ?_⟩
    refine (hbd hp).trans_eq ?_
    congr 1
    by_cases hxeq : x = (a₁ : ℝ) / q
    · simp [arcIntegrand, hxeq]
    · have hne0 : x - (a₁ : ℝ) / q ≠ 0 := sub_ne_zero.mpr hxeq
      simp [arcIntegrand, hxeq, hne0]
  have hinner_eval :
      (∑ q ∈ Finset.Icc 1 Q, ∑ a₁ ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        ∫ x in majorArcInterval N q a₁,
          (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            arcIntegrand N p (x - (a₁ : ℝ) / q)) ≤
      K₁ * ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) ^ (1 - p / 2) * (N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    let B : ℝ := 512 * (q : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hshift : ∀ a₁ : ℤ,
        ∫ x in majorArcInterval N q a₁,
          (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            arcIntegrand N p (x - (a₁ : ℝ) / q) =
        (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
          ∫ β in (-B)..B, arcIntegrand N p β := by
      intro a₁
      rw [majorArcInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      change ∫ x in ((a₁ : ℝ) / q - B)..((a₁ : ℝ) / q + B),
        (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
          arcIntegrand N p (x + -((a₁ : ℝ) / q)) = _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (arcIntegrand N p) (-((a₁ : ℝ) / q))]
      congr 2 <;> ring
    simp_rw [hshift]
    have hcard : ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card : ℝ) ≤ 4 * (q : ℝ) := by
      have hc : (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card = 3 * q + 1 := by
        rw [Int.card_Icc]
        have h1 : 2 * (q : ℤ) + 1 - -(q : ℤ) = ((3 * q + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, Int.toNat_natCast]
      rw [hc]
      push_cast
      have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      linarith
    have hint_bd := integral_arcIntegrand_le hN_ge1 hq1 hp hp2
    have hq_exp : (q : ℝ) * ((q : ℝ) ^ (-(p / 2)) * (q : ℝ) ^ (p / 2 - 1)) = 1 := by
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hqp, ← Real.rpow_add hqp,
        show (1 : ℝ) + (-(p / 2) + (p / 2 - 1)) = 0 by ring, Real.rpow_zero]
    have hq_exp1 : (q : ℝ) * (q : ℝ) ^ (-(p / 2)) = (q : ℝ) ^ (1 - p / 2) := by
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hqp, show (1 : ℝ) + -(p / 2) = 1 - p / 2 by ring]
    have hint_nn : 0 ≤ (16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
        ∫ β in (-B)..B, arcIntegrand N p β :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun β _ ↦ arcIntegrand_nonneg N p β)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card : ℝ) *
          ((16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
            ∫ β in (-B)..B, arcIntegrand N p β)
        ≤ (4 * (q : ℝ)) *
            ((16 * Real.sqrt 2) ^ p * (q : ℝ) ^ (-(p / 2)) *
              ((2 + 2 / |1 - p / 2| + 2 * 512 ^ (1 - p / 2) / |1 - p / 2|) *
                ((N : ℝ) ^ (p - 1) +
                  (N : ℝ) ^ (3 * p / 4 - 1 / 2) * (q : ℝ) ^ (p / 2 - 1)))) :=
            mul_le_mul hcard
              (mul_le_mul_of_nonneg_left hint_bd (by positivity))
              hint_nn (by positivity)
      _ = K₁ * ((q : ℝ) * (q : ℝ) ^ (-(p / 2)) * (N : ℝ) ^ (p - 1) +
            ((q : ℝ) * ((q : ℝ) ^ (-(p / 2)) * (q : ℝ) ^ (p / 2 - 1))) *
              (N : ℝ) ^ (3 * p / 4 - 1 / 2)) := by
            dsimp [K₁]
            ring
      _ = K₁ * ((q : ℝ) ^ (1 - p / 2) * (N : ℝ) ^ (p - 1) +
            (N : ℝ) ^ (3 * p / 4 - 1 / 2)) := by
            rw [hq_exp1, hq_exp, one_mul]
  have hsum_term2 :
      (∑ _q ∈ Finset.Icc 1 Q, (N : ℝ) ^ (3 * p / 4 - 1 / 2)) ≤
        512 * (N : ℝ) ^ upperExponent p := by
    have hcard : (Finset.Icc 1 Q).card = Q := by simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have h1 : (Q : ℝ) * (N : ℝ) ^ (3 * p / 4 - 1 / 2) ≤
        (512 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (3 * p / 4 - 1 / 2) :=
      mul_le_mul_of_nonneg_right hQ_le (by positivity)
    have h2 : (512 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (3 * p / 4 - 1 / 2) =
        512 * (N : ℝ) ^ (3 * p / 4) := by
      rw [mul_assoc, ← Real.rpow_add hNp]
      congr 2
      ring
    have h3 : (N : ℝ) ^ (3 * p / 4) ≤ (N : ℝ) ^ upperExponent p :=
      Real.rpow_le_rpow_of_exponent_le h1N (three_mul_div_four_le_upperExponent p)
    linarith
  have hsum_term1 :
      (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1) ≤
        K₂ * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
    rcases lt_trichotomy p 4 with hp_lt4 | rfl | hp_gt4
    · have hK₂_eq : K₂ = (2 / (2 - p / 2)) * (513 : ℝ) ^ (2 - p / 2) := by
        dsimp [K₂]; rw [ite_eq_left hp_lt4]
      have hpos_exp : 0 < 2 - p / 2 := by linarith
      have hQ1_le : (Q : ℝ) + 1 ≤ 513 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1N (by norm_num)
        linarith
      have hqsum := sum_Icc_rpow_le_of_lt_four hp_lt4 Q
      have hpow_Q : ((Q : ℝ) + 1) ^ (2 - p / 2) ≤
          (513 : ℝ) ^ (2 - p / 2) * (N : ℝ) ^ (1 - p / 4) := by
        calc ((Q : ℝ) + 1) ^ (2 - p / 2)
            ≤ (513 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 - p / 2) :=
                Real.rpow_le_rpow (by positivity) hQ1_le hpos_exp.le
          _ = (513 : ℝ) ^ (2 - p / 2) * (N : ℝ) ^ (1 - p / 4) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNp.le,
                  show (1 / 2 : ℝ) * (2 - p / 2) = 1 - p / 4 by ring]
      have hN_comb : (N : ℝ) ^ (1 - p / 4) * (N : ℝ) ^ (p - 1) = (N : ℝ) ^ upperExponent p := by
        rw [← Real.rpow_add hNp, upperExponent_of_le hp_lt4.le,
          show 1 - p / 4 + (p - 1) = 3 * p / 4 by ring]
      have hprod : (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1) ≤
          K₂ * (N : ℝ) ^ upperExponent p := by
        calc (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1)
            ≤ ((2 / (2 - p / 2)) * ((513 : ℝ) ^ (2 - p / 2) * (N : ℝ) ^ (1 - p / 4))) *
                (N : ℝ) ^ (p - 1) :=
                mul_le_mul_of_nonneg_right
                  (hqsum.trans (mul_le_mul_of_nonneg_left hpow_Q (by positivity))) (by positivity)
          _ = K₂ * (N : ℝ) ^ upperExponent p := by rw [← hN_comb, hK₂_eq]; ring
      calc (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1)
          ≤ (K₂ * (N : ℝ) ^ upperExponent p) * 1 := by linarith
        _ ≤ (K₂ * (N : ℝ) ^ upperExponent p) * (Real.log (N : ℝ)) ^ logExponent p :=
            mul_le_mul_of_nonneg_left hlog_pow_ge1 (by positivity)
    · have hK₂_eq : K₂ = 12 := by dsimp [K₂]; norm_num
      have hsum_harm : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - (4 : ℝ) / 2) =
          (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
        rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      have hQp : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
      have hlogQ : 1 + Real.log (Q : ℝ) ≤ 12 * Real.log (N : ℝ) := by
        have h1 : Real.log (Q : ℝ) ≤ Real.log (512 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.log_le_log hQp hQ_le
        have h2 : Real.log (512 * (N : ℝ) ^ (1 / 2 : ℝ)) =
            Real.log 512 + (1 / 2 : ℝ) * Real.log (N : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hNp _).ne', Real.log_rpow hNp]
        have h512 : Real.log 512 ≤ 10 := by
          have h512_le : (512 : ℝ) ≤ (Real.exp 1) ^ 10 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (2 : ℝ) ^ 10 := by norm_num
              _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two he 10
          calc Real.log 512 ≤ Real.log ((Real.exp 1) ^ 10) := Real.log_le_log (by norm_num) h512_le
            _ = 10 := by rw [Real.log_pow, Real.log_exp]; norm_num
        linarith
      have hharm_bd : (harmonic Q : ℝ) ≤ 12 * Real.log (N : ℝ) :=
        (harmonic_le_one_add_log Q).trans hlogQ
      rw [hsum_harm, hK₂_eq, upperExponent_of_le le_rfl, logExponent_four, pow_one]
      have h41 : (4 : ℝ) - 1 = 3 * 4 / 4 := by norm_num
      rw [h41]
      calc (harmonic Q : ℝ) * (N : ℝ) ^ (3 * (4 : ℝ) / 4)
          ≤ (12 * Real.log (N : ℝ)) * (N : ℝ) ^ (3 * (4 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hharm_bd (by positivity)
        _ = 12 * (N : ℝ) ^ (3 * (4 : ℝ) / 4) * Real.log (N : ℝ) := by ring
    · have hp2_pos : 0 < p / 2 - 2 := by linarith
      have hK₂_eq : K₂ = 1 + 1 / (p / 2 - 2) := by
        dsimp [K₂]
        rw [ite_eq_right (not_lt.mpr hp_gt4.le), ite_eq_right hp_gt4.ne']
      have hqsum := sum_Icc_rpow_le_of_gt_four hp_gt4 Q
      rw [hK₂_eq, upperExponent_of_gt hp_gt4]
      calc (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1)
          ≤ ((1 + 1 / (p / 2 - 2)) * (N : ℝ) ^ (p - 1)) * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right hqsum (by positivity)
        _ ≤ ((1 + 1 / (p / 2 - 2)) * (N : ℝ) ^ (p - 1)) * (Real.log (N : ℝ)) ^ logExponent p :=
              mul_le_mul_of_nonneg_left hlog_pow_ge1 (by positivity)
  have hsum_F :
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p) ≤
        K₁ * (K₂ + 512) * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
    have h1 : (∑ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) ^ (1 - p / 2) * (N : ℝ) ^ (p - 1) + (N : ℝ) ^ (3 * p / 4 - 1 / 2))) =
        (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1) +
          ∑ _q ∈ Finset.Icc 1 Q, (N : ℝ) ^ (3 * p / 4 - 1 / 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h512 : 512 * (N : ℝ) ^ upperExponent p ≤
        512 * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
      calc 512 * (N : ℝ) ^ upperExponent p
          = (512 * (N : ℝ) ^ upperExponent p) * 1 := (mul_one _).symm
        _ ≤ (512 * (N : ℝ) ^ upperExponent p) * (Real.log (N : ℝ)) ^ logExponent p :=
            mul_le_mul_of_nonneg_left hlog_pow_ge1 (by positivity)
    calc (∫ x in Set.Ioc (0 : ℝ) 1 ∩ majorSupportSet N, quadWeylMax N x ^ p)
        ≤ K₁ * ((∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 1) +
            ∑ _q ∈ Finset.Icc 1 Q, (N : ℝ) ^ (3 * p / 4 - 1 / 2)) := by
              rw [← h1]
              exact hsub_union.trans hinner_eval
      _ ≤ K₁ * (K₂ * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p +
            512 * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_term1 (hsum_term2.trans h512)) hK₁_pos.le
      _ = K₁ * (K₂ + 512) * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
            ring
  have hcompl :
      (∫ x in Set.Ioc (0 : ℝ) 1 \ majorSupportSet N, quadWeylMax N x ^ p) ≤
        1 * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
    calc (∫ x in Set.Ioc (0 : ℝ) 1 \ majorSupportSet N, quadWeylMax N x ^ p)
        ≤ (N : ℝ) ^ upperExponent p := setIntegral_compl_majorSupportSet_le hp hN_ge1
      _ = (1 * (N : ℝ) ^ upperExponent p) * 1 := by ring
      _ ≤ (1 * (N : ℝ) ^ upperExponent p) * (Real.log (N : ℝ)) ^ logExponent p :=
          mul_le_mul_of_nonneg_left hlog_pow_ge1 (by positivity)
  rw [hsplit_int]
  linarith [show (1 + K₁ * (K₂ + 512)) * (N : ℝ) ^ upperExponent p *
      (Real.log (N : ℝ)) ^ logExponent p =
    K₁ * (K₂ + 512) * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p +
      1 * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p by ring]

/-- Strict positivity of `Papers.arxiv_2103_05555.quadWeylMaxMoment p N` for $p \ge 0$ and
$N \ge 1$. -/
theorem quadWeylMaxMoment_pos {p : ℝ} (hp : 0 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    0 < quadWeylMaxMoment p N := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let δ : ℝ := min 1 (1 / (4 * Real.pi * (N : ℝ) ^ 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_quadWeylMax_rpow hp N 0 δ)
    (intervalIntegrable_quadWeylMax_rpow hp N δ 1)).symm
  have htail : 0 ≤ ∫ x in δ..1, quadWeylMax N x ^ p :=
    intervalIntegral.integral_nonneg hδ_le1 fun x _ ↦
      Real.rpow_nonneg (quadWeylMax_nonneg N x) p
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ^ p ≤ quadWeylMax N x ^ p := by
    intro x hx
    have hlip := norm_quadWeylSum_sub_le N x 0 0
    rw [quadWeylSum_zero_right, sub_zero, abs_of_nonneg hx.1] at hlip
    have hx_le : x ≤ 1 / (4 * Real.pi * (N : ℝ) ^ 2) := hx.2.trans (min_le_right _ _)
    have hpi : 2 * Real.pi * (N : ℝ) ^ 2 * x ≤ 1 / 2 := by
      calc 2 * Real.pi * (N : ℝ) ^ 2 * x
          ≤ 2 * Real.pi * (N : ℝ) ^ 2 * (1 / (4 * Real.pi * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = 1 / 2 := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
            field_simp [hpi_ne, hNp.ne']
            ring
    have htri := norm_add_le ((N : ℂ) - quadWeylSum N x 0) (quadWeylSum N x 0)
    rw [sub_add_cancel, Complex.norm_natCast, norm_sub_rev] at htri
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsum_ge : (1 / 2 : ℝ) ≤ ‖quadWeylSum N x 0‖ := by linarith
    have hmax_ge : (1 / 2 : ℝ) ≤ quadWeylMax N x :=
      hsum_ge.trans (norm_quadWeylSum_le_quadWeylMax ⟨le_rfl, zero_le_one⟩)
    exact Real.rpow_le_rpow (by positivity) hmax_ge hp
  have hint := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
    (intervalIntegrable_quadWeylMax_rpow hp N 0 δ) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have hpos : 0 < δ * (1 / 2 : ℝ) ^ p := by positivity
  rw [quadWeylMaxMoment_def, hsplit]
  linarith

private lemma quadWeylMaxMoment_two_le_rpow_three (N : ℕ) :
    quadWeylMaxMoment 2 N ≤ (quadWeylMaxMoment 3 N) ^ (2 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hM3_pos : 0 < quadWeylMaxMoment 3 N := quadWeylMaxMoment_pos (by norm_num) hN
    have hM3_nn : 0 ≤ quadWeylMaxMoment 3 N := hM3_pos.le
    let t : ℝ := (quadWeylMaxMoment 3 N) ^ (1 / 3 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hM3_pos _
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        quadWeylMax N x ^ (2 : ℝ) ≤
          (1 / 3 : ℝ) * t ^ 2 + (2 / 3 : ℝ) * t⁻¹ * quadWeylMax N x ^ (3 : ℝ) := by
      intro x _
      set y : ℝ := quadWeylMax N x
      have hy_nn : 0 ≤ y := quadWeylMax_nonneg N x
      have hy2 : y ^ (2 : ℝ) = y ^ 2 := Real.rpow_two y
      have hy3 : y ^ (3 : ℝ) = y ^ 3 := by
        have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hy2, hy3]
      have hid : (1 / 3 : ℝ) * t ^ 2 + (2 / 3 : ℝ) * t⁻¹ * y ^ 3 - y ^ 2 =
          ((y - t) ^ 2 * (2 * y + t)) / (3 * t) := by
        field_simp [ht_pos.ne']
        ring
      have hdiv_nn : 0 ≤ ((y - t) ^ 2 * (2 * y + t)) / (3 * t) := by positivity
      linarith
    have hint2 := intervalIntegrable_quadWeylMax_rpow (by norm_num : (0 : ℝ) ≤ 2) N 0 1
    have hint3 : IntervalIntegrable
        (fun x ↦ (1 / 3 : ℝ) * t ^ 2 + (2 / 3 : ℝ) * t⁻¹ * quadWeylMax N x ^ (3 : ℝ))
        MeasureTheory.volume 0 1 :=
      (continuous_const.add
        ((continuous_quadWeylMax_rpow (by norm_num : (0 : ℝ) ≤ 3) N).const_mul
          ((2 / 3 : ℝ) * t⁻¹))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint2 hint3 hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_quadWeylMax_rpow (by norm_num : (0 : ℝ) ≤ 3) N 0 1).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul, ← quadWeylMaxMoment_def,
      ← quadWeylMaxMoment_def] at hmono
    have ht_sq : t ^ 2 = (quadWeylMaxMoment 3 N) ^ (2 / 3 : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast ((quadWeylMaxMoment 3 N) ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul hM3_nn, show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
    have ht_inv_mul : t⁻¹ * quadWeylMaxMoment 3 N = (quadWeylMaxMoment 3 N) ^ (2 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (quadWeylMaxMoment 3 N)]
      dsimp [t]
      rw [← Real.rpow_neg hM3_nn, ← Real.rpow_add hM3_pos,
        show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
    rw [ht_sq, mul_assoc ((2 / 3 : ℝ)) t⁻¹, ht_inv_mul] at hmono
    linarith

private lemma exists_upper_const_lt {N₀ : ℕ} (f : ℕ → ℝ) :
    ∃ M > 0, ∀ k, 2 ≤ k → k < N₀ → f k ≤ M := by
  induction N₀ with
  | zero => exact ⟨1, zero_lt_one, fun _ _ hk ↦ by omega⟩
  | succ n ih =>
    obtain ⟨M, hM, hbd⟩ := ih
    refine ⟨max M (f n), lt_of_lt_of_le hM (le_max_left _ _), fun k hk2 hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (hbd k hk2 hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma quadWeylMaxMoment_le_upper_large {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      quadWeylMaxMoment p N ≤
        C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨C₃, hC₃_pos, N₀, hN₀, hbound3⟩ :=
      quadWeylMaxMoment_le_upper_of_ne_two (p := 3) (by norm_num) (by norm_num)
    refine ⟨C₃ ^ (2 / 3 : ℝ), Real.rpow_pos_of_pos hC₃_pos _, N₀, hN₀, fun {N} hN ↦ ?_⟩
    have h3 := hbound3 hN
    rw [upperExponent_of_le (by norm_num), logExponent_of_ne (by norm_num), pow_zero, mul_one] at h3
    rw [upperExponent_of_le (by norm_num), logExponent_of_ne (by norm_num), pow_zero, mul_one]
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc quadWeylMaxMoment 2 N
        ≤ (quadWeylMaxMoment 3 N) ^ (2 / 3 : ℝ) := quadWeylMaxMoment_two_le_rpow_three N
      _ ≤ (C₃ * (N : ℝ) ^ (3 * (3 : ℝ) / 4)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (quadWeylMaxMoment_nonneg 3 N) h3 (by norm_num)
      _ = C₃ ^ (2 / 3 : ℝ) * (N : ℝ) ^ (3 * (2 : ℝ) / 4) := by
            rw [Real.mul_rpow hC₃_pos.le (by positivity), ← Real.rpow_mul hN_nn,
              show (3 * (3 : ℝ) / 4) * (2 / 3 : ℝ) = 3 * (2 : ℝ) / 4 by norm_num]
  · exact quadWeylMaxMoment_le_upper_of_ne_two hp hp2

/-- Sharp upper bound for the $L^p$ maximal moment of quadratic Weyl sums (Eq. (1.2),
Section 3): for every real $p \ge 1$, there exists $C > 0$ depending only on $p$ such that for all
$N \ge 2$, $M_p(N) \le C N^{a(p)} (\log N)^{b(p)}$. -/
theorem quadWeylMaxMoment_le_upper {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N →
      quadWeylMaxMoment p N ≤
        C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
  obtain ⟨C₀, hC₀_pos, N₀, _, hlarge⟩ := quadWeylMaxMoment_le_upper_large hp
  let r : ℕ → ℝ := fun k ↦
    quadWeylMaxMoment p k / ((k : ℝ) ^ upperExponent p * (Real.log (k : ℝ)) ^ logExponent p)
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_upper_const_lt (N₀ := N₀) r
  refine ⟨max C₀ M, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun {N} hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := by positivity
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden_pos : 0 < (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
    positivity
  rcases le_or_gt N₀ N with hge | hlt
  · exact (hlarge hge).trans (by gcongr; exact le_max_left _ _)
  · have hmul : quadWeylMaxMoment p N ≤
        M * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) :=
      (div_le_iff₀ hden_pos).mp (hM_bd N hN hlt)
    have hmul2 : M * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) ≤
        max C₀ M * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) := by
      gcongr; exact le_max_right _ _
    linarith [show max C₀ M * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) =
      max C₀ M * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p by ring]

end Papers.arxiv_2103_05555
