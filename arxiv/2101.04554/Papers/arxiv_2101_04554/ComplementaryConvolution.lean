module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Li, Hongyu Qin, Jiwei Zhang,
   "Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations",
   arXiv:2101.04554, https://arxiv.org/abs/2101.04554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04554.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Complementary Convolutions (Lemmas 3.1 and 3.2)

Formalizes the properties of the discrete complementary convolution kernel $\{p_n\}$ from §3.2 of
Li, Qin, and Zhang (`arXiv:2101.04554`, `main.tex`), proved under standard Lean axioms only:

- Positivity `compConv_pos`, fundamental convolution identity `compConv_convolution_range` and
  `lemma_3_1_ii` (Lemma 3.1(ii)), strict log-convexity of L1 coefficients `l1Coeff_sq_lt_mul`,
  strict monotonicity `compConv_strictAnti` (Kaluza's lemma), upper bound `lemma_3_1_i` and
  `compConv_le_rpow` (Lemma 3.1(i)), and cumulative kernel bound `lemma_3_1_iii` (Lemma 3.1(iii)).
- Weighted kernel-sum bounds `sum_compConv_mul_rpow_Ico_le`, `lemma_3_2_lt_one`, and
  `lemma_3_2_gt_one` (Lemma 3.2), plus the weighted sum identity `sum_compConv_mul_rpow_one_sub`.
-/

namespace Papers.arxiv_2101_04554

open MeasureTheory NumericalAnalysis Set

public section

/-! ### Helper Lemmas on Integrals -/

private lemma integral_Ioo_add_rpow {α : ℝ} (hα : α < 1) (m : ℕ) :
    (∫ s in Ioo (0 : ℝ) 1, ((m : ℝ) + s) ^ (-α)) = l1Coeff α m / (1 - α) := by
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_comp_add_left (fun u ↦ u ^ (-α)) (m : ℝ), add_zero,
    integral_rpow (Or.inl (by linarith))]
  rw [l1Coeff_def]
  have hneg : -α + 1 = 1 - α := by ring
  rw [hneg]
  push_cast
  ring

private lemma integrableOn_add_rpow_Ioo {α : ℝ} (hα : α < 1) (m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ ((m : ℝ) + s) ^ (-α)) (Ioo (0 : ℝ) 1) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume (m : ℝ) ((m : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ ((m : ℝ) + s) ^ (-α)) volume 0 1 := by
    simpa [add_zero] using h0.comp_add_left (m : ℝ)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h1

private lemma integrableOn_sub_rpow_mul_rpow {a b p q : ℝ}
    (hab : a < b) (hp : -1 < p) (hq : -1 < q) :
    IntegrableOn (fun t : ℝ ↦ (b - t) ^ p * (t - a) ^ q) (Ioo a b) := by
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (b - t) ^ p * (t - a) ^ q)
      (volume.restrict (Ioo a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul ?_ ?_
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr ht.2).ne'
    · exact (continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr ht.1).ne'
  have hleft : IntegrableOn (fun t : ℝ ↦ (b - t) ^ p * (t - a) ^ q) (Ioo a m) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (b - t) ^ p) (Icc a m) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (show b - t ≠ 0 by linarith [ht.2])
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hqint : IntegrableOn (fun t : ℝ ↦ (t - a) ^ q) (Ioo a m) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ q) volume 0 (m - a) :=
        intervalIntegral.intervalIntegrable_rpow' hq
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ q) volume a m := by
        simpa [sub_self] using h0.comp_sub_right a
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ham.le).mp h1
    refine (hqint.norm.const_mul C).mono'
      (hmeas.mono_set (Ioo_subset_Ioo_right hmb.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _)
  have hright : IntegrableOn (fun t : ℝ ↦ (b - t) ^ p * (t - a) ^ q) (Ioo m b) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t - a) ^ q) (Icc m b) :=
      (continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
        Or.inl (show t - a ≠ 0 by linarith [ht.1])
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hpint : IntegrableOn (fun t : ℝ ↦ (b - t) ^ p) (Ioo m b) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (b - m) :=
        intervalIntegral.intervalIntegrable_rpow' hp
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ p) volume m b := by
        simpa [sub_self] using (h0.comp_sub_left b).symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hmb.le).mp h1
    refine (hpint.norm.const_mul C).mono'
      (hmeas.mono_set (Ioo_subset_Ioo_left ham.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _)
  have hsub : Ioo a b ⊆ Ioo a m ∪ {m} ∪ Ioo m b := by
    intro t ht
    rcases lt_trichotomy t m with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨ht.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, ht.2⟩
  have hmid : IntegrableOn (fun t : ℝ ↦ (b - t) ^ p * (t - a) ^ q) {m} := by
    simp [IntegrableOn]
  exact ((hleft.union hmid).union hright).mono_set hsub

private lemma sum_integral_Ioo_nat {g : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioo (a : ℝ) (b : ℝ))) :
    ∑ k ∈ Finset.Ico a b, ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), g s =
      ∫ s in Ioo (a : ℝ) (b : ℝ), g s := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsub1 : Ioo (a : ℝ) (b : ℝ) ⊆ Ioo (a : ℝ) ((b + 1 : ℕ) : ℝ) :=
      Ioo_subset_Ioo_right (by exact_mod_cast Nat.le_succ b)
    have hsub2 : Ioo (b : ℝ) ((b + 1 : ℕ) : ℝ) ⊆ Ioo (a : ℝ) ((b + 1 : ℕ) : ℝ) :=
      Ioo_subset_Ioo_left (by exact_mod_cast hab)
    have hg1 : IntegrableOn g (Ioo (a : ℝ) (b : ℝ)) := hg.mono_set hsub1
    have hg2 : IntegrableOn g (Ioo (b : ℝ) ((b + 1 : ℕ) : ℝ)) := hg.mono_set hsub2
    rw [Finset.sum_Ico_succ_top hab, ih hg1]
    have hi1 : IntervalIntegrable g volume (a : ℝ) (b : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hab)).mpr hg1
    have hi2 : IntervalIntegrable g volume (b : ℝ) ((b + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast Nat.le_succ b)).mpr hg2
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by exact_mod_cast hab),
      ← intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ b),
      ← intervalIntegral.integral_of_le (by exact_mod_cast (hab.trans (Nat.le_succ b)))]
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-! ### Lemma 3.1: Properties of the Discrete Complementary Convolution Kernel -/

/-- Every discrete complementary convolution weight $p_n$ is strictly positive for
$0 < \alpha < 1$. -/
theorem compConv_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : ∀ n : ℕ, 0 < compConv α n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [compConv_zero]; norm_num
    | succ m =>
      rw [compConv_succ]
      refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
      have hdiff : 0 < l1Coeff α j - l1Coeff α (j + 1) :=
        sub_pos.mpr (l1Coeff_strictAnti hα0 hα1 (Nat.lt_succ_self j))
      have hlt : m - j < m + 1 := by omega
      exact mul_pos hdiff (ih (m - j) hlt)

/-- Fundamental discrete convolution identity $\sum_{j = 0}^m p_{m - j} a_j = 1$
for $\alpha < 1$ and all $m \in \mathbb{N}$. -/
theorem compConv_convolution_range {α : ℝ} (hα1 : α < 1) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), compConv α (m - j) * l1Coeff α j = 1 := by
  intro m
  induction m with
  | zero => simp [l1Coeff_zero hα1]
  | succ m ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, l1Coeff_zero hα1, mul_one, compConv_succ]
    have hsub : ∀ j ∈ Finset.range (m + 1),
        compConv α (m + 1 - (j + 1)) * l1Coeff α (j + 1) =
          compConv α (m - j) * l1Coeff α (j + 1) := by
      intro j _; rw [Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        compConv α (m - j) * l1Coeff α (j + 1) +
          (l1Coeff α j - l1Coeff α (j + 1)) * compConv α (m - j) =
        compConv α (m - j) * l1Coeff α j := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, ih]

/-- Lemma 3.1(ii) (eq. `Lem-1` of `main.tex`): for $\alpha < 1$ and $k \le n$,
$\sum_{j = k}^n p_{n - j} a_{j - k} = 1$. -/
theorem lemma_3_1_ii {α : ℝ} (hα1 : α < 1) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n, compConv α (n - j) * l1Coeff α (j - k) = 1 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hlen : n + 1 - k = (n - k) + 1 := by omega
  rw [hlen]
  have hterm : ∀ j ∈ Finset.range (n - k + 1),
      compConv α (n - (k + j)) * l1Coeff α (k + j - k) =
        compConv α ((n - k) - j) * l1Coeff α j := by
    intro j _
    have h1 : n - (k + j) = n - k - j := by omega
    have h2 : k + j - k = j := by omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  exact compConv_convolution_range hα1 (n - k)

/-- Strict log-convexity of the L1 quadrature coefficients: for $0 < \alpha < 1$ and $k \ge 1$,
$a_k^2 < a_{k - 1} a_{k + 1}$. -/
theorem l1Coeff_sq_lt_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    (l1Coeff α k) ^ 2 < l1Coeff α (k - 1) * l1Coeff α (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [Nat.succ_sub_one]
  set f : ℝ → ℝ := fun s ↦ ((m : ℝ) + s) ^ (-α / 2)
  set g : ℝ → ℝ := fun s ↦ (((m + 2 : ℕ) : ℝ) + s) ^ (-α / 2)
  set h : ℝ → ℝ := fun s ↦ (((m + 1 : ℕ) : ℝ) + s) ^ (-α)
  have hf2 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ^ 2 = ((m : ℝ) + s) ^ (-α) := by
    intro s hs
    have hpos : 0 < (m : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1]
    simp only [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have hg2 : ∀ s ∈ Ioo (0 : ℝ) 1, g s ^ 2 = (((m + 2 : ℕ) : ℝ) + s) ^ (-α) := by
    intro s hs
    have hpos : 0 < ((m + 2 : ℕ) : ℝ) + s := by
      linarith [Nat.cast_nonneg (α := ℝ) (m + 2), hs.1]
    simp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have hf2_int : IntegrableOn (fun s ↦ f s ^ 2) (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_add_rpow_Ioo hα1 m).congr_fun (fun s hs ↦ (hf2 s hs).symm)
      measurableSet_Ioo
  have hg2_int : IntegrableOn (fun s ↦ g s ^ 2) (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_add_rpow_Ioo hα1 (m + 2)).congr_fun (fun s hs ↦ (hg2 s hs).symm)
      measurableSet_Ioo
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) := integrableOn_add_rpow_Ioo hα1 (m + 1)
  have hfg_int : IntegrableOn (fun s ↦ f s * g s) (Ioo (0 : ℝ) 1) := by
    have hmeas : AEStronglyMeasurable (fun s ↦ f s * g s) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (show (m : ℝ) + s ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1])
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (show ((m + 2 : ℕ) : ℝ) + s ≠ 0 by
            linarith [Nat.cast_nonneg (α := ℝ) (m + 2), hs.1])
    refine (hf2_int.add hg2_int).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hfn : 0 ≤ f s := Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1]) _
    have hgn : 0 ≤ g s :=
      Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (m + 2), hs.1]) _
    rw [Real.norm_of_nonneg (mul_nonneg hfn hgn)]
    change f s * g s ≤ f s ^ 2 + g s ^ 2
    nlinarith [sq_nonneg (f s - g s)]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, h s < f s * g s := by
    intro s hs
    have hm1 : 0 < (m : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1]
    have hm2 : 0 < ((m + 1 : ℕ) : ℝ) + s := by
      linarith [Nat.cast_nonneg (α := ℝ) (m + 1), hs.1]
    have hm3 : 0 < ((m + 2 : ℕ) : ℝ) + s := by
      linarith [Nat.cast_nonneg (α := ℝ) (m + 2), hs.1]
    have hprod_lt : ((m : ℝ) + s) * (((m + 2 : ℕ) : ℝ) + s) < (((m + 1 : ℕ) : ℝ) + s) ^ 2 := by
      push_cast; nlinarith
    have hpow : ((((m + 1 : ℕ) : ℝ) + s) ^ 2) ^ (-α / 2) <
        (((m : ℝ) + s) * (((m + 2 : ℕ) : ℝ) + s)) ^ (-α / 2) :=
      Real.rpow_lt_rpow_of_neg (mul_pos hm1 hm3) hprod_lt (by linarith)
    have hlhs : ((((m + 1 : ℕ) : ℝ) + s) ^ 2) ^ (-α / 2) = h s := by
      simp only [h]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm2.le]
      congr 1; ring
    have hrhs : (((m : ℝ) + s) * (((m + 2 : ℕ) : ℝ) + s)) ^ (-α / 2) = f s * g s :=
      Real.mul_rpow hm1.le hm3.le
    rw [← hlhs, ← hrhs]
    exact hpow
  have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, (f s * g s - h s) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s ↦ f s * g s - h s) := fun s hs ↦
        (sub_pos.mpr (hpt s hs)).ne'
      have hvol : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]; norm_num
      exact lt_of_lt_of_le hvol (measure_mono (Set.subset_inter hsub Subset.rfl))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (sub_pos.mpr (hpt s hs)).le
    · exact hfg_int.sub hh_int
  have hH_lt_C : (∫ s in Ioo (0 : ℝ) 1, h s) < ∫ s in Ioo (0 : ℝ) 1, f s * g s := by
    rw [integral_sub hfg_int hh_int] at hdiff_pos
    linarith
  set A := ∫ s in Ioo (0 : ℝ) 1, f s ^ 2
  set B := ∫ s in Ioo (0 : ℝ) 1, g s ^ 2
  set C := ∫ s in Ioo (0 : ℝ) 1, f s * g s
  set H := ∫ s in Ioo (0 : ℝ) 1, h s
  have hA : A = l1Coeff α m / (1 - α) := by
    rw [show A = ∫ s in Ioo (0 : ℝ) 1, ((m : ℝ) + s) ^ (-α) from
      setIntegral_congr_fun measurableSet_Ioo hf2, integral_Ioo_add_rpow hα1 m]
  have hB : B = l1Coeff α (m + 2) / (1 - α) := by
    rw [show B = ∫ s in Ioo (0 : ℝ) 1, (((m + 2 : ℕ) : ℝ) + s) ^ (-α) from
      setIntegral_congr_fun measurableSet_Ioo hg2, integral_Ioo_add_rpow hα1 (m + 2)]
  have hH : H = l1Coeff α (m + 1) / (1 - α) := integral_Ioo_add_rpow hα1 (m + 1)
  have h1α : 0 < 1 - α := by linarith
  have hA_pos : 0 < A := by rw [hA]; exact div_pos (l1Coeff_pos hα1 m) h1α
  have hH_pos : 0 < H := by rw [hH]; exact div_pos (l1Coeff_pos hα1 (m + 1)) h1α
  -- Cauchy-Schwarz via nonnegativity of `∫ (t * f - g)^2` at `t = C / A`
  have hcs : C ^ 2 ≤ A * B := by
    set t := C / A
    have hsq_nonneg : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (t * f s - g s) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun s _ ↦ sq_nonneg _
    have hexpand : ∀ s, (t * f s - g s) ^ 2 =
        t ^ 2 * f s ^ 2 - (2 * t) * (f s * g s) + g s ^ 2 := fun s ↦ by ring
    simp_rw [hexpand] at hsq_nonneg
    have hlin : (∫ s in Ioo (0 : ℝ) 1,
        (t ^ 2 * f s ^ 2 - (2 * t) * (f s * g s) + g s ^ 2)) =
        t ^ 2 * A - (2 * t) * C + B := by
      have hi1 : IntegrableOn (fun s ↦ t ^ 2 * f s ^ 2) (Ioo (0 : ℝ) 1) :=
        hf2_int.const_mul (t ^ 2)
      have hi2 : IntegrableOn (fun s ↦ (2 * t) * (f s * g s)) (Ioo (0 : ℝ) 1) :=
        hfg_int.const_mul (2 * t)
      have hi12 : IntegrableOn (fun s ↦ t ^ 2 * f s ^ 2 - (2 * t) * (f s * g s)) (Ioo (0 : ℝ) 1) :=
        hi1.sub hi2
      rw [integral_add hi12 hg2_int, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul]
    rw [hlin] at hsq_nonneg
    have hsimp : t ^ 2 * A - 2 * t * C + B = (A * B - C ^ 2) / A := by
      simp only [t]; field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hsq_nonneg
    rcases hsq_nonneg with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hH2_lt : H ^ 2 < A * B := lt_of_lt_of_le (by nlinarith) hcs
  rw [hH, hA, hB] at hH2_lt
  have hmul := mul_lt_mul_of_pos_right hH2_lt (sq_pos_of_pos h1α)
  have h1 : (l1Coeff α (m + 1) / (1 - α)) ^ 2 * (1 - α) ^ 2 = (l1Coeff α (m + 1)) ^ 2 := by
    field_simp [h1α.ne']
  have h2 : l1Coeff α m / (1 - α) * (l1Coeff α (m + 2) / (1 - α)) * (1 - α) ^ 2 =
      l1Coeff α m * l1Coeff α (m + 2) := by
    field_simp [h1α.ne']
  linarith

private lemma l1Coeff_ratio_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (fun k : ℕ ↦ l1Coeff α (k + 1) / l1Coeff α k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h0 : 0 < l1Coeff α k := l1Coeff_pos hα1 k
  have h1 : 0 < l1Coeff α (k + 1) := l1Coeff_pos hα1 (k + 1)
  rw [div_lt_div_iff₀ h0 h1]
  have hsq := l1Coeff_sq_lt_mul hα0 hα1 (k := k + 1) (Nat.succ_pos k)
  rw [mul_comm (l1Coeff α (k + 1 + 1))]
  simpa [sq, Nat.add_sub_cancel] using hsq

private lemma compConv_diff_identity {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    (compConv α (n - 1) - compConv α n) =
      l1Coeff α n - ∑ i ∈ Finset.Ico 1 n,
        l1Coeff α (n - i) * (compConv α (i - 1) - compConv α i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have h1 := compConv_convolution_range hα1 m
  have h2 := compConv_convolution_range hα1 (m + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, compConv_zero, one_mul] at h2
  have hsub : ∑ j ∈ Finset.range (m + 1),
      (compConv α (m - j) - compConv α (m + 1 - j)) * l1Coeff α j = l1Coeff α (m + 1) := by
    have hsplit : ∑ j ∈ Finset.range (m + 1),
        (compConv α (m - j) - compConv α (m + 1 - j)) * l1Coeff α j =
        (∑ j ∈ Finset.range (m + 1), compConv α (m - j) * l1Coeff α j) -
          ∑ j ∈ Finset.range (m + 1), compConv α (m + 1 - j) * l1Coeff α j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, h1]; linarith
  rw [Finset.sum_range_succ', Nat.sub_zero, Nat.sub_zero, l1Coeff_zero hα1, mul_one] at hsub
  have hreindex : ∑ j ∈ Finset.range m,
      (compConv α (m - (j + 1)) - compConv α (m + 1 - (j + 1))) * l1Coeff α (j + 1) =
      ∑ i ∈ Finset.Ico 1 (m + 1),
        l1Coeff α (m + 1 - i) * (compConv α (i - 1) - compConv α i) := by
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have h1' : m - (j + 1) = m - j - 1 := by omega
      have h2' : m + 1 - (j + 1) = m - j := by omega
      have h3' : m + 1 - (m - j) = j + 1 := by omega
      rw [h1', h2', h3', mul_comm]
  rw [hreindex] at hsub
  simp only [Nat.succ_sub_one]
  linarith

/-- Kaluza's lemma: for $0 < \alpha < 1$, the discrete complementary convolution sequence
$\{p_n\}$ is strictly decreasing. -/
theorem compConv_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : StrictAnti (compConv α) := by
  set b : ℕ → ℝ := fun n ↦ compConv α (n - 1) - compConv α n
  have hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · have hid := compConv_diff_identity hα1 (le_refl 1)
        simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at hid
        change 0 < compConv α (1 - 1) - compConv α 1
        rw [hid]
        exact l1Coeff_pos hα1 1
      · have hid_n := compConv_diff_identity hα1 hn
        have hn1 : 1 ≤ n - 1 := by omega
        have hid_prev := compConv_diff_identity hα1 hn1
        set r := l1Coeff α n / l1Coeff α (n - 1)
        have ha_prev_pos : 0 < l1Coeff α (n - 1) := l1Coeff_pos hα1 (n - 1)
        have hr_mul : r * l1Coeff α (n - 1) = l1Coeff α n := div_mul_cancel₀ _ ha_prev_pos.ne'
        have hsplit : ∑ i ∈ Finset.Ico 1 n, l1Coeff α (n - i) * b i =
            (∑ i ∈ Finset.Ico 1 (n - 1), l1Coeff α (n - i) * b i) +
              l1Coeff α 1 * b (n - 1) := by
          have hn_eq : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_eq, Finset.sum_Ico_succ_top hn1]
          have h1 : (n - 1) + 1 - (n - 1) = 1 := by omega
          rw [h1, ← hn_eq]
        have hdecomp : b n = (r - l1Coeff α 1) * b (n - 1) +
            ∑ i ∈ Finset.Ico 1 (n - 1),
              (r * l1Coeff α (n - 1 - i) - l1Coeff α (n - i)) * b i := by
          have h1 : b n = l1Coeff α n - ∑ i ∈ Finset.Ico 1 n, l1Coeff α (n - i) * b i := hid_n
          have h2 : r * b (n - 1) = l1Coeff α n -
              ∑ i ∈ Finset.Ico 1 (n - 1), (r * l1Coeff α (n - 1 - i)) * b i := by
            have h2' : b (n - 1) = l1Coeff α (n - 1) -
                ∑ i ∈ Finset.Ico 1 (n - 1), l1Coeff α (n - 1 - i) * b i := hid_prev
            calc r * b (n - 1)
                = r * l1Coeff α (n - 1) -
                    r * ∑ i ∈ Finset.Ico 1 (n - 1), l1Coeff α (n - 1 - i) * b i := by
                  rw [h2', mul_sub]
              _ = l1Coeff α n -
                    ∑ i ∈ Finset.Ico 1 (n - 1), (r * l1Coeff α (n - 1 - i)) * b i := by
                  rw [hr_mul, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, hsplit]
          have hsum_sub :
              ∑ i ∈ Finset.Ico 1 (n - 1), (r * l1Coeff α (n - 1 - i) - l1Coeff α (n - i)) * b i =
              (∑ i ∈ Finset.Ico 1 (n - 1), (r * l1Coeff α (n - 1 - i)) * b i) -
                ∑ i ∈ Finset.Ico 1 (n - 1), l1Coeff α (n - i) * b i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_sub]; linarith
        rw [hdecomp]
        have hrmono := l1Coeff_ratio_strictMono hα0 hα1
        have hlead : 0 < (r - l1Coeff α 1) * b (n - 1) := by
          have hlt : l1Coeff α 1 / l1Coeff α 0 < l1Coeff α n / l1Coeff α (n - 1) := by
            have h := hrmono (show 0 < n - 1 by omega)
            simpa [Nat.sub_add_cancel hn] using h
          rw [l1Coeff_zero hα1, div_one] at hlt
          exact mul_pos (sub_pos.mpr hlt) (ih (n - 1) (by omega) hn1)
        have hrest : 0 ≤ ∑ i ∈ Finset.Ico 1 (n - 1),
            (r * l1Coeff α (n - 1 - i) - l1Coeff α (n - i)) * b i := by
          refine Finset.sum_nonneg fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          have hlt : l1Coeff α (n - i) / l1Coeff α (n - 1 - i) <
              l1Coeff α n / l1Coeff α (n - 1) := by
            have h := hrmono (show n - 1 - i < n - 1 by omega)
            have h1' : n - 1 - i + 1 = n - i := by omega
            have h2' : n - 1 + 1 = n := by omega
            simpa [h1', h2'] using h
          have hpos_den : 0 < l1Coeff α (n - 1 - i) := l1Coeff_pos hα1 (n - 1 - i)
          have hcoeff : 0 < r * l1Coeff α (n - 1 - i) - l1Coeff α (n - i) := by
            rw [div_lt_iff₀ hpos_den] at hlt
            linarith
          exact mul_nonneg hcoeff.le (ih i (by omega) hi.1).le
        linarith
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have h := hb_pos (n + 1) (Nat.succ_pos n)
  simp only [b, Nat.add_sub_cancel] at h
  linarith

/-- Non-strict upper bound $p_n \le (n + 1)^{\alpha - 1}$ for all $n \in \mathbb{N}$
and $0 < \alpha < 1$. -/
theorem compConv_le_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    compConv α n ≤ ((n + 1 : ℕ) : ℝ) ^ (α - 1) := by
  have hconv := compConv_convolution_range hα1 n
  have hle : compConv α n * ∑ j ∈ Finset.range (n + 1), l1Coeff α j ≤ 1 := by
    rw [← hconv, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hanti : compConv α n ≤ compConv α (n - j) :=
      (compConv_strictAnti hα0 hα1).antitone (Nat.sub_le n j)
    exact mul_le_mul_of_nonneg_right hanti (l1Coeff_pos hα1 j).le
  rw [sum_l1Coeff_range hα1 (n + 1)] at hle
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
  rw [show ((n + 1 : ℕ) : ℝ) ^ (α - 1) = 1 / ((n + 1 : ℕ) : ℝ) ^ (1 - α) by
    rw [one_div, ← Real.rpow_neg (by positivity)]; congr 1; ring]
  exact (le_div_iff₀ hpos).mpr (by linarith)

/-- Lemma 3.1(i) (eq. `Lem-0` of `main.tex`): for $0 < \alpha < 1$ and $n \ge 1$,
$p_n < (n + 1)^{\alpha - 1}$. -/
theorem lemma_3_1_i {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    compConv α n < ((n + 1 : ℕ) : ℝ) ^ (α - 1) := by
  have hconv := compConv_convolution_range hα1 n
  have hlt : compConv α n * ∑ j ∈ Finset.range (n + 1), l1Coeff α j < 1 := by
    rw [← hconv, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    · exact mul_le_mul_of_nonneg_right
        ((compConv_strictAnti hα0 hα1).antitone (Nat.sub_le n j)) (l1Coeff_pos hα1 j).le
    · rw [Nat.sub_self]
      exact mul_lt_mul_of_pos_right (compConv_strictAnti hα0 hα1 (Nat.pos_of_ne_zero (by omega)))
        (l1Coeff_pos hα1 n)
  rw [sum_l1Coeff_range hα1 (n + 1)] at hlt
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
  rw [show ((n + 1 : ℕ) : ℝ) ^ (α - 1) = 1 / ((n + 1 : ℕ) : ℝ) ^ (1 - α) by
    rw [one_div, ← Real.rpow_neg (by positivity)]; congr 1; ring]
  exact (lt_div_iff₀ hpos).mpr (by linarith)

private lemma l1_subinterval_rpow_ineq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j k : ℕ}
    (hkj : k < j) :
    ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)) ≤
      ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ((j : ℝ) - s) ^ (-α) * (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) := by
  set c := ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α
  have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    (Real.continuous_rpow_const hα0.le).continuousOn
  have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ s ^ α) (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg k) hs.1
    exact (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).differentiableAt.differentiableWithinAt
  obtain ⟨s₀, hs₀, hderiv⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ s ^ α) hk_lt hcont hdiff
  have hs₀_pos : 0 < s₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hs₀.1
  have hderiv_val : deriv (fun s : ℝ ↦ s ^ α) s₀ = α * s₀ ^ (α - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hs₀_pos.ne')).deriv
  have hc_eq : α * s₀ ^ (α - 1) = c := by
    rw [← hderiv_val, hderiv]
    have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one]
  have hj_sub : Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ioo (0 : ℝ) (j : ℝ) :=
    Ioo_subset_Ioo (Nat.cast_nonneg k) (by exact_mod_cast hkj)
  have hint_all : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α) * (s - 0) ^ (α - 1))
      (Ioo (0 : ℝ) (j : ℝ)) :=
    integrableOn_sub_rpow_mul_rpow (by exact_mod_cast (show 0 < j by omega))
      (by linarith) (by linarith)
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)))
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ α * (((j : ℝ) - s) ^ (-α) * (s - 0) ^ (α - 1)))
        (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := (hint_all.mono_set hj_sub).const_mul α
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp only [sub_zero]; ring
  have hint_kern : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α))
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
        ((j : ℝ) - ((k + 1 : ℕ) : ℝ)) ((j : ℝ) - (k : ℝ)) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α)) volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      simpa using (h0.comp_sub_left (j : ℝ)).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hk_lt.le).mp h1
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α) * c)
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := hint_kern.mul_const c
  have hint_spow : IntegrableOn (fun s : ℝ ↦ α * s ^ (α - 1))
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hk_lt.le).mp h0).const_mul α
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c) (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    integrableOn_const (hs := by simp)
  have hzero : ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), (c - α * s ^ (α - 1)) = 0 := by
    rw [integral_sub hint_const hint_spow]
    have h1 : ∫ _ in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), c = c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hk_lt.le]
      have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [this, one_mul]
    have h2 : ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), α * s ^ (α - 1) = c := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hk_lt.le,
        integral_rpow (Or.inl (by linarith))]
      have hαeq : α - 1 + 1 = α := by ring
      rw [hαeq]
      field_simp [hα0.ne']
      rfl
    linarith
  have hpt : ∀ s ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      0 ≤ (((j : ℝ) - s) ^ (-α) - ((j : ℝ) - s₀) ^ (-α)) * (c - α * s ^ (α - 1)) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg k) hs.1
    have hjs : 0 < (j : ℝ) - s := by
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      linarith [hs.2]
    have hjs₀ : 0 < (j : ℝ) - s₀ := by
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      linarith [hs₀.2]
    rcases le_total s s₀ with hle | hle
    · have hf1 : ((j : ℝ) - s) ^ (-α) ≤ ((j : ℝ) - s₀) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hjs₀ (by linarith) (by linarith)
      have hf2 : α * s₀ ^ (α - 1) ≤ α * s ^ (α - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hs_pos hle (by linarith)) hα0.le
      rw [hc_eq] at hf2
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hf1) (sub_nonpos.mpr hf2)
    · have hf1 : ((j : ℝ) - s₀) ^ (-α) ≤ ((j : ℝ) - s) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hjs (by linarith) (by linarith)
      have hf2 : α * s ^ (α - 1) ≤ α * s₀ ^ (α - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hs₀_pos hle (by linarith)) hα0.le
      rw [hc_eq] at hf2
      exact mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hf2)
  have hnonneg : 0 ≤ ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      (((j : ℝ) - s) ^ (-α) - ((j : ℝ) - s₀) ^ (-α)) * (c - α * s ^ (α - 1)) :=
    setIntegral_nonneg measurableSet_Ioo hpt
  have hexp : ∀ s,
      (((j : ℝ) - s) ^ (-α) - ((j : ℝ) - s₀) ^ (-α)) * (c - α * s ^ (α - 1)) =
      (((j : ℝ) - s) ^ (-α) * c - ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1))) -
        ((j : ℝ) - s₀) ^ (-α) * (c - α * s ^ (α - 1)) := fun s ↦ by ring
  simp_rw [hexp] at hnonneg
  have hint1 : IntegrableOn
      (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α) * c - ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)))
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := hint_rhs.sub hint_lhs
  have hint2 : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s₀) ^ (-α) * (c - α * s ^ (α - 1)))
      (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := (hint_const.sub hint_spow).const_mul _
  rw [integral_sub hint1 hint2, integral_sub hint_rhs hint_lhs, integral_const_mul,
    hzero, mul_zero, sub_zero] at hnonneg
  linarith

private lemma one_le_caputoL1Diff_rpow_div_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α / Real.Gamma (1 + α)) j := by
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hcap : caputoDeriv α 0 (fun t : ℝ ↦ t ^ α) (j : ℝ) = Real.Gamma (1 + α) := by
    have h := caputoDeriv_sub_rpow (α := α) (β := α) (a := 0) (x := (j : ℝ))
      hα1 hα0 (by positivity)
    simp only [sub_zero, sub_self, Real.rpow_zero, mul_one, add_comm α 1] at h
    rw [show 1 + α - α = 1 by ring, Real.Gamma_one, div_one] at h
    exact h
  have hcap_int : Real.Gamma (1 - α) * caputoDeriv α 0 (fun t : ℝ ↦ t ^ α) (j : ℝ) =
      ∫ s in Ioo (0 : ℝ) (j : ℝ), ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    simp only [smul_eq_mul, show 1 - α - 1 = -α by ring, div_mul_eq_mul_div,
      integral_div, mul_div_cancel₀ _ hG1.ne']
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [(Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).deriv]
  have hint_all : IntegrableOn (fun s : ℝ ↦ ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)))
      (Ioo (0 : ℝ) (j : ℝ)) := by
    have h0 : IntegrableOn (fun s : ℝ ↦ α * (((j : ℝ) - s) ^ (-α) * (s - 0) ^ (α - 1)))
        (Ioo (0 : ℝ) (j : ℝ)) :=
      (integrableOn_sub_rpow_mul_rpow (a := 0) (b := (j : ℝ)) (p := -α) (q := α - 1)
        (by positivity) (by linarith) (by linarith)).const_mul α
    refine h0.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp only [sub_zero]; ring
  have hsum_cap : Real.Gamma (1 - α) * caputoDeriv α 0 (fun t : ℝ ↦ t ^ α) (j : ℝ) =
      ∑ k ∈ Finset.range j,
        ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((j : ℝ) - s) ^ (-α) * (α * s ^ (α - 1)) := by
    rw [hcap_int, ← Nat.Ico_zero_eq_range]
    have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) := by simp
    rw [h0, ← sum_integral_Ioo_nat (Nat.zero_le j) (by simpa using hint_all)]
  have hsum_l1 : Real.Gamma (1 - α) * caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α) j =
      ∑ k ∈ Finset.range j,
        ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((j : ℝ) - s) ^ (-α) * (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) := by
    rw [caputoL1Diff_eq_sum_range, Real.one_rpow, div_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [integral_mul_const, ← mul_assoc]
    congr 1
    rw [caputoL1Weight_eq_sub hα1]
    have hGrec : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hGrec]
    have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk_lt.le,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) (j : ℝ),
      integral_rpow (Or.inl (by linarith))]
    have h1 : ((j - 1 - k + 1 : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by
      have : j - 1 - k + 1 = j - k := by omega
      rw [this, Nat.cast_sub hk.le]
    have h2 : ((j - 1 - k : ℕ) : ℝ) = (j : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have : j - 1 - k = j - (k + 1) := by omega
      rw [this, Nat.cast_sub hk]
    rw [h1, h2, show -α + 1 = 1 - α by ring]
    field_simp [hG1.ne', (show 1 - α ≠ 0 by linarith)]
  have hineq : Real.Gamma (1 - α) * caputoDeriv α 0 (fun t : ℝ ↦ t ^ α) (j : ℝ) ≤
      Real.Gamma (1 - α) * caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α) j := by
    rw [hsum_cap, hsum_l1]
    exact Finset.sum_le_sum fun k hk ↦ l1_subinterval_rpow_ineq hα0 hα1 (Finset.mem_range.mp hk)
  have hle : Real.Gamma (1 + α) ≤ caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α) j := by
    rw [← hcap]
    exact le_of_mul_le_mul_left hineq hG1
  have hscale : caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α / Real.Gamma (1 + α)) j =
      (Real.Gamma (1 + α))⁻¹ * caputoL1Diff α 1 (fun k ↦ (k : ℝ) ^ α) j := by
    simp_rw [div_eq_inv_mul]
    exact caputoL1Diff_const_mul α 1 (Real.Gamma (1 + α))⁻¹ (fun k ↦ (k : ℝ) ^ α) j
  rw [hscale, ← div_eq_inv_mul, one_le_div hG2]
  exact hle

/-- Lemma 3.1(iii) (eq. `Lem-2` of `main.tex`): for $0 < \alpha < 1$ and $n \ge 1$,
$\Gamma(2 - \alpha) \sum_{j = 1}^n p_{n - j} \le \frac{n^\alpha}{\Gamma(1 + \alpha)}$. -/
theorem lemma_3_1_iii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (2 - α) * ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) ≤
      (n : ℝ) ^ α / Real.Gamma (1 + α) := by
  set v : ℕ → ℝ := fun k ↦ (k : ℝ) ^ α / Real.Gamma (1 + α)
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  calc Real.Gamma (2 - α) * ∑ j ∈ Finset.Icc 1 n, compConv α (n - j)
      = ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) * (Real.Gamma (2 - α) * 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.Icc 1 n,
          compConv α (n - j) * (Real.Gamma (2 - α) * caputoL1Diff α 1 v j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (one_le_caputoL1Diff_rpow_div_gamma hα0 hα1 hj1) hG.le)
          (compConv_pos hα0 hα1 (n - j)).le
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
          compConv α (n - j) * l1Coeff α (j - k) * (v k - v (k - 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [caputoL1Diff_eq_sum_sub, Real.one_rpow, div_one, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [l1Coeff_eq_gamma_mul_caputoL1Weight hα1]
        ring
    _ = ∑ k ∈ Finset.Icc 1 n,
          (∑ j ∈ Finset.Icc k n, compConv α (n - j) * l1Coeff α (j - k)) * (v k - v (k - 1)) := by
        simp_rw [Finset.sum_mul]
        have hswap : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ → ℝ,
            ∑ j ∈ s, ∑ k ∈ s with k ≤ j, f j k =
              ∑ k ∈ s, ∑ j ∈ s with k ≤ j, f j k := by
          intro s f
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
        have hlhs : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
            compConv α (n - j) * l1Coeff α (j - k) * (v k - v (k - 1)) =
            ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n with k ≤ j,
              compConv α (n - j) * l1Coeff α (j - k) * (v k - v (k - 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hset : Finset.Icc 1 j = (Finset.Icc 1 n).filter (fun k ↦ k ≤ j) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hj).2; omega
          rw [hset]
        have hrhs : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n,
            compConv α (n - j) * l1Coeff α (j - k) * (v k - v (k - 1)) =
            ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n with k ≤ j,
              compConv α (n - j) * l1Coeff α (j - k) * (v k - v (k - 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hset : Finset.Icc k n = (Finset.Icc 1 n).filter (fun j ↦ k ≤ j) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hk).1; omega
          rw [hset]
        rw [hlhs, hrhs]
        exact hswap (Finset.Icc 1 n) _
    _ = ∑ k ∈ Finset.Icc 1 n, (v k - v (k - 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn := (Finset.mem_Icc.mp hk).2
        rw [lemma_3_1_ii hα1 hkn, one_mul]
    _ = v n - v 0 := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        have hlen : n + 1 - 1 = n := by omega
        rw [hlen]
        have hterm : ∀ k ∈ Finset.range n, v (1 + k) - v (1 + k - 1) = v (k + 1) - v k := by
          intro k _
          rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
    _ = (n : ℝ) ^ α / Real.Gamma (1 + α) := by
        simp [v, Real.zero_rpow hα0.ne']

/-! ### Lemma 3.2: Weighted Kernel-Sum Bounds -/

/-- Uniform exact kernel-sum bound for all $\gamma < 1$ over $1 \le i < n$:
$\sum_{i = 1}^{n - 1} p_{n - i} i^{-\gamma} \le
\frac{\Gamma(\alpha) \Gamma(1 - \gamma)}{\Gamma(1 - \gamma + \alpha)} n^{\alpha - \gamma}$. -/
theorem sum_compConv_mul_rpow_Ico_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ) ≤
      Real.Gamma α * (Real.Gamma (1 - γ) / Real.Gamma (1 - γ + α)) * (n : ℝ) ^ (α - γ) := by
  have hint : IntegrableOn (fun s : ℝ ↦ ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ))
      (Ioo (0 : ℝ) (n : ℝ)) := by
    have h0 := integrableOn_sub_rpow_mul_rpow (a := 0) (b := (n : ℝ)) (p := α - 1) (q := -γ)
      (by positivity) (by linarith) (by linarith)
    simpa [sub_zero] using h0
  have hbeta : ∫ s in Ioo (0 : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) =
      Real.Gamma α * (Real.Gamma (1 - γ) / Real.Gamma (1 - γ + α)) * (n : ℝ) ^ (α - γ) := by
    have hrl := riemannLiouvilleIntegral_sub_rpow (α := α) (β := -γ) (a := 0) (x := (n : ℝ))
      hα0 (by linarith) (by positivity)
    rw [riemannLiouvilleIntegral_def] at hrl
    simp only [sub_zero, smul_eq_mul, div_mul_eq_mul_div, integral_div] at hrl
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hmul := congr_arg (Real.Gamma α * ·) hrl
    rw [mul_div_cancel₀ _ hGα.ne'] at hmul
    rw [hmul, show -γ + 1 = 1 - γ by ring, show α + -γ = α - γ by ring,
      show α - γ + 1 = 1 - γ + α by ring]
    ring
  rw [← hbeta]
  have hnonneg : ∀ s ∈ Ioo (0 : ℝ) (n : ℝ), 0 ≤ ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)
  by_cases hγ0 : 0 ≤ γ
  · have hstep : ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ) ≤
        ∑ k ∈ Finset.Ico 0 (n - 1),
          ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
      have hshift : ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ) =
          ∑ k ∈ Finset.Ico 0 (n - 1),
            compConv α (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi
          have : i - 1 + 1 = i := by omega
          rw [this]
      rw [hshift]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hsub : Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ioo (0 : ℝ) (n : ℝ) :=
        Ioo_subset_Ioo (Nat.cast_nonneg k) (by exact_mod_cast (show k + 1 ≤ n by omega))
      have hpt : ∀ s ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          compConv α (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-γ) ≤
            ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
        intro s hs
        have hp : compConv α (n - (k + 1)) ≤ (((n - (k + 1) + 1 : ℕ) : ℝ)) ^ (α - 1) :=
          compConv_le_rpow hα0 hα1 (n - (k + 1))
        have hcast : ((n - (k + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
          have : n - (k + 1) + 1 = n - k := by omega
          rw [this, Nat.cast_sub (by omega)]
        rw [hcast] at hp
        have hns : 0 < (n : ℝ) - s := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
          linarith [hs.2]
        have hp' : ((n : ℝ) - (k : ℝ)) ^ (α - 1) ≤ ((n : ℝ) - s) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hns (by linarith [hs.1]) (by linarith)
        have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg k) hs.1
        have hq : ((k + 1 : ℕ) : ℝ) ^ (-γ) ≤ s ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hs_pos hs.2.le (by linarith)
        exact mul_le_mul (hp.trans hp') hq
          (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hns.le _)
      calc compConv α (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-γ)
          = ∫ _ in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
              compConv α (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
            rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioo_of_le (by exact_mod_cast Nat.le_succ k)]
            have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
            rw [this, one_mul]
        _ ≤ ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp))
              (hint.mono_set hsub) measurableSet_Ioo hpt
    have hsub0 : Ioo (0 : ℝ) ((n - 1 : ℕ) : ℝ) ⊆ Ioo (0 : ℝ) (n : ℝ) :=
      Ioo_subset_Ioo_right (by exact_mod_cast Nat.sub_le n 1)
    calc ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ)
        ≤ ∫ s in Ioo ((0 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
          rw [← sum_integral_Ioo_nat (Nat.zero_le (n - 1)) (by simpa using hint.mono_set hsub0)]
          exact hstep
      _ ≤ ∫ s in Ioo (0 : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
          rw [Nat.cast_zero]
          exact setIntegral_mono_set hint
            (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg) hsub0.eventuallySubset
  · push Not at hγ0
    have hstep : ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ) ≤
        ∑ i ∈ Finset.Ico 1 n,
          ∫ s in Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hsub : Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ) ⊆ Ioo (0 : ℝ) (n : ℝ) :=
        Ioo_subset_Ioo (Nat.cast_nonneg i) (by exact_mod_cast (show i + 1 ≤ n by omega))
      have hpt : ∀ s ∈ Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ),
          compConv α (n - i) * (i : ℝ) ^ (-γ) ≤ ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
        intro s hs
        have hp : compConv α (n - i) ≤ (((n - i + 1 : ℕ) : ℝ)) ^ (α - 1) :=
          compConv_le_rpow hα0 hα1 (n - i)
        have hcast : ((n - i + 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hi.2.le, Nat.cast_one]
        rw [hcast] at hp
        have hns : 0 < (n : ℝ) - s := by
          have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
          linarith [hs.2]
        have hp' : ((n : ℝ) - (i : ℝ) + 1) ^ (α - 1) ≤ ((n : ℝ) - s) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hns (by linarith [hs.1]) (by linarith)
        have hq : (i : ℝ) ^ (-γ) ≤ s ^ (-γ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg i) hs.1.le (by linarith)
        exact mul_le_mul (hp.trans hp') hq
          (Real.rpow_nonneg (Nat.cast_nonneg i) _) (Real.rpow_nonneg hns.le _)
      calc compConv α (n - i) * (i : ℝ) ^ (-γ)
          = ∫ _ in Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ), compConv α (n - i) * (i : ℝ) ^ (-γ) := by
            rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioo_of_le (by exact_mod_cast Nat.le_succ i)]
            have : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
            rw [this, one_mul]
        _ ≤ ∫ s in Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp))
              (hint.mono_set hsub) measurableSet_Ioo hpt
    have hsub1 : Ioo ((1 : ℕ) : ℝ) (n : ℝ) ⊆ Ioo (0 : ℝ) (n : ℝ) :=
      Ioo_subset_Ioo_left (by norm_num)
    calc ∑ i ∈ Finset.Ico 1 n, compConv α (n - i) * (i : ℝ) ^ (-γ)
        ≤ ∫ s in Ioo ((1 : ℕ) : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) := by
          rw [← sum_integral_Ioo_nat hn (hint.mono_set hsub1)]
          exact hstep
      _ ≤ ∫ s in Ioo (0 : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (α - 1) * s ^ (-γ) :=
          setIntegral_mono_set hint
            (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg) hsub1.eventuallySubset

/-- Lemma 3.2 (case $\gamma < 1$, eq. `lemmar` of `main.tex`): for $0 < \alpha < 1$ and
$\gamma < 1$, there exists $C > 0$ depending only on $\alpha$ and $\gamma$ such that for all
$n \ge 1$,
$\frac{1}{\Gamma(1 - \gamma)} \sum_{j = 1}^n p_{n - j} j^{-\gamma} \le
C \frac{n^{\alpha - \gamma}}{\Gamma(1 - \gamma + \alpha)}$. -/
theorem lemma_3_2_lt_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : γ < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (1 / Real.Gamma (1 - γ)) * ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ) ≤
        C * ((n : ℝ) ^ (α - γ) / Real.Gamma (1 - γ + α)) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1 : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - γ + α) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨Real.Gamma α + Real.Gamma (1 - γ + α) / Real.Gamma (1 - γ), by positivity, fun n hn ↦ ?_⟩
  have hsplit : ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ) =
      (∑ j ∈ Finset.Ico 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ)) + (n : ℝ) ^ (-γ) := by
    have hset : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp), Nat.sub_self, compConv_zero, one_mul, add_comm]
  rw [hsplit]
  have h1 := sum_compConv_mul_rpow_Ico_le hα0 hα1 hγ hn
  have h2 : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (α - γ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hinv_nonneg : 0 ≤ 1 / Real.Gamma (1 - γ) := by positivity
  calc (1 / Real.Gamma (1 - γ)) *
        ((∑ j ∈ Finset.Ico 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ)) + (n : ℝ) ^ (-γ))
      ≤ (1 / Real.Gamma (1 - γ)) *
          (Real.Gamma α * (Real.Gamma (1 - γ) / Real.Gamma (1 - γ + α)) * (n : ℝ) ^ (α - γ) +
            (n : ℝ) ^ (α - γ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hinv_nonneg
    _ = (Real.Gamma α + Real.Gamma (1 - γ + α) / Real.Gamma (1 - γ)) *
          ((n : ℝ) ^ (α - γ) / Real.Gamma (1 - γ + α)) := by
        field_simp [hG1.ne', hG2.ne']

private lemma sum_rpow_neg_le {γ : ℝ} (hγ : 1 < γ) (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) ^ (-γ) ≤ 1 + 1 / (γ - 1) := by
  cases m with
  | zero =>
    simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty]
    have : 0 < 1 / (γ - 1) := by positivity
    linarith
  | succ m =>
    have hsplit : ∑ j ∈ Finset.Ico 1 (m + 2), (j : ℝ) ^ (-γ) =
        1 + ∑ j ∈ Finset.Ico 2 (m + 2), (j : ℝ) ^ (-γ) := by
      have hset : Finset.Ico 1 (m + 2) = insert 1 (Finset.Ico 2 (m + 2)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    rw [hsplit]
    have hshift : ∑ j ∈ Finset.Ico 2 (m + 2), (j : ℝ) ^ (-γ) =
        ∑ k ∈ Finset.Ico 1 (m + 1), ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj
        have : j - 1 + 1 = j := by omega
        rw [this]
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-γ)) (Ioo (1 : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-γ)) (Icc (1 : ℝ) ((m + 1 : ℕ) : ℝ)) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl (show s ≠ 0 by linarith [hs.1])
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hbound : ∑ k ∈ Finset.Ico 1 (m + 1), ((k + 1 : ℕ) : ℝ) ^ (-γ) ≤
        ∫ s in Ioo ((1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ), s ^ (-γ) := by
      rw [← sum_integral_Ioo_nat (Nat.succ_pos m) (by simpa using hint)]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hsub : Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ioo (1 : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Ioo_subset_Ioo (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
      calc ((k + 1 : ℕ) : ℝ) ^ (-γ)
          = ∫ _ in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
            rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioo_of_le (by exact_mod_cast Nat.le_succ k)]
            have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
            rw [this, one_mul]
        _ ≤ ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), s ^ (-γ) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp))
              (hint.mono_set hsub) measurableSet_Ioo fun s hs ↦
                Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by exact_mod_cast hk.1) hs.1.le)
                  hs.2.le (by linarith)
    have heval : ∫ s in Ioo ((1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ), s ^ (-γ) ≤ 1 / (γ - 1) := by
      have h1le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [Nat.cast_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h1le,
        integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
          rw [Set.uIcc_of_le h1le] at hmem; linarith [hmem.1]⟩)]
      rw [Real.one_rpow]
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-γ + 1) := Real.rpow_nonneg (by positivity) _
      have hdiv : (((m + 1 : ℕ) : ℝ) ^ (-γ + 1) - 1) / (-γ + 1) =
          (1 - ((m + 1 : ℕ) : ℝ) ^ (-γ + 1)) / (γ - 1) := by
        have hne : γ - 1 ≠ 0 := by linarith
        have hne' : -γ + 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    rw [hshift]
    linarith [hbound.trans heval]

/-- Lemma 3.2 (case $\gamma > 1$, eq. `lemmar` of `main.tex`): for $0 < \alpha < 1$ and
$\gamma > 1$, there exists $C > 0$ depending only on $\alpha$ and $\gamma$ such that for all
$n \ge 1$, $\sum_{j = 1}^n p_{n - j} j^{-\gamma} \le C n^{\alpha - 1}$. -/
theorem lemma_3_2_gt_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 1 < γ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ) ≤ C * (n : ℝ) ^ (α - 1) := by
  have hG1 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  set C₁ := (2 : ℝ) ^ (1 - α) * (1 + 1 / (γ - 1))
  set C₂ := (2 : ℝ) ^ γ / (Real.Gamma (2 - α) * Real.Gamma (1 + α))
  refine ⟨1 + C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  set m := n / 2
  have hm_le : m + 1 ≤ n := by omega
  have hsplit1 : ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ) =
      (∑ j ∈ Finset.Ico 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ)) + (n : ℝ) ^ (-γ) := by
    have hset : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp), Nat.sub_self, compConv_zero, one_mul, add_comm]
  have hsplit2 : ∑ j ∈ Finset.Ico 1 n, compConv α (n - j) * (j : ℝ) ^ (-γ) =
      (∑ j ∈ Finset.Ico 1 (m + 1), compConv α (n - j) * (j : ℝ) ^ (-γ)) +
        ∑ j ∈ Finset.Ico (m + 1) n, compConv α (n - j) * (j : ℝ) ^ (-γ) :=
    (Finset.sum_Ico_consecutive _ (Nat.succ_pos m) hm_le).symm
  have htop : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (α - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfirst : ∑ j ∈ Finset.Ico 1 (m + 1), compConv α (n - j) * (j : ℝ) ^ (-γ) ≤
      C₁ * (n : ℝ) ^ (α - 1) := by
    have hterm : ∀ j ∈ Finset.Ico 1 (m + 1),
        compConv α (n - j) * (j : ℝ) ^ (-γ) ≤
          ((2 : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1)) * (j : ℝ) ^ (-γ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hhalf : (n : ℝ) / 2 ≤ ((n - j + 1 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n - j + 1) := by omega
        have hcast : (n : ℝ) ≤ 2 * ((n - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hp : compConv α (n - j) ≤ ((n : ℝ) / 2) ^ (α - 1) :=
        (compConv_le_rpow hα0 hα1 (n - j)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith))
      have hdiv : ((n : ℝ) / 2) ^ (α - 1) = (2 : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1) := by
        rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), show -(α - 1) = 1 - α by ring, mul_comm]
      rw [hdiv] at hp
      exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    calc ∑ j ∈ Finset.Ico 1 (m + 1), compConv α (n - j) * (j : ℝ) ^ (-γ)
        ≤ ∑ j ∈ Finset.Ico 1 (m + 1),
            ((2 : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1)) * (j : ℝ) ^ (-γ) :=
          Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1)) *
            ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) ^ (-γ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1)) * (1 + 1 / (γ - 1)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le hγ m) (by positivity)
      _ = C₁ * (n : ℝ) ^ (α - 1) := by ring
  have hsecond : ∑ j ∈ Finset.Ico (m + 1) n, compConv α (n - j) * (j : ℝ) ^ (-γ) ≤
      C₂ * (n : ℝ) ^ (α - 1) := by
    have hterm : ∀ j ∈ Finset.Ico (m + 1) n,
        compConv α (n - j) * (j : ℝ) ^ (-γ) ≤
          compConv α (n - j) * ((2 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hhalf : (n : ℝ) / 2 ≤ (j : ℝ) := by
        have hnat : n ≤ 2 * j := by omega
        have hcast : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow : (j : ℝ) ^ (-γ) ≤ ((n : ℝ) / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      have hdiv : ((n : ℝ) / 2) ^ (-γ) = (2 : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
        rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      rw [hdiv] at hpow
      exact mul_le_mul_of_nonneg_left hpow (compConv_pos hα0 hα1 (n - j)).le
    have hsub_sum : ∑ j ∈ Finset.Ico (m + 1) n, compConv α (n - j) ≤
        ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ (compConv_pos hα0 hα1 _).le
      intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
    have h31 := lemma_3_1_iii hα0 hα1 hn
    have hsum_le : ∑ j ∈ Finset.Icc 1 n, compConv α (n - j) ≤
        (n : ℝ) ^ α / (Real.Gamma (2 - α) * Real.Gamma (1 + α)) := by
      rw [le_div_iff₀ (mul_pos hG1 hG2)]
      have hmul := (le_div_iff₀ hG2).mp h31
      linarith
    have hpow_mul : (n : ℝ) ^ α * (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (α - 1) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    calc ∑ j ∈ Finset.Ico (m + 1) n, compConv α (n - j) * (j : ℝ) ^ (-γ)
        ≤ ∑ j ∈ Finset.Ico (m + 1) n,
            compConv α (n - j) * ((2 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Ico (m + 1) n, compConv α (n - j)) *
            ((2 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((n : ℝ) ^ α / (Real.Gamma (2 - α) * Real.Gamma (1 + α))) *
            ((2 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_right (hsub_sum.trans hsum_le) (by positivity)
      _ = C₂ * ((n : ℝ) ^ α * (n : ℝ) ^ (-γ)) := by ring
      _ ≤ C₂ * (n : ℝ) ^ (α - 1) := mul_le_mul_of_nonneg_left hpow_mul (by positivity)
  rw [hsplit1, hsplit2]
  linarith

/-- Weighted sum identity $\sum_{k = 0}^{n - 1} p_k (n - k)^{1 - \alpha} = n$
for $\alpha < 1$ and all $n \in \mathbb{N}$. -/
theorem sum_compConv_mul_rpow_one_sub {α : ℝ} (hα1 : α < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, compConv α k * ((n - k : ℕ) : ℝ) ^ (1 - α) = (n : ℝ) := by
  have h1 : (n : ℝ) = ∑ m ∈ Finset.range n,
      ∑ k ∈ Finset.range (m + 1), compConv α k * l1Coeff α (m - k) := by
    calc (n : ℝ)
        = ∑ _m ∈ Finset.range n, (1 : ℝ) := by simp
      _ = ∑ m ∈ Finset.range n,
            ∑ j ∈ Finset.range (m + 1), compConv α (m - j) * l1Coeff α j := by
          refine Finset.sum_congr rfl fun m _ ↦ (compConv_convolution_range hα1 m).symm
      _ = ∑ m ∈ Finset.range n,
            ∑ k ∈ Finset.range (m + 1), compConv α k * l1Coeff α (m - k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_range_reflect (fun k ↦ compConv α k * l1Coeff α (m - k)) (m + 1)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have h1' : m + 1 - 1 - j = m - j := by omega
          have h2' : m - (m - j) = j := by omega
          rw [h1', h2']
  rw [h1]
  have hswap : ∑ m ∈ Finset.range n,
      ∑ k ∈ Finset.range (m + 1), compConv α k * l1Coeff α (m - k) =
      ∑ k ∈ Finset.range n,
        ∑ m ∈ Finset.Ico k n, compConv α k * l1Coeff α (m - k) := by
    have hlhs : ∑ m ∈ Finset.range n,
        ∑ k ∈ Finset.range (m + 1), compConv α k * l1Coeff α (m - k) =
        ∑ m ∈ Finset.range n,
          ∑ k ∈ Finset.range n with k ≤ m, compConv α k * l1Coeff α (m - k) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hset : Finset.range (m + 1) = (Finset.range n).filter (fun k ↦ k ≤ m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_filter]
        rw [Finset.mem_range] at hm; omega
      rw [hset]
    have hrhs : ∑ k ∈ Finset.range n,
        ∑ m ∈ Finset.Ico k n, compConv α k * l1Coeff α (m - k) =
        ∑ k ∈ Finset.range n,
          ∑ m ∈ Finset.range n with k ≤ m, compConv α k * l1Coeff α (m - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : Finset.Ico k n = (Finset.range n).filter (fun m ↦ k ≤ m) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
    rw [hlhs, hrhs]
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ j ∈ Finset.range (n - k), l1Coeff α (k + j - k) = l1Coeff α j := fun j _ ↦ by
    rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hterm, sum_l1Coeff_range hα1 (n - k)]

end

end Papers.arxiv_2101_04554
