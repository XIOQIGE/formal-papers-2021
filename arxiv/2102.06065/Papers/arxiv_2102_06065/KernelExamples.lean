module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.Kernel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Admissible Chemotaxis Kernel Examples (`r:K`)

This module formalizes the remaining chemotaxis kernel families listed in `r:K` of
arXiv:2102.06065 (complementing the Keller--Segel exponential kernel `kellerSegelKernel` from
`r:K`(i) in `Papers.«arxiv-2102.06065».Kernel`):

1. `indicatorKernel` (`r:K`(ii)): the compactly-supported indicator kernel
   `K(x) = -(sign(x) / 2) 1_{[-1, 1]}(x)` and its admissibility proof.
2. `algebraicKernel` (`r:K`(iii)): the algebraic power-law kernel
   `K_k(x) = -(sign(x) / 2) (1 + |x| / (k - 1))^{-k}`, its admissibility for the sharp range
   `3 < k`, and the counterexample `errata_algebraicKernel_three_not_admissible` at `k = 3`.
3. `stretchedExpScale`, `stretchedExpKernel` (`r:K`(iv)): the stretched-exponential kernel
   `K_α(x) = -(sign(x) / 2) exp(-|x|^α / D_α)` with `D_α = (∫_0^∞ e^{-x^α} dx)^{-α}` and its
   admissibility for all `α ∈ (0, 1)`.

## Main declarations

- `indicatorKernel`, `isAdmissibleKernel_indicatorKernel`: compactly-supported indicator kernel
  (`r:K`(ii)) and its admissibility.
- `algebraicKernel`, `isAdmissibleKernel_algebraicKernel`,
  `errata_algebraicKernel_three_not_admissible`: algebraic power-law kernel (`r:K`(iii)),
  admissibility for `3 < k`, and non-admissibility counterexample at `k = 3`.
- `stretchedExpScale`, `stretchedExpScale_pos`, `stretchedExpKernel`,
  `isAdmissibleKernel_stretchedExpKernel`: stretched-exponential scale and kernel (`r:K`(iv)) and
  admissibility for `α ∈ (0, 1)`.

## Source correspondence

- Compactly-supported indicator kernel (`r:K`(ii)): `indicatorKernel`,
  `isAdmissibleKernel_indicatorKernel`.
- Algebraic power-law kernel (`r:K`(iii)): `algebraicKernel`, `isAdmissibleKernel_algebraicKernel`,
  `errata_algebraicKernel_three_not_admissible`.
- Stretched-exponential kernel (`r:K`(iv)): `stretchedExpScale`, `stretchedExpKernel`,
  `isAdmissibleKernel_stretchedExpKernel`.

## Formalization notes

- In `r:K`(iii) (`negative_chemo.tex`, line 257), the preprint lists
  `K(x) = -(sign(x) / 2) (1 + |x| / (k - 1))^{-k}` as admissible for `k > 2`. While `K ∈ L¹(ℝ)`,
  `‖K‖_{L¹} = 1`, and `K̄ ∈ L¹(ℝ)` hold for every `k > 2`, the tail antiderivative satisfies
  `K̄(x) = (1 / 2) (1 + |x| / (k - 1))^{1 - k}`, so the standing moment condition
  `(1 + |x|) K̄(x) ∈ L¹(ℝ)` (`e:K_antiderivative`) holds if and only if `k > 3`
  (witnessed at `k = 3 > 2` by `errata_algebraicKernel_three_not_admissible`, and proved for all
  `k > 3` in `isAdmissibleKernel_algebraicKernel`).
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Set
open scoped Topology

/-! ### Shared odd/even half-line admissibility criteria -/

private lemma integral_Iic_eq_integral_Ioi_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) :
    ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← show ∫ x in Set.Ioi (0 : ℝ), f (-x) = ∫ x in Set.Iic (0 : ℝ), f x by
    simp [integral_comp_neg_Ioi]]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf x

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x = 0 := by
  have h := integral_neg_eq_self f volume
  have h' : ∫ x, f (-x) = -(∫ x, f x) := by simp_rw [hodd]; exact integral_neg f
  linarith

private lemma integrable_of_odd_integrableOn_Ioi {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x)
    (hint : IntegrableOn f (Set.Ioi 0) volume) : Integrable f volume := by
  have hg : Integrable ((Set.Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hf0 : f 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  refine (hg.sub hg.comp_neg).congr (ae_of_all _ fun x ↦ ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Set.mem_Ioi, not_lt.mpr hx.le, neg_pos.mpr hx, hodd]
  · simp [hf0]
  · simp [Set.mem_Ioi, hx, not_lt.mpr (neg_lt_zero.mpr hx).le]

private lemma integrable_of_even_integrableOn_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hint : IntegrableOn f (Set.Ioi 0) volume) : Integrable f volume := by
  have hg : Integrable ((Set.Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint
  refine (hg.add hg.comp_neg).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx) with hlt | hgt
  · simp [Set.mem_Ioi, not_lt.mpr hlt.le, neg_pos.mpr hlt, heven]
  · simp [Set.mem_Ioi, hgt, not_lt.mpr (neg_lt_zero.mpr hgt).le]

private lemma kernelAntideriv_even_of_odd {K : ℝ → ℝ} (hint : Integrable K volume)
    (hodd : ∀ x, K (-x) = -K x) (x : ℝ) :
    kernelAntideriv K (-x) = kernelAntideriv K x := by
  have hsplit : (∫ y in Set.Iic (-x), K y) + (∫ y in Set.Ioi (-x), K y) = 0 := by
    simpa [compl_Iic, integral_odd_eq_zero hodd] using integral_add_compl measurableSet_Iic hint
  have hcomp : ∫ y in Set.Ioi x, K (-y) = ∫ y in Set.Iic (-x), K y := integral_comp_neg_Ioi x K
  have hneg : ∫ y in Set.Ioi x, K (-y) = -(∫ y in Set.Ioi x, K y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hodd y, integral_neg]
  rw [kernelAntideriv_def, kernelAntideriv_def]; linarith

private lemma continuous_kernelAntideriv_of_integrable {K : ℝ → ℝ} (hint : Integrable K volume) :
    Continuous (kernelAntideriv K) := by
  have hprim : ∀ x : ℝ, kernelAntideriv K x = kernelAntideriv K 0 + ∫ y in (0 : ℝ)..x, K y := by
    intro x
    rw [kernelAntideriv_def, kernelAntideriv_def]
    rcases le_total 0 x with hx | hx
    · have hadd := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x))
        measurableSet_Ioi hint.integrableOn hint.integrableOn
      rw [Set.Ioc_union_Ioi_eq_Ioi hx] at hadd
      rw [intervalIntegral.integral_of_le hx]; linarith
    · have hadd := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := x) (b := (0 : ℝ)))
        measurableSet_Ioi hint.integrableOn hint.integrableOn
      rw [Set.Ioc_union_Ioi_eq_Ioi hx] at hadd
      rw [intervalIntegral.integral_of_ge hx]; linarith
  exact (continuous_const.add <|
    intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0).congr
      fun x ↦ (hprim x).symm

private lemma integral_abs_of_odd_nonpos {K : ℝ → ℝ} (hint : Integrable K volume)
    (hodd : ∀ x, K (-x) = -K x) (hnonpos : ∀ x > 0, K x ≤ 0) :
    ∫ x, |K x| = 2 * kernelAntideriv K 0 := by
  have hsplit :
      (∫ x in Set.Iic (0 : ℝ), |K x|) + (∫ x in Set.Ioi (0 : ℝ), |K x|) = ∫ x, |K x| := by
    simpa [compl_Iic] using integral_add_compl measurableSet_Iic hint.abs
  rw [integral_Iic_eq_integral_Ioi_of_even (fun x ↦ by rw [hodd, abs_neg])] at hsplit
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), |K x| = kernelAntideriv K 0 := by
    rw [kernelAntideriv_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ abs_of_nonpos (hnonpos x hx)
  linarith

private lemma isAdmissibleKernel_of_odd_Ioi {K : ℝ → ℝ} (hodd : ∀ x, K (-x) = -K x)
    (hmono : MonotoneOn K (Set.Ioi 0)) (hnonpos : ∀ x > 0, K x ≤ 0)
    (htendsto : Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))))
    (hint : IntegrableOn K (Set.Ioi 0) volume) (hk0 : kernelAntideriv K 0 = 1 / 2)
    (hweight : IntegrableOn (fun x : ℝ ↦ (1 + x) * kernelAntideriv K x) (Set.Ioi 0) volume) :
    IsAdmissibleKernel K := by
  have hInt : Integrable K volume := integrable_of_odd_integrableOn_Ioi hodd hint
  have hlow : ∀ x > 0, -(1 / 2) ≤ K x := fun x hx ↦
    le_of_tendsto htendsto <| by
      filter_upwards [Ioo_mem_nhdsGT hx] with y hy using hmono hy.1 hx hy.2.le
  rw [isAdmissibleKernel_iff]
  refine ⟨hInt, ⟨1 / 2, fun x ↦ ?_⟩, hodd, ?_, hmono, hnonpos, ?_, htendsto, ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 := hlow (-x) (neg_pos.mpr hx)
      have h2 := hnonpos (-x) (neg_pos.mpr hx)
      rw [hodd] at h1 h2; rw [abs_of_nonneg (by linarith)]; linarith
    · have h0 := hodd 0; rw [neg_zero] at h0
      rw [show K 0 = 0 by linarith, abs_zero]; norm_num
    · rw [abs_of_nonpos (hnonpos x hx)]; linarith [hlow x hx]
  · intro x hx y hy hxy
    have h := hmono (neg_pos.mpr (Set.mem_Iio.mp hy)) (neg_pos.mpr (Set.mem_Iio.mp hx))
      (neg_le_neg hxy)
    rw [hodd, hodd] at h; linarith
  · rw [integral_abs_of_odd_nonpos hInt hodd hnonpos, hk0]; norm_num
  · refine integrable_of_even_integrableOn_Ioi
      (fun x ↦ by rw [abs_neg, kernelAntideriv_even_of_odd hInt hodd]) ?_
    exact hweight.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi

/-! ### `r:K`(ii): Compactly-supported indicator kernel -/

/-- The compactly-supported indicator chemotaxis kernel
`K(x) = -(sign(x) / 2) 1_{[-1, 1]}(x)` (`r:K`(ii)). -/
noncomputable def indicatorKernel (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc 0 1 then -(1 / 2) else if x ∈ Set.Ico (-1) 0 then 1 / 2 else 0

lemma indicatorKernel_def :
    indicatorKernel = fun x : ℝ ↦
      if x ∈ Set.Ioc 0 1 then -(1 / 2) else if x ∈ Set.Ico (-1) 0 then 1 / 2 else 0 := rfl

lemma indicatorKernel_apply (x : ℝ) :
    indicatorKernel x =
      if x ∈ Set.Ioc 0 1 then -(1 / 2) else if x ∈ Set.Ico (-1) 0 then 1 / 2 else 0 := rfl

@[simp]
lemma indicatorKernel_zero : indicatorKernel 0 = 0 := by
  simp [indicatorKernel_apply]

@[simp]
lemma indicatorKernel_neg (x : ℝ) : indicatorKernel (-x) = -indicatorKernel x := by
  have h1 : -x ∈ Set.Ioc (0 : ℝ) 1 ↔ x ∈ Set.Ico (-1) 0 := by
    simp only [Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have h2 : -x ∈ Set.Ico (-1 : ℝ) 0 ↔ x ∈ Set.Ioc 0 1 := by
    simp only [Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  simp only [indicatorKernel_apply, h1, h2]
  split_ifs with ha hb
  · exfalso; linarith [ha.2, hb.1]
  · norm_num
  · norm_num
  · norm_num

private lemma kernelAntideriv_indicatorKernel_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    kernelAntideriv indicatorKernel x = if x ≤ 1 then (1 - x) / 2 else 0 := by
  have hcongr : ∫ y in Set.Ioi x, indicatorKernel y =
      ∫ y in Set.Ioi x, (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ -(1 / 2 : ℝ)) y :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      have hy0 : 0 < y := hx.trans_lt hy
      simp only [indicatorKernel_apply, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ico, hy0,
        true_and, not_lt.mpr hy0.le, and_false, ↓reduceIte]
  have hinter : Set.Ioi x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc x 1 := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.trans_lt h.1, h.2⟩⟩
  rw [kernelAntideriv_def, hcongr, setIntegral_indicator measurableSet_Ioc, hinter]
  split_ifs with hx1
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le hx1, smul_eq_mul]; ring
  · rw [Set.Ioc_eq_empty (by linarith), setIntegral_empty, neg_zero]

/-- The compactly-supported indicator kernel `indicatorKernel` satisfies all standing admissibility
assumptions of arXiv:2102.06065 (`r:K`(ii)). -/
theorem isAdmissibleKernel_indicatorKernel : IsAdmissibleKernel indicatorKernel := by
  have hint_pos : IntegrableOn indicatorKernel (Set.Ioi 0) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ -(1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
      integrableOn_const (by simp)
    refine ((integrable_indicator_iff measurableSet_Ioc).mpr hconst).integrableOn.congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [indicatorKernel_apply, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ico,
      Set.mem_Ioi.mp hx, true_and, not_lt.mpr (Set.mem_Ioi.mp hx).le, and_false, ↓reduceIte]
  refine isAdmissibleKernel_of_odd_Ioi indicatorKernel_neg ?_ ?_ ?_ hint_pos ?_ ?_
  · intro x hx y hy hxy
    have hx' : x ∉ Set.Ico (-1 : ℝ) 0 := fun h ↦ not_lt.mpr (Set.mem_Ioi.mp hx).le h.2
    have hy' : y ∉ Set.Ico (-1 : ℝ) 0 := fun h ↦ not_lt.mpr (Set.mem_Ioi.mp hy).le h.2
    simp only [indicatorKernel_apply, hx', hy', ↓reduceIte, Set.mem_Ioc, Set.mem_Ioi.mp hx,
      Set.mem_Ioi.mp hy, true_and]
    split_ifs <;> linarith
  · intro x hx
    simp only [indicatorKernel_apply]; split_ifs with h1 h2
    · norm_num
    · exact absurd h2.2 (not_lt.mpr hx.le)
    · norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp [indicatorKernel_apply, Set.mem_Ioc, hx.1, hx.2.le]
  · rw [kernelAntideriv_indicatorKernel_of_nonneg le_rfl]; norm_num
  · have hdom : IntegrableOn (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
        (Set.Ioi 0) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))).integrableOn
    have hintK : Integrable indicatorKernel volume :=
      integrable_of_odd_integrableOn_Ioi indicatorKernel_neg hint_pos
    refine hdom.mono' ((continuous_const.add continuous_id).mul
      (continuous_kernelAntideriv_of_integrable hintK)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs, kernelAntideriv_indicatorKernel_of_nonneg hx0.le]
    by_cases hx1 : x ≤ 1
    · have hmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      simp only [hx1, ↓reduceIte, Set.indicator_of_mem hmem]
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp [hx1]

/-! ### `r:K`(iii): Algebraic power-law kernel and sharp `3 < k` threshold -/

/-- The algebraic power-law chemotaxis kernel
`K_k(x) = -(sign(x) / 2) (1 + |x| / (k - 1))^{-k}` (`r:K`(iii)). -/
noncomputable def algebraicKernel (k x : ℝ) : ℝ :=
  if 0 < x then -(1 / 2) * (1 + x / (k - 1)) ^ (-k)
  else if x < 0 then (1 / 2) * (1 + (-x) / (k - 1)) ^ (-k) else 0

lemma algebraicKernel_def (k : ℝ) :
    algebraicKernel k = fun x : ℝ ↦
      if 0 < x then -(1 / 2) * (1 + x / (k - 1)) ^ (-k)
      else if x < 0 then (1 / 2) * (1 + (-x) / (k - 1)) ^ (-k) else 0 := rfl

lemma algebraicKernel_apply (k x : ℝ) :
    algebraicKernel k x =
      if 0 < x then -(1 / 2) * (1 + x / (k - 1)) ^ (-k)
      else if x < 0 then (1 / 2) * (1 + (-x) / (k - 1)) ^ (-k) else 0 := rfl

@[simp]
lemma algebraicKernel_zero (k : ℝ) : algebraicKernel k 0 = 0 := by
  simp [algebraicKernel_apply]

@[simp]
lemma algebraicKernel_neg (k x : ℝ) : algebraicKernel k (-x) = -algebraicKernel k x := by
  simp only [algebraicKernel_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp
  · simp [hx, neg_lt_zero.mpr hx, not_lt.mpr hx.le]

private lemma hasDerivAt_algebraicAntideriv {k x : ℝ} (hk : 1 < k) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2) * (1 + t / (k - 1)) ^ (1 - k))
      (-(1 / 2) * (1 + x / (k - 1)) ^ (-k)) x := by
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hpos : 0 < 1 + x / (k - 1) := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / (k - 1)) (1 / (k - 1)) x := by
    simpa using ((hasDerivAt_id' x).div_const (k - 1)).const_add 1
  convert (hlin.rpow_const (p := 1 - k) (Or.inl hpos.ne')).const_mul (1 / 2 : ℝ) using 1
  rw [show 1 - k - 1 = -k by ring]
  field_simp [hk1.ne']; ring

private lemma tendsto_algebraicAntideriv_atTop {k : ℝ} (hk : 1 < k) :
    Filter.Tendsto (fun t : ℝ ↦ (1 / 2) * (1 + t / (k - 1)) ^ (1 - k)) Filter.atTop (nhds 0) := by
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hbase : Filter.Tendsto (fun t : ℝ ↦ 1 + t / (k - 1)) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left Filter.atTop 1 (tendsto_id.atTop_div_const hk1)
  have hrpow : Filter.Tendsto (fun t : ℝ ↦ (1 + t / (k - 1)) ^ (1 - k)) Filter.atTop (nhds 0) := by
    rw [show (1 - k : ℝ) = -(k - 1) by ring]
    exact (tendsto_rpow_neg_atTop hk1).comp hbase
  simpa using hrpow.const_mul (1 / 2 : ℝ)

private lemma integrableOn_algebraicKernel_Ioi {k : ℝ} (hk : 1 < k) :
    IntegrableOn (algebraicKernel k) (Set.Ioi 0) volume := by
  have hg' : IntegrableOn (fun t : ℝ ↦ -(1 / 2) * (1 + t / (k - 1)) ^ (-k)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonpos' (fun t ht ↦ hasDerivAt_algebraicAntideriv hk ht)
      (fun t ht ↦ by
        have hk1 : 0 < k - 1 := sub_pos.mpr hk
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hpos : 0 ≤ (1 + t / (k - 1)) ^ (-k) := Real.rpow_nonneg (by positivity) (-k)
        linarith)
      (tendsto_algebraicAntideriv_atTop hk)
  exact hg'.congr_fun (fun t ht ↦ by simp [algebraicKernel_apply, Set.mem_Ioi.mp ht])
    measurableSet_Ioi

private lemma integrable_algebraicKernel {k : ℝ} (hk : 1 < k) :
    Integrable (algebraicKernel k) volume :=
  integrable_of_odd_integrableOn_Ioi (algebraicKernel_neg k) (integrableOn_algebraicKernel_Ioi hk)

private lemma kernelAntideriv_algebraicKernel {k : ℝ} (hk : 1 < k) (x : ℝ) :
    kernelAntideriv (algebraicKernel k) x = (1 / 2) * (1 + |x| / (k - 1)) ^ (1 - k) := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      kernelAntideriv (algebraicKernel k) u = (1 / 2) * (1 + u / (k - 1)) ^ (1 - k) := by
    intro u hu
    have hk1 : 0 < k - 1 := sub_pos.mpr hk
    have hcongr : ∫ t in Set.Ioi u, algebraicKernel k t =
        ∫ t in Set.Ioi u, -(1 / 2) * (1 + t / (k - 1)) ^ (-k) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        simp [algebraicKernel_apply, hu.trans_lt ht]
    have hint := integral_Ioi_of_hasDerivAt_of_nonpos'
      (fun t ht ↦ hasDerivAt_algebraicAntideriv hk (hu.trans ht))
      (fun t ht ↦ by
        have hpos : 0 ≤ (1 + t / (k - 1)) ^ (-k) :=
          Real.rpow_nonneg (by have := hu.trans_lt ht; positivity) (-k)
        linarith)
      (tendsto_algebraicAntideriv_atTop hk)
    rw [kernelAntideriv_def, hcongr, hint]; ring
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, hnonneg x hx]
  · rw [← kernelAntideriv_even_of_odd (integrable_algebraicKernel hk) (algebraicKernel_neg k) x,
      hnonneg (-x) (neg_nonneg.mpr hx), abs_of_nonpos hx]

private lemma integrableOn_one_add_div_rpow_Ioi {c p : ℝ} (hc : 0 < c) (hp : p < -1) :
    IntegrableOn (fun x : ℝ ↦ (1 + x / c) ^ p) (Set.Ioi 0) volume := by
  have hbase : IntegrableOn (fun u : ℝ ↦ (u + 1) ^ p) (Set.Ioi (c⁻¹ * 0)) volume := by
    rw [mul_zero]
    exact integrableOn_add_rpow_Ioi_of_lt hp (by norm_num)
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ (u + 1) ^ p) 0
    (inv_pos.mpr hc)).mpr hbase
  exact hcomp.congr_fun (fun x _ ↦ by rw [div_eq_inv_mul, add_comm]) measurableSet_Ioi

/-- For every `k > 3`, the algebraic power-law kernel `algebraicKernel k` satisfies all standing
admissibility assumptions of arXiv:2102.06065 (`r:K`(iii)). -/
theorem isAdmissibleKernel_algebraicKernel {k : ℝ} (hk : 3 < k) :
    IsAdmissibleKernel (algebraicKernel k) := by
  have hk1 : 1 < k := by linarith
  have hk1_pos : 0 < k - 1 := sub_pos.mpr hk1
  refine isAdmissibleKernel_of_odd_Ioi (algebraicKernel_neg k) ?_ ?_ ?_
    (integrableOn_algebraicKernel_Ioi hk1) ?_ ?_
  · intro x hx y hy hxy
    simp only [algebraicKernel_apply, Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy, ↓reduceIte]
    have hxpos : 0 < 1 + x / (k - 1) := by have := Set.mem_Ioi.mp hx; positivity
    have hle : 1 + x / (k - 1) ≤ 1 + y / (k - 1) := by
      linarith [div_le_div_of_nonneg_right hxy hk1_pos.le]
    have hrpow : (1 + y / (k - 1)) ^ (-k) ≤ (1 + x / (k - 1)) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos hxpos hle (by linarith)
    linarith
  · intro x hx
    simp only [algebraicKernel_apply, hx, ↓reduceIte]
    have hpos : 0 ≤ (1 + x / (k - 1)) ^ (-k) := Real.rpow_nonneg (by positivity) (-k)
    linarith
  · have hcont_at : ContinuousAt (fun x : ℝ ↦ -(1 / 2) * (1 + x / (k - 1)) ^ (-k)) 0 := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inl (by norm_num)))
      exact continuousAt_const.add (continuousAt_id.div_const (k - 1))
    have hlim : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2) * (1 + x / (k - 1)) ^ (-k))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) := by
      simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [algebraicKernel_apply, Set.mem_Ioi.mp hx]
  · rw [kernelAntideriv_algebraicKernel hk1 0, abs_zero, zero_div, add_zero, Real.one_rpow, mul_one]
  · have hmaj : IntegrableOn (fun x : ℝ ↦ ((k - 1) / 2) * (1 + x / (k - 1)) ^ (2 - k))
        (Set.Ioi 0) volume :=
      (integrableOn_one_add_div_rpow_Ioi hk1_pos (by linarith)).const_mul ((k - 1) / 2)
    have hcontK := continuous_kernelAntideriv_of_integrable (integrable_algebraicKernel hk1)
    refine hmaj.mono' ((continuous_const.add continuous_id).mul hcontK).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hbase_pos : 0 < 1 + x / (k - 1) := by positivity
    rw [kernelAntideriv_algebraicKernel hk1 x, abs_of_pos hx0, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have h1x : 1 + x ≤ (k - 1) * (1 + x / (k - 1)) := by
      have : (k - 1) * (1 + x / (k - 1)) = k - 1 + x := by field_simp [hk1_pos.ne']
      linarith
    calc (1 + x) * ((1 / 2) * (1 + x / (k - 1)) ^ (1 - k))
        ≤ ((k - 1) * (1 + x / (k - 1))) * ((1 / 2) * (1 + x / (k - 1)) ^ (1 - k)) :=
          mul_le_mul_of_nonneg_right h1x (by positivity)
      _ = ((k - 1) / 2) * ((1 + x / (k - 1)) * (1 + x / (k - 1)) ^ (1 - k)) := by ring
      _ = ((k - 1) / 2) * (1 + x / (k - 1)) ^ (2 - k) := by
          rw [← Real.rpow_one_add' hbase_pos.le (by linarith)]; congr 2; ring

/-- Counterexample for `r:K`(iii) at `k = 3 > 2`: although `algebraicKernel 3` is integrable with
unit `L¹` norm and integrable tail antiderivative `K̄`, the weighted antiderivative
`(1 + |x|) K̄(x)` fails to be integrable on `ℝ`, so `algebraicKernel 3` is not admissible. -/
theorem errata_algebraicKernel_three_not_admissible :
    (2 : ℝ) < 3 ∧
      MeasureTheory.Integrable (algebraicKernel 3) MeasureTheory.volume ∧
      (∫ x, |algebraicKernel 3 x| = 1) ∧
      MeasureTheory.Integrable (kernelAntideriv (algebraicKernel 3)) MeasureTheory.volume ∧
      ¬ MeasureTheory.Integrable
        (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv (algebraicKernel 3) x)
        MeasureTheory.volume ∧
      ¬ IsAdmissibleKernel (algebraicKernel 3) := by
  have hk1 : (1 : ℝ) < 3 := by norm_num
  have hInt : Integrable (algebraicKernel 3) volume := integrable_algebraicKernel hk1
  have hNorm : ∫ x, |algebraicKernel 3 x| = 1 := by
    rw [integral_abs_of_odd_nonpos hInt (algebraicKernel_neg 3) (fun x hx ↦ by
      simp only [algebraicKernel_apply, hx, ↓reduceIte]
      have hpos : 0 ≤ (1 + x / (3 - 1)) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) (-3)
      linarith),
      kernelAntideriv_algebraicKernel hk1 0]
    norm_num
  have hAntiInt : Integrable (kernelAntideriv (algebraicKernel 3)) volume := by
    refine integrable_of_even_integrableOn_Ioi
      (kernelAntideriv_even_of_odd hInt (algebraicKernel_neg 3)) ?_
    have hc2 : (0 : ℝ) < 3 - 1 := by norm_num
    have hp2 : (1 : ℝ) - 3 < -1 := by norm_num
    have hpow : IntegrableOn (fun x : ℝ ↦ (1 / 2) * (1 + x / (3 - 1)) ^ ((1 : ℝ) - 3))
        (Set.Ioi 0) volume :=
      (integrableOn_one_add_div_rpow_Ioi hc2 hp2).const_mul (1 / 2)
    exact hpow.congr_fun (fun x hx ↦ by
      dsimp only
      rw [kernelAntideriv_algebraicKernel hk1 x, abs_of_pos hx]) measurableSet_Ioi
  have hNotWeight :
      ¬ Integrable (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv (algebraicKernel 3) x) volume := by
    intro hW
    have hOn : IntegrableOn (fun x : ℝ ↦ 2 * ((1 + |x|) * kernelAntideriv (algebraicKernel 3) x))
        (Set.Ioi (2 : ℝ)) volume := hW.integrableOn.const_mul 2
    have hInv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi (2 : ℝ)) volume := by
      refine hOn.mono' (ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi) ?_
      · refine (continuousAt_id.rpow_const (Or.inl ?_)).continuousWithinAt
        simp only [id_eq]; linarith [Set.mem_Ioi.mp hx]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx2 : 2 < x := Set.mem_Ioi.mp hx
        have hx0 : 0 < x := by linarith
        have hbase : 0 < 1 + x / 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 (-1)), Real.rpow_neg_one,
          kernelAntideriv_algebraicKernel hk1 x, abs_of_pos hx0,
          show (3 : ℝ) - 1 = 2 by norm_num, show (1 : ℝ) - 3 = -2 by norm_num,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase.le, Real.rpow_natCast]
        rw [inv_eq_one_div, div_le_iff₀ hx0]
        have hden : 0 < (1 + x / 2) ^ 2 := by positivity
        rw [show 2 * ((1 + x) * (1 / 2 * ((1 + x / 2) ^ 2)⁻¹)) * x =
          (x * (1 + x)) / (1 + x / 2) ^ 2 by ring, le_div_iff₀ hden]
        nlinarith
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -1) le_rfl hInv
  exact ⟨by norm_num, hInt, hNorm, hAntiInt, hNotWeight,
    fun hAdm ↦ hNotWeight hAdm.integrable_weight_antideriv⟩

/-! ### `r:K`(iv): Stretched-exponential kernel (`α ∈ (0, 1)`) -/

/-- The stretched-exponential length scale `D_α = (∫_0^∞ e^{-x^α} dx)^{-α}` (`r:K`(iv)). -/
noncomputable def stretchedExpScale (α : ℝ) : ℝ :=
  (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α))) ^ (-α)

lemma stretchedExpScale_def (α : ℝ) :
    stretchedExpScale α = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α))) ^ (-α) := rfl

/-- The stretched-exponential chemotaxis kernel
`K_α(x) = -(sign(x) / 2) exp(-|x|^α / D_α)` (`r:K`(iv)). -/
noncomputable def stretchedExpKernel (α x : ℝ) : ℝ :=
  if 0 < x then -(1 / 2) * Real.exp (-(x ^ α / stretchedExpScale α))
  else if x < 0 then (1 / 2) * Real.exp (-((-x) ^ α / stretchedExpScale α)) else 0

lemma stretchedExpKernel_def (α : ℝ) :
    stretchedExpKernel α = fun x : ℝ ↦
      if 0 < x then -(1 / 2) * Real.exp (-(x ^ α / stretchedExpScale α))
      else if x < 0 then (1 / 2) * Real.exp (-((-x) ^ α / stretchedExpScale α)) else 0 := rfl

lemma stretchedExpKernel_apply (α x : ℝ) :
    stretchedExpKernel α x =
      if 0 < x then -(1 / 2) * Real.exp (-(x ^ α / stretchedExpScale α))
      else if x < 0 then (1 / 2) * Real.exp (-((-x) ^ α / stretchedExpScale α)) else 0 := rfl

@[simp]
lemma stretchedExpKernel_zero (α : ℝ) : stretchedExpKernel α 0 = 0 := by
  simp [stretchedExpKernel_apply]

@[simp]
lemma stretchedExpKernel_neg (α x : ℝ) :
    stretchedExpKernel α (-x) = -stretchedExpKernel α x := by
  simp only [stretchedExpKernel_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp
  · simp [hx, neg_lt_zero.mpr hx, not_lt.mpr hx.le]

private lemma exp_neg_mul_rpow_le {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (p : ℕ) :
    ∃ C > 0, ∀ y : ℝ, 0 ≤ y → Real.exp (-(c * y ^ α)) ≤ C * (y + 1) ^ (-(p : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((p : ℝ) / α)
  have hpm : (p : ℝ) ≤ (m : ℝ) * α := by
    have := (div_lt_iff₀ hα).mp hm; linarith
  refine ⟨max ((2 : ℝ) ^ p) ((2 : ℝ) ^ p * (Nat.factorial m : ℝ) / c ^ m), by positivity, ?_⟩
  intro y hy
  set C : ℝ := max ((2 : ℝ) ^ p) ((2 : ℝ) ^ p * (Nat.factorial m : ℝ) / c ^ m)
  have hy1_pos : 0 < y + 1 := by linarith
  rw [Real.rpow_neg hy1_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_or_gt y 1 with hy1 | hy1
  · have hexp : Real.exp (-(c * y ^ α)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.rpow_nonneg hy α; nlinarith)
    have hpow : (y + 1) ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    calc Real.exp (-(c * y ^ α)) * (y + 1) ^ p
        ≤ 1 * (2 : ℝ) ^ p := mul_le_mul hexp hpow (by positivity) zero_le_one
      _ = (2 : ℝ) ^ p := one_mul _
      _ ≤ C := le_max_left _ _
  · have hy_pos : 0 < y := by linarith
    have hyα_pos : 0 < y ^ α := Real.rpow_pos_of_pos hy_pos α
    have hpow1 : (y + 1) ^ p ≤ (2 : ℝ) ^ p * y ^ p := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
    have hpow2 : y ^ p ≤ (y ^ α) ^ m := by
      rw [← Real.rpow_natCast y p, ← Real.rpow_natCast (y ^ α) m,
        ← Real.rpow_mul hy_pos.le α (m : ℝ), mul_comm α]
      exact Real.rpow_le_rpow_of_exponent_le hy1.le hpm
    have hfact : (c * y ^ α) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * y ^ α) :=
      Real.pow_div_factorial_le_exp (c * y ^ α) (by positivity) m
    have hfact_pos : 0 < (c * y ^ α) ^ m / (Nat.factorial m : ℝ) :=
      div_pos (pow_pos (mul_pos hc hyα_pos) m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    calc Real.exp (-(c * y ^ α)) * (y + 1) ^ p
        = (y + 1) ^ p / Real.exp (c * y ^ α) := by rw [Real.exp_neg, inv_mul_eq_div]
      _ ≤ ((2 : ℝ) ^ p * (y ^ α) ^ m) / ((c * y ^ α) ^ m / (Nat.factorial m : ℝ)) := by
          refine div_le_div₀ (by positivity) ?_ hfact_pos hfact
          exact hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = (2 : ℝ) ^ p * (Nat.factorial m : ℝ) / c ^ m := by
          rw [mul_pow]; field_simp [hc.ne', hyα_pos.ne']
      _ ≤ C := le_max_right _ _

private lemma integrableOn_exp_neg_mul_rpow_Ioi {α c x : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * y ^ α))) (Set.Ioi x) volume := by
  obtain ⟨C, _, hC⟩ := exp_neg_mul_rpow_le hα hc 2
  have hmaj : IntegrableOn (fun y : ℝ ↦ C * (y + 1) ^ (-2 : ℝ)) (Set.Ioi x) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)).const_mul C
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(c * y ^ α))) :=
    Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      (Real.continuous_rpow_const hα.le)))
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hC y (hx.trans (Set.mem_Ioi.mp hy).le)

private lemma integral_exp_neg_rpow_Ioi_pos {α : ℝ} (hα : 0 < α) :
    0 < ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(x ^ α))) (Set.Ioi 0) volume := by
    simpa only [one_mul] using integrableOn_exp_neg_mul_rpow_Ioi hα one_pos le_rfl
  have hsub : ∫ _ in Set.Ioc (0 : ℝ) 1, Real.exp (-1) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-(x ^ α)) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx ↦
        Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_one hx.1.le hx.2 hα.le))
  have hmono : ∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-(x ^ α)) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α)) :=
    setIntegral_mono_set hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul] at hsub
  exact (Real.exp_pos (-1)).trans_le (hsub.trans hmono)

/-- For every `α > 0`, the stretched-exponential scale `stretchedExpScale α` is strictly
positive. -/
lemma stretchedExpScale_pos {α : ℝ} (hα : 0 < α) : 0 < stretchedExpScale α := by
  rw [stretchedExpScale_def]
  exact Real.rpow_pos_of_pos (integral_exp_neg_rpow_Ioi_pos hα) (-α)

private lemma integral_Ioi_add_one_rpow_neg_four {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Set.Ioi x, (y + 1) ^ (-4 : ℝ) = (1 / 3) * (x + 1) ^ (-3 : ℝ) := by
  have hderiv : ∀ y ∈ Set.Ici x,
      HasDerivAt (fun t : ℝ ↦ -(1 / 3) * (t + 1) ^ (-3 : ℝ)) ((y + 1) ^ (-4 : ℝ)) y := by
    intro y hy
    have hy1 : 0 < y + 1 := by linarith [Set.mem_Ici.mp hy]
    convert (((hasDerivAt_id' y).add_const (1 : ℝ)).rpow_const (p := (-3 : ℝ))
      (Or.inl hy1.ne')).const_mul (-(1 / 3 : ℝ)) using 1
    rw [show (-3 : ℝ) - 1 = -4 by ring]; ring
  have htend : Filter.Tendsto (fun t : ℝ ↦ -(1 / 3) * (t + 1) ^ (-3 : ℝ)) Filter.atTop
      (nhds 0) := by
    have hrpow : Filter.Tendsto (fun t : ℝ ↦ (t + 1) ^ (-(3 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
        (tendsto_atTop_add_const_right Filter.atTop 1 tendsto_id)
    simpa using hrpow.const_mul (-(1 / 3 : ℝ))
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y hy ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hy]) (-4)) htend
  rw [hint]; ring

/-- For every `α ∈ (0, 1)`, the stretched-exponential kernel `stretchedExpKernel α` satisfies all
standing admissibility assumptions of arXiv:2102.06065 (`r:K`(iv)). -/
theorem isAdmissibleKernel_stretchedExpKernel {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAdmissibleKernel (stretchedExpKernel α) := by
  have hα0 : 0 < α := hα.1
  set I : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α))
  have hI : 0 < I := integral_exp_neg_rpow_Ioi_pos hα0
  have hD : 0 < stretchedExpScale α := stretchedExpScale_pos hα0
  have hint_pos : IntegrableOn (stretchedExpKernel α) (Set.Ioi 0) volume := by
    have hexp : IntegrableOn (fun y : ℝ ↦ -(1 / 2) * Real.exp (-((stretchedExpScale α)⁻¹ * y ^ α)))
        (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_mul_rpow_Ioi hα0 (inv_pos.mpr hD) le_rfl).const_mul (-(1 / 2))
    refine hexp.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    simp only [stretchedExpKernel_apply, Set.mem_Ioi.mp hy, ↓reduceIte, div_eq_inv_mul]
  refine isAdmissibleKernel_of_odd_Ioi (stretchedExpKernel_neg α) ?_ ?_ ?_ hint_pos ?_ ?_
  · intro x hx y hy hxy
    simp only [stretchedExpKernel_apply, Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy, ↓reduceIte]
    have hrpow : x ^ α ≤ y ^ α := Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hxy hα0.le
    have hdiv : x ^ α / stretchedExpScale α ≤ y ^ α / stretchedExpScale α :=
      div_le_div_of_nonneg_right hrpow hD.le
    linarith [Real.exp_le_exp.mpr (neg_le_neg hdiv)]
  · intro x hx
    simp only [stretchedExpKernel_apply, hx, ↓reduceIte]
    linarith [Real.exp_pos (-(x ^ α / stretchedExpScale α))]
  · have hc : Continuous (fun x : ℝ ↦ -(1 / 2) * Real.exp (-(x ^ α / stretchedExpScale α))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((Real.continuous_rpow_const hα0.le).div_const (stretchedExpScale α)).neg))
    have hlim : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2) * Real.exp (-(x ^ α / stretchedExpScale α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) := by
      have h0 : -(1 / 2 : ℝ) * Real.exp (-((0 : ℝ) ^ α / stretchedExpScale α)) = -(1 / 2) := by
        rw [Real.zero_rpow hα0.ne', zero_div, neg_zero, Real.exp_zero, mul_one]
      have hcont := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at hcont
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [stretchedExpKernel_apply, Set.mem_Ioi.mp hx]
  · have hscale :
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((I⁻¹ * t) ^ α / stretchedExpScale α)) = I := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hIinv_rpow : (I⁻¹) ^ α = stretchedExpScale α := by
        rw [Real.inv_rpow hI.le α, ← Real.rpow_neg hI.le α, stretchedExpScale_def]
      rw [Real.mul_rpow (inv_nonneg.mpr hI.le) (Set.mem_Ioi.mp ht).le, hIinv_rpow,
        mul_div_cancel_left₀ _ hD.ne']
    have hcomp := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ Real.exp (-(x ^ α / stretchedExpScale α))) 0 (inv_pos.mpr hI)
    rw [inv_inv, mul_zero, smul_eq_mul, hscale] at hcomp
    have hunit : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α / stretchedExpScale α)) = 1 :=
      mul_left_cancel₀ hI.ne' (by linarith)
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), stretchedExpKernel α x =
        ∫ x in Set.Ioi (0 : ℝ), -(1 / 2 : ℝ) * Real.exp (-(x ^ α / stretchedExpScale α)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [stretchedExpKernel_apply, Set.mem_Ioi.mp hx]
    rw [kernelAntideriv_def, hcongr, integral_const_mul, hunit]; ring
  · obtain ⟨C, _, hC⟩ := exp_neg_mul_rpow_le hα0 (inv_pos.mpr hD) 4
    have hIntK : Integrable (stretchedExpKernel α) volume :=
      integrable_of_odd_integrableOn_Ioi (stretchedExpKernel_neg α) hint_pos
    have hmaj : IntegrableOn (fun x : ℝ ↦ (C / 6) * (x + 1) ^ (-2 : ℝ)) (Set.Ioi 0) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num)).const_mul
        (C / 6)
    refine hmaj.mono' ((continuous_const.add continuous_id).mul
      (continuous_kernelAntideriv_of_integrable hIntK)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hx1 : 0 < x + 1 := by linarith
    have hanti_eq : kernelAntideriv (stretchedExpKernel α) x =
        (1 / 2) * ∫ y in Set.Ioi x, Real.exp (-((stretchedExpScale α)⁻¹ * y ^ α)) := by
      have hcongr : ∫ y in Set.Ioi x, stretchedExpKernel α y =
          ∫ y in Set.Ioi x, -(1 / 2 : ℝ) * Real.exp (-((stretchedExpScale α)⁻¹ * y ^ α)) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
          simp only [stretchedExpKernel_apply, hx0.trans hy, ↓reduceIte, div_eq_inv_mul]
      rw [kernelAntideriv_def, hcongr, integral_const_mul]; ring
    have htail_le : ∫ y in Set.Ioi x, Real.exp (-((stretchedExpScale α)⁻¹ * y ^ α)) ≤
        (C / 3) * (x + 1) ^ (-3 : ℝ) := by
      have hmono := setIntegral_mono_on
        (integrableOn_exp_neg_mul_rpow_Ioi hα0 (inv_pos.mpr hD) hx0.le)
        ((integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-4 : ℝ) < -1)
          (by linarith)).const_mul C)
        measurableSet_Ioi fun y hy ↦ hC y (hx0.trans hy).le
      rw [integral_const_mul, integral_Ioi_add_one_rpow_neg_four hx0.le] at hmono
      linarith
    have hanti_nonneg : 0 ≤ kernelAntideriv (stretchedExpKernel α) x := by
      rw [hanti_eq]
      exact mul_nonneg (by norm_num)
        (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hanti_nonneg), hanti_eq]
    calc (1 + x) * ((1 / 2) * ∫ y in Set.Ioi x, Real.exp (-((stretchedExpScale α)⁻¹ * y ^ α)))
        ≤ (x + 1) * ((1 / 2) * ((C / 3) * (x + 1) ^ (-3 : ℝ))) := by
          rw [add_comm 1 x]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail_le (by norm_num)) hx1.le
      _ = (C / 6) * ((x + 1) * (x + 1) ^ (-3 : ℝ)) := by ring
      _ = (C / 6) * (x + 1) ^ (-2 : ℝ) := by
          rw [← Real.rpow_one_add' hx1.le (by norm_num)]; congr 2; norm_num

end Papers.arxiv_2102_06065
