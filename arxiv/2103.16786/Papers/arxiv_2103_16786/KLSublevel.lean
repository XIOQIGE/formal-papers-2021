module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16786.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# KL Divergence Sublevel Intervals and Forward/Reverse Asymmetry

Formalization of the scalar Kullback-Leibler divergence sublevel analysis in Sections IV-A
and IV-B of Ma et al. (`arXiv:2103.16786v1`, `Robust_covert.tex`):

1. Monotonicity, boundary limits, unique roots
   $\bar{a}(\varepsilon) \le 1 \le \bar{b}(\varepsilon)$, and sublevel equivalence
   $\mathrm{klDivReal}\;\lambda_0\;\lambda_1 \le 2\varepsilon^2 \iff
   \bar{a}(\varepsilon) \le \lambda_1/\lambda_0 \le \bar{b}(\varepsilon)$
   (`Robust_covert.tex:825-832`).
2. Reverse-KL root symmetry $\bar{c} = \bar{a}$, $\bar{d} = \bar{b}$ (`Robust_covert.tex:960-977`),
   forward-ratio characterization $[\bar{b}(\varepsilon)^{-1}, \bar{a}(\varepsilon)^{-1}]$, strict
   interval nesting $\bar{b}^{-1} < \bar{a} < 1 < \bar{a}^{-1} < \bar{b}$, and strict asymmetry
   $D(\mathcal{CN}(0,\lambda_0) \| \mathcal{CN}(0,\lambda_1)) <
   D(\mathcal{CN}(0,\lambda_1) \| \mathcal{CN}(0,\lambda_0))$ for $\lambda_1 > \lambda_0 > 0$.

## Main declarations

- `klScalarFn`: auxiliary function $f(x) = \ln x + x^{-1} - 1$.
- `klLowerRoot`, `klUpperRoot`: unique roots $\bar{a}(\varepsilon) \in (0, 1]$ and
  $\bar{b}(\varepsilon) \in [1, \infty)$ of $f(x) = 2\varepsilon^2$.
- `klDivReal_le_iff_ratio_mem_Icc`, `klDivReal_willie_le_iff`: forward-KL ratio bounds.
- `klDivReal_rev_le_iff_same_roots`, `klDivReal_rev_le_iff_inv_roots`: reverse-KL root symmetry
  and forward-ratio characterization.
- `klDivReal_lt_rev_of_lt`, `klUpperRoot_inv_lt_klLowerRoot`: strict KL asymmetry in the
  $\lambda_1 > \lambda_0$ regime and strict interval nesting.

## Source correspondence

- `Robust_covert.tex`, Section IV-A (`Robust_covert.tex:823-832`).
- `Robust_covert.tex`, Section IV-B (`Robust_covert.tex:960-980`).
- `Robust_covert.tex`, Section V-B (`Robust_covert.tex:1237-1241`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III-B, Lemma 1, and Lemma 2.
-/

public section

namespace Papers.arxiv_2103_16786

open Filter Real Topology

section KLScalarFunction

/-- Scalar auxiliary function $f(x) = \ln x + x^{-1} - 1$ for $x > 0$ governing Gaussian KL
divergence sublevel sets (`Robust_covert.tex`, Section IV-A). -/
@[expose] noncomputable def klScalarFn (x : ℝ) : ℝ :=
  Real.log x + x⁻¹ - 1

/-- Definitional expansion of `klScalarFn`. -/
lemma klScalarFn_def (x : ℝ) :
    klScalarFn x = Real.log x + x⁻¹ - 1 :=
  rfl

/-- `klScalarFn x` equals `klDivReal 1 x`. -/
lemma klScalarFn_eq_klDivReal (x : ℝ) :
    klScalarFn x = klDivReal 1 x := by
  simp [klScalarFn_def, klDivReal_def]

/-- `klDivReal lam0 lam1` equals `klScalarFn (lam1 / lam0)`. -/
lemma klDivReal_eq_klScalarFn_div (lam0 lam1 : ℝ) :
    klDivReal lam0 lam1 = klScalarFn (lam1 / lam0) := by
  rw [klDivReal_def, klScalarFn_def, inv_div]

/-- `klScalarFn 1 = 0`. -/
@[simp]
lemma klScalarFn_one : klScalarFn 1 = 0 := by
  simp [klScalarFn_def]

/-- `klScalarFn` is strictly antitone on `(0, 1]`. -/
theorem strictAntiOn_klScalarFn : StrictAntiOn klScalarFn (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  rw [klScalarFn_def, klScalarFn_def]
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hu1 : 1 < y / x := (one_lt_div hx0).mpr hxy
  have hlog : Real.log (y / x) < y / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) hu1.ne'
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiv : y / x - 1 ≤ x⁻¹ - y⁻¹ := by
    have hnum : 0 < y - x := sub_pos.mpr hxy
    have hmul : y * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hy1 hnum.le
    have hpos : 0 < x * y := mul_pos hx0 hy0
    have h1 : y / x - 1 = (y * (y - x)) / (x * y) := by
      field_simp [hx0.ne', hy0.ne']
    have h2 : x⁻¹ - y⁻¹ = (1 * (y - x)) / (x * y) := by
      field_simp [hx0.ne', hy0.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hmul hpos.le
  linarith

/-- `klScalarFn` is strictly monotone on `[1, ∞)`. -/
theorem strictMonoOn_klScalarFn : StrictMonoOn klScalarFn (Set.Ici 1) := by
  intro x hx y hy hxy
  rw [klScalarFn_def, klScalarFn_def]
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hinv_pos : 0 < x / y := div_pos hx0 hy0
  have hinv_lt : x / y < 1 := (div_lt_one hy0).mpr hxy
  have hlog : Real.log (x / y) < x / y - 1 :=
    Real.log_lt_sub_one_of_pos hinv_pos hinv_lt.ne
  rw [Real.log_div hx0.ne' hy0.ne'] at hlog
  have hdiv : x⁻¹ - y⁻¹ ≤ 1 - x / y := by
    have hnum : 0 < y - x := sub_pos.mpr hxy
    have hmul : 1 * (y - x) ≤ x * (y - x) := mul_le_mul_of_nonneg_right hx1 hnum.le
    have hpos : 0 < x * y := mul_pos hx0 hy0
    have h1 : x⁻¹ - y⁻¹ = (1 * (y - x)) / (x * y) := by
      field_simp [hx0.ne', hy0.ne']
    have h2 : 1 - x / y = (x * (y - x)) / (x * y) := by
      field_simp [hx0.ne', hy0.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hmul hpos.le
  linarith

/-- `klScalarFn x ≥ 0` for all `x > 0`. -/
theorem klScalarFn_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ klScalarFn x := by
  rcases le_total x 1 with hx1 | hx1
  · rw [← klScalarFn_one]
    exact strictAntiOn_klScalarFn.antitoneOn ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  · rw [← klScalarFn_one]
    exact strictMonoOn_klScalarFn.monotoneOn le_rfl hx1 hx1

/-- `klScalarFn x > 0` whenever `x > 0` and `x ≠ 1`. -/
theorem klScalarFn_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : 0 < klScalarFn x := by
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · rw [← klScalarFn_one]
    exact strictAntiOn_klScalarFn ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · rw [← klScalarFn_one]
    exact strictMonoOn_klScalarFn le_rfl hgt.le hgt

/-- `klScalarFn` is continuous on `(0, ∞)`. -/
theorem continuousOn_klScalarFn : ContinuousOn klScalarFn (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx
  exact (hlog.add hinv).sub continuousOn_const

private lemma klScalarFn_ge_sq_inv_sqrt_sub_one {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ - 1) ^ 2 ≤ klScalarFn x := by
  set s : ℝ := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hlog_inv : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hlog_inv
  have hlog_x : 2 - 2 * s⁻¹ ≤ Real.log x := by
    rw [← hs_sq, Real.log_pow]
    push_cast
    linarith
  have hx_inv : x⁻¹ = (s⁻¹) ^ 2 := by
    rw [← hs_sq, inv_pow]
  rw [klScalarFn_def, hx_inv]
  nlinarith

/-- Right-hand limit $\lim_{x \to 0^+} f(x) = +\infty$. -/
theorem tendsto_klScalarFn_nhdsGT_zero :
    Tendsto klScalarFn (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro B
  set M : ℝ := max B 0 + 2
  have hM_pos : 0 < M := by positivity
  have hM_ge : B + 2 ≤ M := by
    have : B ≤ max B 0 := le_max_left B 0
    linarith [show M = max B 0 + 2 from rfl]
  set δ : ℝ := (M⁻¹) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (inv_pos.mpr hM_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x hx
  have hx0 : 0 < x := hx.1
  have hsqrt_lt : Real.sqrt x < M⁻¹ := by
    calc Real.sqrt x < Real.sqrt ((M⁻¹) ^ 2) := Real.sqrt_lt_sqrt hx0.le hx.2
      _ = M⁻¹ := Real.sqrt_sq (inv_pos.mpr hM_pos).le
  have hM_lt : M < (Real.sqrt x)⁻¹ :=
    (lt_inv_comm₀ (Real.sqrt_pos.mpr hx0) hM_pos).mp hsqrt_lt
  have h1 : B + 1 ≤ (Real.sqrt x)⁻¹ - 1 := by linarith
  set u : ℝ := (Real.sqrt x)⁻¹ - 1
  have hu : 1 ≤ u := by linarith [le_max_right B 0]
  have h2 : B + 1 ≤ u ^ 2 := by nlinarith
  linarith [klScalarFn_ge_sq_inv_sqrt_sub_one hx0]

/-- Limit at infinity $\lim_{x \to +\infty} f(x) = +\infty$. -/
theorem tendsto_klScalarFn_atTop :
    Tendsto klScalarFn atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [klScalarFn_def]
  linarith [inv_nonneg.mpr hx.le]

/-- Existence and uniqueness of the lower root $\bar{a} \in (0, 1]$ of $f(x) = 2\varepsilon^2$
for any $\varepsilon \ge 0$ (`Robust_covert.tex:825-828`). -/
theorem existsUnique_klScalarFn_eq_Ioc {ε : ℝ} (hε : 0 ≤ ε) :
    ∃! a : ℝ, a ∈ Set.Ioc 0 1 ∧ klScalarFn a = 2 * ε ^ 2 := by
  have _ := hε
  set C : ℝ := 2 * ε ^ 2
  have hC : 0 ≤ C := by positivity
  set s : ℝ := (Real.sqrt C + 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_lt_one : s < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.sqrt_nonneg C])
  set a₀ : ℝ := s ^ 2
  have ha₀_pos : 0 < a₀ := sq_pos_of_pos hs_pos
  have ha₀_le_one : a₀ ≤ 1 := by nlinarith
  have ha₀_gt : C < klScalarFn a₀ := by
    have hsqrt_a₀ : Real.sqrt a₀ = s := Real.sqrt_sq hs_pos.le
    have hsub : Real.sqrt C + 1 = (Real.sqrt a₀)⁻¹ - 1 := by
      rw [hsqrt_a₀, inv_inv]
      ring
    have hsq : C < (Real.sqrt C + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C]
    have hbound := klScalarFn_ge_sq_inv_sqrt_sub_one ha₀_pos
    rw [← hsub] at hbound
    linarith
  have hcont : ContinuousOn klScalarFn (Set.Icc a₀ 1) :=
    continuousOn_klScalarFn.mono fun x hx ↦ lt_of_lt_of_le ha₀_pos hx.1
  have hmem : C ∈ Set.Icc (klScalarFn 1) (klScalarFn a₀) := by
    rw [klScalarFn_one]
    exact ⟨hC, ha₀_gt.le⟩
  obtain ⟨a, ha_icc, hfa⟩ := intermediate_value_Icc' ha₀_le_one hcont hmem
  refine ⟨a, ⟨⟨lt_of_lt_of_le ha₀_pos ha_icc.1, ha_icc.2⟩, hfa⟩, ?_⟩
  rintro a' ⟨ha'_ioc, hfa'⟩
  exact strictAntiOn_klScalarFn.injOn ha'_ioc ⟨lt_of_lt_of_le ha₀_pos ha_icc.1, ha_icc.2⟩
    (hfa'.trans hfa.symm)

/-- Existence and uniqueness of the upper root $\bar{b} \in [1, \infty)$ of $f(x) = 2\varepsilon^2$
for any $\varepsilon \ge 0$ (`Robust_covert.tex:825-828`). -/
theorem existsUnique_klScalarFn_eq_Ici {ε : ℝ} (hε : 0 ≤ ε) :
    ∃! b : ℝ, b ∈ Set.Ici 1 ∧ klScalarFn b = 2 * ε ^ 2 := by
  have _ := hε
  set C : ℝ := 2 * ε ^ 2
  have hC : 0 ≤ C := by positivity
  set b₀ : ℝ := Real.exp (C + 1)
  have hb₀_ge_one : 1 ≤ b₀ := Real.one_le_exp (by linarith)
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le zero_lt_one hb₀_ge_one
  have hb₀_gt : C < klScalarFn b₀ := by
    rw [klScalarFn_def, Real.log_exp]
    linarith [inv_pos.mpr hb₀_pos]
  have hcont : ContinuousOn klScalarFn (Set.Icc 1 b₀) :=
    continuousOn_klScalarFn.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hmem : C ∈ Set.Icc (klScalarFn 1) (klScalarFn b₀) := by
    rw [klScalarFn_one]
    exact ⟨hC, hb₀_gt.le⟩
  obtain ⟨b, hb_icc, hfb⟩ := intermediate_value_Icc hb₀_ge_one hcont hmem
  refine ⟨b, ⟨hb_icc.1, hfb⟩, ?_⟩
  rintro b' ⟨hb'_ici, hfb'⟩
  exact strictMonoOn_klScalarFn.injOn hb'_ici hb_icc.1 (hfb'.trans hfb.symm)

/-- Lower root $\bar{a}(\varepsilon) \in (0, 1]$ of $\ln x + x^{-1} - 1 = 2\varepsilon^2$
(`Robust_covert.tex:825-828`). -/
noncomputable def klLowerRoot (ε : ℝ) : ℝ :=
  Classical.choose (existsUnique_klScalarFn_eq_Ioc (abs_nonneg ε))

/-- Upper root $\bar{b}(\varepsilon) \in [1, \infty)$ of $\ln x + x^{-1} - 1 = 2\varepsilon^2$
(`Robust_covert.tex:825-828`). -/
noncomputable def klUpperRoot (ε : ℝ) : ℝ :=
  Classical.choose (existsUnique_klScalarFn_eq_Ici (abs_nonneg ε))

private lemma klLowerRoot_spec (ε : ℝ) :
    klLowerRoot ε ∈ Set.Ioc 0 1 ∧ klScalarFn (klLowerRoot ε) = 2 * ε ^ 2 := by
  have h := (Classical.choose_spec (existsUnique_klScalarFn_eq_Ioc (abs_nonneg ε))).1
  simpa [klLowerRoot, sq_abs] using h

private lemma klUpperRoot_spec (ε : ℝ) :
    klUpperRoot ε ∈ Set.Ici 1 ∧ klScalarFn (klUpperRoot ε) = 2 * ε ^ 2 := by
  have h := (Classical.choose_spec (existsUnique_klScalarFn_eq_Ici (abs_nonneg ε))).1
  simpa [klUpperRoot, sq_abs] using h

/-- `0 < klLowerRoot ε` for any `ε`. -/
lemma klLowerRoot_pos (ε : ℝ) : 0 < klLowerRoot ε :=
  (klLowerRoot_spec ε).1.1

/-- `klLowerRoot ε ≤ 1` for any `ε`. -/
lemma klLowerRoot_le_one (ε : ℝ) : klLowerRoot ε ≤ 1 :=
  (klLowerRoot_spec ε).1.2

/-- `klScalarFn (klLowerRoot ε) = 2 * ε ^ 2`. -/
@[simp]
lemma klScalarFn_klLowerRoot (ε : ℝ) : klScalarFn (klLowerRoot ε) = 2 * ε ^ 2 :=
  (klLowerRoot_spec ε).2

/-- `1 ≤ klUpperRoot ε` for any `ε`. -/
lemma one_le_klUpperRoot (ε : ℝ) : 1 ≤ klUpperRoot ε :=
  (klUpperRoot_spec ε).1

/-- `0 < klUpperRoot ε` for any `ε`. -/
lemma klUpperRoot_pos (ε : ℝ) : 0 < klUpperRoot ε :=
  lt_of_lt_of_le zero_lt_one (one_le_klUpperRoot ε)

/-- `klScalarFn (klUpperRoot ε) = 2 * ε ^ 2`. -/
@[simp]
lemma klScalarFn_klUpperRoot (ε : ℝ) : klScalarFn (klUpperRoot ε) = 2 * ε ^ 2 :=
  (klUpperRoot_spec ε).2

/-- Uniqueness characterization of `klLowerRoot ε` on `(0, 1]`. -/
lemma eq_klLowerRoot_of_Ioc {ε a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hfa : klScalarFn a = 2 * ε ^ 2) :
    a = klLowerRoot ε :=
  strictAntiOn_klScalarFn.injOn ⟨ha0, ha1⟩ (klLowerRoot_spec ε).1
    (hfa.trans (klScalarFn_klLowerRoot ε).symm)

/-- Uniqueness characterization of `klUpperRoot ε` on `[1, ∞)`. -/
lemma eq_klUpperRoot_of_Ici {ε b : ℝ} (hb1 : 1 ≤ b)
    (hfb : klScalarFn b = 2 * ε ^ 2) :
    b = klUpperRoot ε :=
  strictMonoOn_klScalarFn.injOn hb1 (one_le_klUpperRoot ε)
    (hfb.trans (klScalarFn_klUpperRoot ε).symm)

/-- For $\varepsilon = 0$, $\bar{a}(0) = 1$. -/
@[simp]
lemma klLowerRoot_zero : klLowerRoot 0 = 1 :=
  (eq_klLowerRoot_of_Ioc zero_lt_one le_rfl (by simp)).symm

/-- For $\varepsilon = 0$, $\bar{b}(0) = 1$. -/
@[simp]
lemma klUpperRoot_zero : klUpperRoot 0 = 1 :=
  (eq_klUpperRoot_of_Ici le_rfl (by simp)).symm

/-- For $\varepsilon \ne 0$, $\bar{a}(\varepsilon) < 1$. -/
lemma klLowerRoot_lt_one {ε : ℝ} (hε : ε ≠ 0) : klLowerRoot ε < 1 := by
  refine lt_of_le_of_ne (klLowerRoot_le_one ε) fun h1 ↦ ?_
  have h0 := klScalarFn_klLowerRoot ε
  rw [h1, klScalarFn_one] at h0
  have hsq : ε ^ 2 = 0 := by linarith
  exact hε (sq_eq_zero_iff.mp hsq)

/-- For $\varepsilon \ne 0$, $1 < \bar{b}(\varepsilon)$. -/
lemma one_lt_klUpperRoot {ε : ℝ} (hε : ε ≠ 0) : 1 < klUpperRoot ε := by
  refine lt_of_le_of_ne (one_le_klUpperRoot ε) fun h1 ↦ ?_
  have h0 := klScalarFn_klUpperRoot ε
  rw [← h1, klScalarFn_one] at h0
  have hsq : ε ^ 2 = 0 := by linarith
  exact hε (sq_eq_zero_iff.mp hsq)

/-- Sublevel equivalence $f(x) \le 2\varepsilon^2 \iff \bar{a}(\varepsilon) \le x \le
\bar{b}(\varepsilon)$ for all $x > 0$ (`Robust_covert.tex:825-828`). -/
theorem klScalarFn_le_iff_mem_Icc (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    klScalarFn x ≤ 2 * ε ^ 2 ↔ klLowerRoot ε ≤ x ∧ x ≤ klUpperRoot ε := by
  constructor
  · intro hfx
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hgt : klScalarFn (klLowerRoot ε) < klScalarFn x :=
        strictAntiOn_klScalarFn ⟨hx, le_trans hlt.le (klLowerRoot_le_one ε)⟩
          (klLowerRoot_spec ε).1 hlt
      rw [klScalarFn_klLowerRoot] at hgt
      linarith
    · by_contra! hgt
      have hlt : klScalarFn (klUpperRoot ε) < klScalarFn x :=
        strictMonoOn_klScalarFn (one_le_klUpperRoot ε)
          (le_trans (one_le_klUpperRoot ε) hgt.le) hgt
      rw [klScalarFn_klUpperRoot] at hlt
      linarith
  · rintro ⟨ha, hb⟩
    rcases le_total x 1 with hx1 | hx1
    · rw [← klScalarFn_klLowerRoot ε]
      exact strictAntiOn_klScalarFn.antitoneOn (klLowerRoot_spec ε).1 ⟨hx, hx1⟩ ha
    · rw [← klScalarFn_klUpperRoot ε]
      exact strictMonoOn_klScalarFn.monotoneOn hx1 (one_le_klUpperRoot ε) hb

/-- Sublevel equivalence $\mathrm{klDivReal}\;1\;x \le 2\varepsilon^2 \iff
\bar{a}(\varepsilon) \le x \le \bar{b}(\varepsilon)$ for all $x > 0$
(`Robust_covert.tex:825-828`). -/
theorem klDivReal_one_le_iff (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    klDivReal 1 x ≤ 2 * ε ^ 2 ↔ klLowerRoot ε ≤ x ∧ x ≤ klUpperRoot ε := by
  rw [← klScalarFn_eq_klDivReal, klScalarFn_le_iff_mem_Icc ε hx]

/-- Sublevel interval characterization for Gaussian KL divergence (`Robust_covert.tex:825-828`):
for $\lambda_0, \lambda_1 > 0$, $\mathrm{klDivReal}\;\lambda_0\;\lambda_1 \le 2\varepsilon^2 \iff
\bar{a}(\varepsilon) \le \lambda_1/\lambda_0 \le \bar{b}(\varepsilon)$. -/
theorem klDivReal_le_iff_ratio_mem_Icc (ε : ℝ) {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    klDivReal lam0 lam1 ≤ 2 * ε ^ 2 ↔
      klLowerRoot ε ≤ lam1 / lam0 ∧ lam1 / lam0 ≤ klUpperRoot ε := by
  rw [klDivReal_eq_klScalarFn_div, klScalarFn_le_iff_mem_Icc ε (div_pos h1 h0)]

/-- Covertness ratio reformulation (`Robust_covert.tex:830-832`) for Willie's received variances:
when $\sigma_w^2 > 0$, $D(p_0 \| p_1) \le 2\varepsilon^2$ holds if and only if
$\bar{a}(\varepsilon) \le \lambda_1 / \lambda_0 \le \bar{b}(\varepsilon)$. -/
theorem klDivReal_willie_le_iff {N : ℕ} (hw wc0 wc1 wb : Fin N → ℂ) {σwSq : ℝ} (hσ : 0 < σwSq)
    (ε : ℝ) :
    klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) ≤ 2 * ε ^ 2 ↔
      klLowerRoot ε ≤ willieVarH1 hw wc1 wb σwSq / willieVarH0 hw wc0 σwSq ∧
        willieVarH1 hw wc1 wb σwSq / willieVarH0 hw wc0 σwSq ≤ klUpperRoot ε :=
  klDivReal_le_iff_ratio_mem_Icc ε (willieVarH0_pos hw wc0 hσ) (willieVarH1_pos hw wc1 wb hσ)

end KLScalarFunction

section ReverseKLComparison

/-- **Root symmetry (`Robust_covert.tex:973-977`)**: the reverse KL constraint
$D(p_1 \| p_0) = \ln(\lambda_0/\lambda_1) + \lambda_1/\lambda_0 - 1 \le 2\varepsilon^2$ is
equivalent to $\bar{c} \le \lambda_0 / \lambda_1 \le \bar{d}$ with the **exact same roots**
$\bar{c} = \bar{a}(\varepsilon)$ and $\bar{d} = \bar{b}(\varepsilon)$. -/
theorem klDivReal_rev_le_iff_same_roots (ε : ℝ) {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    klDivReal lam1 lam0 ≤ 2 * ε ^ 2 ↔
      klLowerRoot ε ≤ lam0 / lam1 ∧ lam0 / lam1 ≤ klUpperRoot ε :=
  klDivReal_le_iff_ratio_mem_Icc ε h1 h0

/-- Equivalent forward-ratio form of $D(p_1 \| p_0) \le 2\varepsilon^2$: for
$\lambda_0, \lambda_1 > 0$, $\mathrm{klDivReal}\;\lambda_1\;\lambda_0 \le 2\varepsilon^2 \iff
(\bar{b}(\varepsilon))^{-1} \le \lambda_1 / \lambda_0 \le (\bar{a}(\varepsilon))^{-1}$. -/
theorem klDivReal_rev_le_iff_inv_roots (ε : ℝ) {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    klDivReal lam1 lam0 ≤ 2 * ε ^ 2 ↔
      (klUpperRoot ε)⁻¹ ≤ lam1 / lam0 ∧ lam1 / lam0 ≤ (klLowerRoot ε)⁻¹ := by
  rw [klDivReal_rev_le_iff_same_roots ε h0 h1]
  have ha : 0 < klLowerRoot ε := klLowerRoot_pos ε
  have hb : 0 < klUpperRoot ε := klUpperRoot_pos ε
  have hr : 0 < lam1 / lam0 := div_pos h1 h0
  have hinv_eq : lam0 / lam1 = (lam1 / lam0)⁻¹ := (inv_div lam1 lam0).symm
  rw [hinv_eq]
  constructor
  · rintro ⟨hlow, hup⟩
    exact ⟨(inv_le_comm₀ hb hr).mpr hup, (le_inv_comm₀ hr ha).mpr hlow⟩
  · rintro ⟨hlow, hup⟩
    exact ⟨(le_inv_comm₀ hr ha).mp hup, (inv_le_comm₀ hb hr).mp hlow⟩

private lemma hasDerivAt_sub_inv_sub_two_log {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ t - t⁻¹ - 2 * Real.log t) (1 + s⁻¹ ^ 2 - 2 * s⁻¹) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 * s⁻¹) s :=
    (Real.hasDerivAt_log hs.ne').const_mul 2
  convert (h1.sub h2).sub h3 using 1
  rw [inv_pow]
  ring

private lemma strictMonoOn_sub_inv_sub_two_log :
    StrictMonoOn (fun t : ℝ ↦ t - t⁻¹ - 2 * Real.log t) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · have hcont_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    have hcont_log : ContinuousOn Real.log (Set.Ici 1) :=
      Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    exact (continuousOn_id.sub hcont_inv).sub (continuousOn_const.mul hcont_log)
  · intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [(hasDerivAt_sub_inv_sub_two_log hs0).deriv]
    have hne : 1 - s⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hs.ne').symm
    have hsq : 0 < (1 - s⁻¹) ^ 2 := sq_pos_of_ne_zero hne
    linarith [show (1 - s⁻¹) ^ 2 = 1 + s⁻¹ ^ 2 - 2 * s⁻¹ by ring]

/-- **Strict KL Asymmetry (`Robust_covert.tex:980`, `1237-1241`)**: whenever $\lambda_1 >
\lambda_0 > 0$,
$$D(\mathcal{CN}(0, \lambda_0) \| \mathcal{CN}(0, \lambda_1)) <
D(\mathcal{CN}(0, \lambda_1) \| \mathcal{CN}(0, \lambda_0)).$$
Consequently, $D(p_1 \| p_0) \le 2\varepsilon^2$ is strictly tighter than
$D(p_0 \| p_1) \le 2\varepsilon^2$ in the regime $\lambda_1 > \lambda_0$. -/
theorem klDivReal_lt_rev_of_lt {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    klDivReal lam0 lam1 < klDivReal lam1 lam0 := by
  set r : ℝ := lam1 / lam0
  have hr : 1 < r := (one_lt_div h0).mpr hlt
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hdiff :
      klDivReal lam1 lam0 - klDivReal lam0 lam1 = r - r⁻¹ - 2 * Real.log r := by
    rw [klDivReal_def, klDivReal_def, Real.log_div h0.ne' (lt_trans h0 hlt).ne',
      Real.log_div (lt_trans h0 hlt).ne' h0.ne', ← inv_div lam1 lam0]
    ring
  have hmono := strictMonoOn_sub_inv_sub_two_log le_rfl hr.le hr
  simp only [inv_one, sub_self, Real.log_one, mul_zero] at hmono
  linarith

/-- For every $x > 1$, $f(x) < f(x^{-1})$. -/
theorem klScalarFn_lt_klScalarFn_inv {x : ℝ} (hx : 1 < x) :
    klScalarFn x < klScalarFn x⁻¹ := by
  have h := klDivReal_lt_rev_of_lt zero_lt_one hx
  rwa [← klScalarFn_eq_klDivReal, klDivReal_eq_klScalarFn_div, one_div] at h

/-- **Strict Root-Interval Nesting (`Robust_covert.tex:980`)**: for every $\varepsilon \ne 0$,
$$(\bar{b}(\varepsilon))^{-1} < \bar{a}(\varepsilon) < 1 < (\bar{a}(\varepsilon))^{-1} <
\bar{b}(\varepsilon),$$
so in the $\lambda_1 \ge \lambda_0$ regime the reverse-KL variance-ratio interval
$[1, \bar{a}^{-1}]$ is a strict subinterval of $[1, \bar{b}]$ (whereas for $\lambda_1 \le
\lambda_0$, $[\bar{a}, 1] \subsetneq [\bar{b}^{-1}, 1]$). -/
theorem klUpperRoot_inv_lt_klLowerRoot {ε : ℝ} (hε : ε ≠ 0) :
    (klUpperRoot ε)⁻¹ < klLowerRoot ε ∧ (klLowerRoot ε)⁻¹ < klUpperRoot ε := by
  have hb1 : 1 < klUpperRoot ε := one_lt_klUpperRoot hε
  have hb0 : 0 < klUpperRoot ε := klUpperRoot_pos ε
  have ha0 : 0 < klLowerRoot ε := klLowerRoot_pos ε
  have ha1 : klLowerRoot ε < 1 := klLowerRoot_lt_one hε
  have h1 : (klUpperRoot ε)⁻¹ < klLowerRoot ε := by
    by_contra! hle
    have hgt := klScalarFn_lt_klScalarFn_inv hb1
    rw [klScalarFn_klUpperRoot] at hgt
    have hant := strictAntiOn_klScalarFn.antitoneOn (klLowerRoot_spec ε).1
      ⟨inv_pos.mpr hb0, (inv_le_one_of_one_le₀ hb1.le)⟩ hle
    rw [klScalarFn_klLowerRoot] at hant
    linarith
  have h2 : (klLowerRoot ε)⁻¹ < klUpperRoot ε := by
    have hinv_gt : 1 < (klLowerRoot ε)⁻¹ := (one_lt_inv₀ ha0).mpr ha1
    by_contra! hle
    have hlt := klScalarFn_lt_klScalarFn_inv hinv_gt
    rw [inv_inv, klScalarFn_klLowerRoot] at hlt
    have hmon := strictMonoOn_klScalarFn.monotoneOn (one_le_klUpperRoot ε) hinv_gt.le hle
    rw [klScalarFn_klUpperRoot] at hmon
    linarith
  exact ⟨h1, h2⟩

end ReverseKLComparison

end Papers.arxiv_2103_16786
