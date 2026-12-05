module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Aharonov, F. Colombo, I. Sabadini, T.
   Shushi, D. C. Struppa, J. Tollaksen, "A new method to generate superoscillating functions and
   supershifts", arXiv:2101.06416 (v1), https://arxiv.org/abs/2101.06416, DOI:
   https://doi.org/10.1098/rspa.2021.0020. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06416.PrototypicalMoments

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Prototypical and Entire-Frequency Superoscillation Convergence

Formalization of the entire-frequency superoscillation convergence theorem (`\label{YN}`),
prototypical Aharonov–Berry trigonometric and Fourier superoscillation limits (`\label{FNEXP}`),
and power-frequency and coefficient-tuning specializations (`Section 1(I)`, `Section 3(I)–(II)`)
of Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen,
*A new method to generate superoscillating functions and supershifts*
(`main.tex`, `arXiv:2101.06416v1`), proved under standard Lean
axioms.

## Main declarations

- **Entire-frequency superoscillation convergence (`\label{YN}`)**:
  - `Papers.«arxiv-2101.06416».tendstoUniformlyOn_mappedSuperoscillationSeq`,
    `Papers.«arxiv-2101.06416».tendsto_mappedSuperoscillationSeq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_mappedSuperoscillationSeq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_mappedSuperoscillationSeq`.
- **Prototypical Aharonov–Berry limits and non-vacuity witness (`\label{FNEXP}`)**:
  - `Papers.«arxiv-2101.06416».tendstoUniformlyOn_aharonovBerrySeq`,
    `Papers.«arxiv-2101.06416».tendsto_aharonovBerrySeq`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_aharonovBerryTrig`,
    `Papers.«arxiv-2101.06416».tendsto_aharonovBerryTrig`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_aharonovBerrySeq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_aharonovBerrySeq`,
    `Papers.«arxiv-2101.06416».aharonovBerrySeq_section1_witness`,
    `Papers.«arxiv-2101.06416».tendsto_one_add_mul_div_pow_exp`.
- **Power-frequency and coefficient-tuning specializations (`Section 1(I)`, `Section 3(I)`)**:
  - `Papers.«arxiv-2101.06416».tendstoUniformlyOn_mappedSuperoscillationSeq_pow`,
    `Papers.«arxiv-2101.06416».tendsto_mappedSuperoscillationSeq_pow`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_mappedPow`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_mappedPow`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_aharonovBerrySeq_pow_param`,
    `Papers.«arxiv-2101.06416».tendsto_aharonovBerrySeq_pow_param`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_aharonovBerrySeq_pow_param`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_aharonovBerrySeq_pow_param`.
-/

public section

namespace Papers.arxiv_2101_06416

/-! ### Entire-Frequency Superoscillation Convergence and Prototypical Limits -/

private noncomputable def entireExpKernel (g : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * g z * (x : ℂ))

private noncomputable def entireExpTaylorCoeff (g : ℂ → ℂ) (x : ℝ) (p : ℕ) : ℂ :=
  ((p.factorial : ℂ)⁻¹) * iteratedDeriv p (entireExpKernel g x) 0

private lemma differentiable_entireExpKernel {g : ℂ → ℂ} (hg : Differentiable ℂ g) (x : ℝ) :
    Differentiable ℂ (entireExpKernel g x) :=
  Complex.differentiable_exp.comp ((hg.const_mul Complex.I).mul_const (x : ℂ))

private lemma hasSum_entireExpTaylorCoeff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (x : ℝ)
    (z : ℂ) :
    HasSum (fun p : ℕ ↦ entireExpTaylorCoeff g x p * z ^ p) (entireExpKernel g x z) := by
  refine (Complex.hasSum_taylorSeries_of_entire (differentiable_entireExpKernel hg x) 0 z).congr_fun
    fun p ↦ ?_
  simp only [entireExpTaylorCoeff, sub_zero, smul_eq_mul]; ring

private lemma norm_entireExpTaylorCoeff_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {R B_g B_K : ℝ}
    (hR : 0 < R) (hBg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ B_g)
    {x : ℝ} (hx : |x| ≤ B_K) (p : ℕ) :
    ‖entireExpTaylorCoeff g x p‖ ≤ Real.exp (B_g * B_K) / R ^ p := by
  have hdiff : DiffContOnCl ℂ (entireExpKernel g x) (Metric.ball (0 : ℂ) R) :=
    (differentiable_entireExpKernel hg x).diffContOnCl
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖entireExpKernel g x z‖ ≤ Real.exp (B_g * B_K) := by
    intro z hz
    have hgz : ‖g z‖ ≤ B_g := hBg z (Metric.sphere_subset_closedBall hz)
    refine (Complex.norm_exp _).le.trans ((Real.exp_le_exp.mpr (Complex.re_le_norm _)).trans ?_)
    apply Real.exp_le_exp.mpr
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hgz hx (abs_nonneg x) ((norm_nonneg _).trans hgz)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le p hR hdiff hC
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [entireExpTaylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfac_pos.le)).trans_eq
    (by field_simp [hfac_pos.ne'])

private lemma mappedSuperoscillationSeq_sub_eq_tsum {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (n : ℕ) (a x : ℝ) :
    mappedSuperoscillationSeq g n a x - entireExpKernel g x (a : ℂ) =
      ∑' p : ℕ, entireExpTaylorCoeff g x p *
        (((∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p : ℝ) : ℂ) -
          (a : ℂ) ^ p) := by
  have hsum_fin := hasSum_sum (s := Finset.univ) fun j _ ↦
    (hasSum_entireExpTaylorCoeff hg x (equidistantBandFreq n j : ℂ)).mul_left
      (aharonovBerryCoeff n a j : ℂ)
  have hsum_mu : HasSum (fun p : ℕ ↦ entireExpTaylorCoeff g x p *
      ((∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p : ℝ) : ℂ))
      (mappedSuperoscillationSeq g n a x) := by
    rw [mappedSuperoscillationSeq_apply]
    refine hsum_fin.congr_fun fun p ↦ ?_
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← (hsum_mu.sub (hasSum_entireExpTaylorCoeff hg x (a : ℂ))).tsum_eq]
  exact tsum_congr fun p ↦ by ring

private lemma norm_mappedSuperoscillationSeq_sub_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {C B_g B_K : ℝ} (hC : C = Real.exp (B_g * B_K))
    (hBg : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * max 1 |a|), ‖g z‖ ≤ B_g)
    {x : ℝ} (hx : |x| ≤ B_K) (P : ℕ) :
    ‖mappedSuperoscillationSeq g n a x - entireExpKernel g x (a : ℂ)‖ ≤
      C * ∑ p ∈ Finset.range P,
          |(∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p) - a ^ p| +
        4 * C * (1 / 2 : ℝ) ^ P := by
  set M : ℝ := max 1 |a|
  have hM1 : (1 : ℝ) ≤ M := le_max_left 1 |a|
  set R : ℝ := 2 * M
  have hR_pos : (0 : ℝ) < R := by linarith
  have hC_pos : 0 < C := hC ▸ Real.exp_pos _
  let μ : ℕ → ℝ := fun p ↦
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p
  have hcoeff : ∀ p : ℕ, ‖entireExpTaylorCoeff g x p‖ ≤ C / R ^ p :=
    fun p ↦ hC ▸ norm_entireExpTaylorCoeff_le hg hR_pos hBg hx p
  have hMR : M / R = (1 : ℝ) / 2 := by dsimp [R]; field_simp [(by linarith : M ≠ 0)]
  have hterm_bound : ∀ p : ℕ,
      ‖entireExpTaylorCoeff g x p * ((μ p : ℂ) - (a : ℂ) ^ p)‖ ≤ 2 * C * (1 / 2 : ℝ) ^ p := by
    intro p
    have hdiff_le : ‖(μ p : ℂ) - (a : ℂ) ^ p‖ ≤ 2 * M ^ p := by
      calc
        ‖(μ p : ℂ) - (a : ℂ) ^ p‖ ≤ ‖(μ p : ℂ)‖ + ‖(a : ℂ) ^ p‖ := norm_sub_le _ _
        _ = |μ p| + |a| ^ p := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M ^ p + M ^ p := add_le_add (abs_sum_aharonovBerryCoeff_mul_pow_le hn a p)
            (pow_le_pow_left₀ (abs_nonneg a) (le_max_right 1 |a|) p)
        _ = 2 * M ^ p := by ring
    calc
      ‖entireExpTaylorCoeff g x p * ((μ p : ℂ) - (a : ℂ) ^ p)‖
        ≤ (C / R ^ p) * (2 * M ^ p) := by
          rw [norm_mul]
          exact mul_le_mul (hcoeff p) hdiff_le (norm_nonneg _) (by positivity)
      _ = 2 * C * (1 / 2 : ℝ) ^ p := by rw [← hMR, div_pow]; ring
  rw [mappedSuperoscillationSeq_sub_eq_tsum hg n a x]
  have hmaj_sum : Summable (fun p : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ p) :=
    summable_geometric_two.mul_left (2 * C)
  have hterm_sum : Summable (fun p : ℕ ↦ entireExpTaylorCoeff g x p * ((μ p : ℂ) - (a : ℂ) ^ p)) :=
    Summable.of_norm_bounded hmaj_sum hterm_bound
  rw [← hterm_sum.sum_add_tsum_nat_add P]
  have hhead_le :
      ‖∑ p ∈ Finset.range P, entireExpTaylorCoeff g x p * ((μ p : ℂ) - (a : ℂ) ^ p)‖ ≤
        C * ∑ p ∈ Finset.range P, |μ p - a ^ p| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hc_le : ‖entireExpTaylorCoeff g x p‖ ≤ C :=
      (hcoeff p).trans (div_le_self hC_pos.le (one_le_pow₀ (by linarith)))
    rw [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
  have hshift_maj : Summable (fun p : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ (p + P)) :=
    (summable_nat_add_iff P).mpr hmaj_sum
  have hshift_norm : Summable (fun p : ℕ ↦
      ‖entireExpTaylorCoeff g x (p + P) * ((μ (p + P) : ℂ) - (a : ℂ) ^ (p + P))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hterm_bound (p + P)) hshift_maj
  have htail_le :
      ‖∑' p : ℕ, entireExpTaylorCoeff g x (p + P) * ((μ (p + P) : ℂ) - (a : ℂ) ^ (p + P))‖ ≤
        4 * C * (1 / 2 : ℝ) ^ P := by
    calc
      ‖∑' p : ℕ, entireExpTaylorCoeff g x (p + P) * ((μ (p + P) : ℂ) - (a : ℂ) ^ (p + P))‖
        ≤ ∑' p : ℕ, 2 * C * (1 / 2 : ℝ) ^ (p + P) :=
          (norm_tsum_le_tsum_norm hshift_norm).trans
            (Summable.tsum_le_tsum (fun p ↦ hterm_bound (p + P)) hshift_norm hshift_maj)
      _ = (2 * C * (1 / 2 : ℝ) ^ P) * ∑' p : ℕ, (1 / 2 : ℝ) ^ p := by
          rw [← tsum_mul_left]; exact tsum_congr fun p ↦ by rw [pow_add]; ring
      _ = 4 * C * (1 / 2 : ℝ) ^ P := by rw [tsum_geometric_two]; ring
  exact (norm_add_le _ _).trans (add_le_add hhead_le htail_le)

/-- For every entire function $g : \mathbb{C} \to \mathbb{C}$, parameter $a \in \mathbb{R}$, and
compact set $K \subseteq \mathbb{R}$, the mapped superoscillation sequence
$Y_n(x, a) = \sum_{j=0}^n C_j(n, a) e^{i g(1 - 2j/n) x}$ converges uniformly on $K$ to
$x \mapsto e^{i g(a) x}$ as $n \to \infty$. -/
theorem tendstoUniformlyOn_mappedSuperoscillationSeq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ mappedSuperoscillationSeq g n a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * g (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  obtain ⟨B_g, hBg⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 * max 1 |a|)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
  obtain ⟨B_K0, hBK0⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  set B_K : ℝ := max 0 B_K0
  have hBK : ∀ x ∈ K, |x| ≤ B_K := fun x hx ↦
    (show |x| ≤ B_K0 by simpa [Real.norm_eq_abs] using hBK0 x hx).trans (le_max_right 0 B_K0)
  set C : ℝ := Real.exp (B_g * B_K)
  have hC_pos : 0 < C := Real.exp_pos _
  let μ : ℕ → ℕ → ℝ := fun n p ↦
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpow0 : Filter.Tendsto (fun P : ℕ ↦ 4 * C * (1 / 2 : ℝ) ^ P) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (4 * C)
  obtain ⟨P, hP⟩ := ((Metric.tendsto_nhds.mp hpow0) (ε / 2) (half_pos hε)).exists_forall_of_atTop
  have hP_lt : 4 * C * (1 / 2 : ℝ) ^ P < ε / 2 := by
    have h1 := hP P le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hfin_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ C * ∑ p ∈ Finset.range P, |μ n p - a ^ p|) Filter.atTop (nhds 0) := by
    have hsum0 : ∀ k : ℕ, Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range k, |μ n p - a ^ p|)
        Filter.atTop (nhds 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        have hk0 : Filter.Tendsto (fun n : ℕ ↦ |μ n k - a ^ k|) Filter.atTop (nhds 0) := by
          rw [← abs_zero, ← sub_self (a ^ k)]
          exact ((tendsto_sum_aharonovBerryCoeff_mul_pow a k).sub_const (a ^ k)).abs
        simpa only [add_zero] using ih.add hk0
    simpa only [mul_zero] using (hsum0 P).const_mul C
  filter_upwards [Filter.eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp hfin_tendsto) (ε / 2) (half_pos hε)] with n hn hfin x hx
  rw [dist_comm, dist_eq_norm]
  have hfin_lt : C * ∑ p ∈ Finset.range P, |μ n p - a ^ p| < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hfin
  exact (norm_mappedSuperoscillationSeq_sub_le hg hn a rfl hBg (hBK x hx) P).trans_lt
    ((add_lt_add hfin_lt hP_lt).trans_eq (add_halves ε))

/-- Pointwise convergence $\lim_{n \to \infty} Y_n(x, a) = e^{i g(a) x}$ for every entire function
$g : \mathbb{C} \to \mathbb{C}$ and $a, x \in \mathbb{R}$. -/
theorem tendsto_mappedSuperoscillationSeq {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ mappedSuperoscillationSeq g n a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * g (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_mappedSuperoscillationSeq hg a (isCompact_singleton (x := x))).tendsto_at
    (Set.mem_singleton x)

/-- For an entire function $g : \mathbb{C} \to \mathbb{C}$ restricting to $g_{\mathbb{R}} :
\mathbb{R} \to \mathbb{R}$ with $|g_{\mathbb{R}}(t)| \le 1$ on $[-1, 1]$ and
$|g_{\mathbb{R}}(a)| > 1$, the mapped sequence
$Y_n(x, a) = \sum_{j=0}^n C_j(n, a) e^{i g_{\mathbb{R}}(1 - 2j/n) x}$ is superoscillating on every
compact set $K \subseteq \mathbb{R}$ (`\label{YN}`). -/
theorem isSuperoscillatingOn_mappedSuperoscillationSeq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {gR : ℝ → ℝ} (hgR : ∀ t : ℝ, g (t : ℂ) = (gR t : ℂ))
    (hband : ∀ t ∈ Set.Icc (-1) 1, |gR t| ≤ 1) {a : ℝ} (ha : 1 < |gR a|)
    {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      (fun n j ↦ gR (equidistantBandFreq n j)) gR a K := by
  rw [isSuperoscillatingOn_iff]
  have hgR_cont : Continuous gR := by
    have hfun : gR = fun t : ℝ ↦ Complex.re (g (t : ℂ)) :=
      funext fun t ↦ by rw [hgR t, Complex.ofReal_re]
    rw [hfun]
    exact Complex.continuous_re.comp (hg.continuous.comp Complex.continuous_ofReal)
  refine ⟨fun n j ↦ hband _ (equidistantBandFreq_mem_Icc n j), hK, hgR_cont, ha, ?_⟩
  have hgen : genFourierSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
        (fun n j ↦ gR (equidistantBandFreq n j)) =
      fun n x ↦ mappedSuperoscillationSeq g n a x := by
    ext n x
    simp only [genFourierSeq_apply, fourierSum_apply, mappedSuperoscillationSeq_apply, ← hgR]
  have hlim : (fun x : ℝ ↦ Complex.exp (Complex.I * (gR a : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * g (a : ℂ) * (x : ℂ)) := by
    ext x; rw [hgR a]
  rw [hgen, hlim]
  exact tendstoUniformlyOn_mappedSuperoscillationSeq hg a hK

/-- For an entire function $g : \mathbb{C} \to \mathbb{C}$ restricting to $g_{\mathbb{R}} :
\mathbb{R} \to \mathbb{R}$ with $|g_{\mathbb{R}}(t)| \le 1$ on $[-1, 1]$ and
$|g_{\mathbb{R}}(a)| > 1$, the mapped sequence
$Y_n(x, a) = \sum_{j=0}^n C_j(n, a) e^{i g_{\mathbb{R}}(1 - 2j/n) x}$ is a superoscillating
sequence (`\label{YN}`). -/
theorem isSuperoscillatingSeq_mappedSuperoscillationSeq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {gR : ℝ → ℝ} (hgR : ∀ t : ℝ, g (t : ℂ) = (gR t : ℂ))
    (hband : ∀ t ∈ Set.Icc (-1) 1, |gR t| ≤ 1) {a : ℝ} (ha : 1 < |gR a|) :
    IsSuperoscillatingSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      (fun n j ↦ gR (equidistantBandFreq n j)) gR a :=
  (isSuperoscillatingOn_mappedSuperoscillationSeq hg hgR hband ha
    (K := Set.Icc (-1) 1) isCompact_Icc).isSuperoscillatingSeq_of_interior_nonempty
    (by rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩)

/-- On every compact set $K \subseteq \mathbb{R}$, the prototypical Aharonov–Berry sequence
$F_n(x, a) = \sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)x}$ converges uniformly to $x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_aharonovBerrySeq (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ aharonovBerrySeq n a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  simpa using tendstoUniformlyOn_mappedSuperoscillationSeq differentiable_id a hK

/-- Pointwise convergence $\lim_{n \to \infty} \sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)x} = e^{iax}$
for all $a, x \in \mathbb{R}$. -/
theorem tendsto_aharonovBerrySeq (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ aharonovBerrySeq n a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_aharonovBerrySeq a (isCompact_singleton (x := x))).tendsto_at
    (Set.mem_singleton x)

/-- On every compact set $K \subseteq \mathbb{R}$, the trigonometric sequence
$(\cos(x/n) + i a \sin(x/n))^n$ converges uniformly to $x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_aharonovBerryTrig (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ aharonovBerryTrig n a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  refine (tendstoUniformlyOn_aharonovBerrySeq a hK).congr ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn x _
  exact (aharonovBerryTrig_eq_aharonovBerrySeq hn a x).symm

/-- Pointwise convergence $\lim_{n \to \infty} (\cos(x/n) + i a \sin(x/n))^n = e^{iax}$ for all
$a, x \in \mathbb{R}$. -/
theorem tendsto_aharonovBerryTrig (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ aharonovBerryTrig n a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_aharonovBerryTrig a (isCompact_singleton (x := x))).tendsto_at
    (Set.mem_singleton x)

/-- For $|a| > 1$ and any compact set $K \subseteq \mathbb{R}$, the prototypical Aharonov–Berry
sequence is superoscillating on $K$. -/
theorem isSuperoscillatingOn_aharonovBerrySeq {a : ℝ} (ha : 1 < |a|) {K : Set ℝ}
    (hK : IsCompact K) :
    IsSuperoscillatingOn (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      equidistantBandFreq id a K := by
  rw [isSuperoscillatingOn_iff]
  refine ⟨abs_equidistantBandFreq_le_one, hK, continuous_id, ha, ?_⟩
  have hgen : genFourierSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ)) equidistantBandFreq =
      fun n x ↦ aharonovBerrySeq n a x := by
    ext n x
    simp only [genFourierSeq_apply, fourierSum_apply, aharonovBerrySeq_apply]
  rw [hgen]
  exact tendstoUniformlyOn_aharonovBerrySeq a hK

/-- For $|a| > 1$, the prototypical Aharonov–Berry sequence is a superoscillating sequence. -/
theorem isSuperoscillatingSeq_aharonovBerrySeq {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      equidistantBandFreq id a :=
  (isSuperoscillatingOn_aharonovBerrySeq ha
    (K := Set.Icc (-1) 1) isCompact_Icc).isSuperoscillatingSeq_of_interior_nonempty
    (by rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩)

/-- Concrete Section 1 non-vacuity witness instantiating the prototypical superoscillation
theorem at $a = 2$. -/
theorem aharonovBerrySeq_section1_witness :
    (1 : ℝ) < |(2 : ℝ)| ∧
      IsSuperoscillatingSeq (fun n j ↦ (aharonovBerryCoeff n 2 j : ℂ))
        equidistantBandFreq id 2 := by
  have ha : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  exact ⟨ha, isSuperoscillatingSeq_mappedSuperoscillationSeq differentiable_id
    (fun _ ↦ rfl) (fun _ ht ↦ abs_le.mpr ht) ha⟩

/-- Classical Euler exponential limit $\lim_{n \to \infty} (1 + iax/n)^n = e^{iax}$ underlying
the trigonometric superoscillation limit. -/
theorem tendsto_one_add_mul_div_pow_exp (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 + Complex.I * (a : ℂ) * (x : ℂ) / (n : ℂ)) ^ n)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  Complex.tendsto_one_add_div_pow_exp (Complex.I * (a : ℂ) * (x : ℂ))

/-- For every fixed exponent $m \in \mathbb{N}$, $a \in \mathbb{R}$, and compact set
$K \subseteq \mathbb{R}$, the power-frequency sequence
$\sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)^m x}$ converges uniformly on $K$ to
$x \mapsto e^{i a^m x}$. -/
theorem tendstoUniformlyOn_mappedSuperoscillationSeq_pow (m : ℕ) (a : ℝ) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ mappedSuperoscillationSeq (fun z : ℂ ↦ z ^ m) n a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ))) Filter.atTop K :=
  tendstoUniformlyOn_mappedSuperoscillationSeq (differentiable_id.pow m) a hK

/-- Pointwise convergence $\lim_{n \to \infty} \sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)^m x} =
e^{i a^m x}$ for every fixed $m \in \mathbb{N}$ and $a, x \in \mathbb{R}$. -/
theorem tendsto_mappedSuperoscillationSeq_pow (m : ℕ) (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ mappedSuperoscillationSeq (fun z : ℂ ↦ z ^ m) n a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ)))) :=
  tendsto_mappedSuperoscillationSeq (differentiable_id.pow m) a x

/-- For $m \ge 1$, $|a| > 1$, and any compact set $K \subseteq \mathbb{R}$, the power-frequency
sequence $\sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)^m x}$ is superoscillating on $K$ with target
frequency $a^m$. -/
theorem isSuperoscillatingOn_mappedPow {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 1 < |a|)
    {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      (fun n j ↦ equidistantBandFreq n j ^ m) (fun t : ℝ ↦ t ^ m) a K := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  rw [isSuperoscillatingOn_iff]
  refine ⟨?_, hK, continuous_pow m, ?_, ?_⟩
  · intro n j; rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_equidistantBandFreq_le_one n j)
  · rw [abs_pow]; exact one_lt_pow₀ ha hm0
  · have hfun : genFourierSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
        (fun n j ↦ equidistantBandFreq n j ^ m) =
        fun n x ↦ mappedSuperoscillationSeq (fun z : ℂ ↦ z ^ m) n a x := by
      ext n x
      simp only [genFourierSeq_apply, fourierSum_apply, mappedSuperoscillationSeq_apply,
        Complex.ofReal_pow]
    rw [hfun, Complex.ofReal_pow]
    exact tendstoUniformlyOn_mappedSuperoscillationSeq_pow m a hK

/-- For $m \ge 1$ and $|a| > 1$, the power-frequency sequence
$\sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)^m x}$ is a superoscillating sequence with target frequency
$a^m$. -/
theorem isSuperoscillatingSeq_mappedPow {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq (fun n j ↦ (aharonovBerryCoeff n a j : ℂ))
      (fun n j ↦ equidistantBandFreq n j ^ m) (fun t : ℝ ↦ t ^ m) a :=
  (isSuperoscillatingOn_mappedPow hm ha
    (K := Set.Icc (-1) 1) isCompact_Icc).isSuperoscillatingSeq_of_interior_nonempty
    (by rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩)

/-- Coefficient-tuning counterpart: keeping equidistant frequencies $1 - 2j/n$ and tuning the
binomial coefficients to $\tilde C_j(n, a) = C_j(n, a^m)$ converges uniformly on every compact
set $K \subseteq \mathbb{R}$ to the same limit $x \mapsto e^{i a^m x}$. -/
theorem tendstoUniformlyOn_aharonovBerrySeq_pow_param (m : ℕ) (a : ℝ) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ aharonovBerrySeq n (a ^ m) x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ))) Filter.atTop K := by
  simpa [Complex.ofReal_pow] using tendstoUniformlyOn_aharonovBerrySeq (a ^ m) hK

/-- Pointwise coefficient-tuning limit
$\lim_{n \to \infty} \sum_{j=0}^n C_j(n, a^m) e^{i(1 - 2j/n)x} = e^{i a^m x}$. -/
theorem tendsto_aharonovBerrySeq_pow_param (m : ℕ) (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ aharonovBerrySeq n (a ^ m) x)
      Filter.atTop (nhds (Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ)))) := by
  simpa [Complex.ofReal_pow] using tendsto_aharonovBerrySeq (a ^ m) x

/-- For $m \ge 1$, $|a| > 1$, and any compact set $K \subseteq \mathbb{R}$, the coefficient-tuned
sequence $\sum_{j=0}^n C_j(n, a^m) e^{i(1 - 2j/n)x}$ is superoscillating on $K$ with target
frequency $a^m$. -/
theorem isSuperoscillatingOn_aharonovBerrySeq_pow_param {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn (fun n j ↦ (aharonovBerryCoeff n (a ^ m) j : ℂ))
      equidistantBandFreq id (a ^ m) K :=
  isSuperoscillatingOn_aharonovBerrySeq
    (by rw [abs_pow]; exact one_lt_pow₀ ha (Nat.one_le_iff_ne_zero.mp hm)) hK

/-- For $m \ge 1$ and $|a| > 1$, the coefficient-tuned sequence
$\sum_{j=0}^n C_j(n, a^m) e^{i(1 - 2j/n)x}$ is a superoscillating sequence with target frequency
$a^m$. -/
theorem isSuperoscillatingSeq_aharonovBerrySeq_pow_param {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : 1 < |a|) :
    IsSuperoscillatingSeq (fun n j ↦ (aharonovBerryCoeff n (a ^ m) j : ℂ))
      equidistantBandFreq id (a ^ m) :=
  isSuperoscillatingSeq_aharonovBerrySeq
    (by rw [abs_pow]; exact one_lt_pow₀ ha (Nat.one_le_iff_ne_zero.mp hm))

end Papers.arxiv_2101_06416
end
