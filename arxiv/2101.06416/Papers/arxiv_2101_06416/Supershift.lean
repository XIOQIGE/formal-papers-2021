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

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Supershifts and Entire Lagrange Supershift Extrapolation

Formalization of Section 4 of Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa,
and J. Tollaksen, *A new method to generate superoscillating functions and supershifts*
(`main.tex`, `arXiv:2101.06416v1`), proved under standard Lean
axioms.

## Main declarations

- Supershift predicates, real-valued bridge, and superoscillation specialization:
  `AdmitsSupershiftAt.admitsSupershift`, `AdmitsUniformSupershiftAt.admitsSupershiftAt`,
  `AdmitsSupershiftAt.mono`, `AdmitsUniformSupershiftAt.mono`, `admitsSupershiftAt_ofReal`,
  `supershiftApprox_exp_eq_fourierSum`, `admitsSupershiftAt_exp_of_aharonovBerry`,
  `admitsSupershift_exp_of_aharonovBerry`, `admitsSupershift_exp`,
  `IsSuperoscillatingOn.admitsUniformSupershiftAt`, `IsSuperoscillatingOn.admitsSupershiftAt`.
- Entire supershift sums, Lagrange extrapolants, and chain-rule derivatives:
  `differentiable_iff_forall_real_differentiable_mul`, `lagrangeSupershiftFun_eq_sum_prod`,
  `lagrangeSupershiftFun_exp_I`, `hasDerivAt_comp_ofReal_mul`, `iteratedDeriv_comp_ofReal_mul`,
  `iteratedDeriv_entireSupershiftSum`, `iteratedDeriv_entireSupershiftSum_zero`.
- Existence, uniqueness, sharpness, convergence, and concrete witness:
  `deriv_entireSupershiftSum_zero_eq_iff_eq_cramerWeight`,
  `existsUnique_deriv_entireSupershiftSum_zero_eq`,
  `existsUnique_deriv_entireSupershiftSum_zero_eq_fin`, `iteratedDeriv_lagrangeSupershiftFun_zero`,
  `not_existsUnique_deriv_entireSupershiftSum_cos`, `tendstoUniformlyOn_lagrangeSupershiftFun`,
  `tendstoUniformlyOn_lagrangeSupershiftFun_of_eventually_injective`,
  `tendsto_lagrangeSupershiftFun`, `tendsto_lagrangeSupershiftFun_of_eventually_injective`,
  `existsUnique_and_admitsSupershift_entire`,
  `existsUnique_and_admitsSupershift_of_forall_real_differentiable`,
  `admitsUniformSupershiftAt_entire_mul`, `admitsSupershiftAt_entire_mul`,
  `admitsUniformSupershiftAt_entire_mul_on`, `admitsSupershiftAt_entire_mul_on`,
  `biExpEntire`, `biExpEntire_supershift_witness`.
-/

public section

namespace Papers.arxiv_2101_06416

/-! ### 1. Supershift Predicates, Real-Valued Bridge, and Superoscillation Specialization -/

/-- A supershift at a specific exterior parameter $a$ witnesses `AdmitsSupershift`. -/
theorem AdmitsSupershiftAt.admitsSupershift {I : Set ℝ} {φ : ℝ → ℝ → ℂ} {a x : ℝ}
    (h : AdmitsSupershiftAt I φ a x) :
    AdmitsSupershift I φ x := by
  rw [admitsSupershift_iff]; exact ⟨a, h⟩

/-- Compact-uniform supershift on $K$ implies pointwise supershift at every $x \in K$. -/
theorem AdmitsUniformSupershiftAt.admitsSupershiftAt {I : Set ℝ} {φ : ℝ → ℝ → ℂ} {a : ℝ}
    {K : Set ℝ} (hU : AdmitsUniformSupershiftAt I φ a K) {x : ℝ} (hx : x ∈ K) :
    AdmitsSupershiftAt I φ a x := by
  rw [admitsUniformSupershiftAt_iff] at hU
  rw [admitsSupershiftAt_iff]
  rcases hU with ⟨hI_ord, hI, hcont, _, haI, ha, lam, c, hlam, hunif⟩
  exact ⟨hI_ord, hI, hcont x hx, haI, ha, lam, c, hlam, hunif.tendsto_at hx⟩

/-- Pointwise supershift restricts from a larger interval $J$ to any subinterval $I \subseteq J$
containing $[-1, 1]$ and the exterior target parameter $a$. -/
theorem AdmitsSupershiftAt.mono {I J : Set ℝ} {φ : ℝ → ℝ → ℂ} {a x : ℝ}
    (hIJ : I ⊆ J) (hI_ord : Set.OrdConnected I) (hI : Set.Icc (-1) 1 ⊆ I) (haI : a ∈ I)
    (h : AdmitsSupershiftAt J φ a x) :
    AdmitsSupershiftAt I φ a x := by
  rw [admitsSupershiftAt_iff] at h ⊢
  rcases h with ⟨_, _, hcont, _, ha, lam, c, hlam, hlim⟩
  exact ⟨hI_ord, hI, hcont.mono hIJ, haI, ha, lam, c, hlam, hlim⟩

/-- Compact-uniform supershift on $K$ restricts from a larger interval $J$ to any subinterval
$I \subseteq J$ containing $[-1, 1]$ and the exterior target parameter $a$. -/
theorem AdmitsUniformSupershiftAt.mono {I J : Set ℝ} {φ : ℝ → ℝ → ℂ} {a : ℝ} {K : Set ℝ}
    (hIJ : I ⊆ J) (hI_ord : Set.OrdConnected I) (hI : Set.Icc (-1) 1 ⊆ I) (haI : a ∈ I)
    (h : AdmitsUniformSupershiftAt J φ a K) :
    AdmitsUniformSupershiftAt I φ a K := by
  rw [admitsUniformSupershiftAt_iff] at h ⊢
  rcases h with ⟨_, _, hcont, hK, _, ha, lam, c, hlam, hunif⟩
  exact ⟨hI_ord, hI, fun x hx ↦ (hcont x hx).mono hIJ, hK, haI, ha, lam, c, hlam, hunif⟩

/-- A real-valued kernel $\varphi_{\mathbb{R}} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
continuous on an interval $I \supseteq [-1, 1]$ admits a supershift at $a \in I$ ($|a| > 1$)
whenever band-limited linear combinations $\sum_{j=0}^n c_j(n)\varphi_{\mathbb{R}}(\lambda_{j,n},
x)$ converge to $\varphi_{\mathbb{R}}(a, x)$ as $n \to \infty$. -/
theorem admitsSupershiftAt_ofReal {I : Set ℝ} {φR : ℝ → ℝ → ℝ} {a x : ℝ}
    (hI_ord : Set.OrdConnected I) (hI : Set.Icc (-1) 1 ⊆ I)
    (hcont : ContinuousOn (fun lam : ℝ ↦ φR lam x) I) (haI : a ∈ I) (ha : 1 < |a|)
    (hlim : ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
      (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
        Filter.Tendsto (fun n : ℕ ↦ ∑ j : Fin (n + 1), c n j * (φR (lam n j) x : ℂ))
          Filter.atTop (nhds (φR a x : ℂ))) :
    AdmitsSupershiftAt I (fun lam y ↦ (φR lam y : ℂ)) a x := by
  rw [admitsSupershiftAt_iff]
  refine ⟨hI_ord, hI, Complex.continuous_ofReal.comp_continuousOn hcont, haI, ha, ?_⟩
  simpa only [supershiftApprox_apply] using hlim

/-- For the plane-wave kernel $\varphi(\lambda, x) = e^{i\lambda x}$, the supershift approximant
coincides with the generalized Fourier sum `fourierSum c lam x`. -/
theorem supershiftApprox_exp_eq_fourierSum {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → ℂ) (x : ℝ) :
    supershiftApprox (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) lam c x =
      fourierSum c lam x := by
  rw [supershiftApprox_apply, fourierSum_apply]

private lemma continuousOn_exp_planeWave (x : ℝ) (I : Set ℝ) :
    ContinuousOn (fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))) I :=
  (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn

private lemma hasSum_exp_I_mul_mul (lam x : ℝ) :
    HasSum
      (fun p : ℕ ↦ ((p.factorial : ℂ)⁻¹) * (x : ℂ) ^ p * (Complex.I * (lam : ℂ)) ^ p)
      (Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))) := by
  have h0 := NormedSpace.expSeries_div_hasSum_exp (Complex.I * (lam : ℂ) * (x : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at h0
  exact h0.congr_fun fun p ↦ by rw [div_eq_inv_mul, mul_pow]; ring

private lemma tendsto_aharonovBerrySeq_aux (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ aharonovBerrySeq n a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) := by
  let momI (n p : ℕ) : ℂ := ∑ j : Fin (n + 1),
    (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ p
  let term (n p : ℕ) : ℂ :=
    ((p.factorial : ℂ)⁻¹) * (x : ℂ) ^ p * (momI n p - (Complex.I * (a : ℂ)) ^ p)
  have hhasSum : ∀ n : ℕ, HasSum (term n)
      (aharonovBerrySeq n a x - Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) := fun n ↦ by
    have h1 := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
      (hasSum_exp_I_mul_mul (equidistantBandFreq n j) x).mul_left (aharonovBerryCoeff n a j : ℂ)
    rw [aharonovBerrySeq_apply]
    refine (h1.sub (hasSum_exp_I_mul_mul a x)).congr_fun fun p ↦ ?_
    simp only [term, momI, Finset.mul_sum, mul_sub]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  set M : ℝ := max 1 |a| * |x|
  set b : ℕ → ℝ := fun p ↦ 2 * (M ^ p / (p.factorial : ℝ))
  have hb : Summable b := (Real.summable_pow_div_factorial M).mul_left 2
  have hterm_le : ∀ {n : ℕ}, 1 ≤ n → ∀ p : ℕ, ‖term n p‖ ≤ b p := fun {n} hn p ↦ by
    have hmom : ‖momI n p‖ ≤ (max 1 |a|) ^ p := by
      have hrew : momI n p = Complex.I ^ p *
          ((∑ j : Fin (n +
            1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring
      rw [hrew, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_sum_aharonovBerryCoeff_mul_pow_le hn a p
    have ha_le : ‖(Complex.I * (a : ℂ)) ^ p‖ ≤ (max 1 |a|) ^ p := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg a) (le_max_right 1 |a|) p
    have hdiff : ‖momI n p - (Complex.I * (a : ℂ)) ^ p‖ ≤ 2 * (max 1 |a|) ^ p := by
      linarith [norm_sub_le (momI n p) ((Complex.I * (a : ℂ)) ^ p)]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    have hfac_nonneg : (0 : ℝ) ≤ (p.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    calc (p.factorial : ℝ)⁻¹ * |x| ^ p * ‖momI n p - (Complex.I * (a : ℂ)) ^ p‖
        ≤ (p.factorial : ℝ)⁻¹ * |x| ^ p * (2 * (max 1 |a|) ^ p) := by gcongr
      _ = b p := by simp only [b, M, mul_pow, div_eq_inv_mul]; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  have htail_lim : Filter.Tendsto (fun P : ℕ ↦ ∑' k : ℕ, b (k + P)) Filter.atTop (nhds 0) := by
    rw [show (fun P : ℕ ↦ ∑' k : ℕ, b (k + P)) =
        fun P : ℕ ↦ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range P, b k from
      funext fun P ↦ eq_sub_of_add_eq' (hb.sum_add_tsum_nat_add P), ← sub_self (∑' k : ℕ, b k)]
    exact tendsto_const_nhds.sub hb.tendsto_sum_tsum_nat
  have hhead_lim : ∀ Q : ℕ, Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range Q, ‖term n p‖)
      Filter.atTop (nhds 0) := by
    have hp_lim : ∀ p : ℕ, Filter.Tendsto (fun n : ℕ ↦ ‖term n p‖) Filter.atTop (nhds 0) :=
      fun p ↦ by
      have hmom0 : Filter.Tendsto (fun n : ℕ ↦ momI n p - (Complex.I * (a : ℂ)) ^ p)
          Filter.atTop (nhds 0) := by
        rw [← sub_self ((Complex.I * (a : ℂ)) ^ p)]
        exact (tendsto_sum_aharonovBerryCoeff_mul_I_pow a p).sub_const _
      simpa only [mul_zero, norm_zero] using
        (hmom0.const_mul (((p.factorial : ℂ)⁻¹) * (x : ℂ) ^ p)).norm
    intro Q; induction Q with
    | zero => simp
    | succ Q ih => simp_rw [Finset.sum_range_succ]; simpa only [add_zero] using ih.add (hp_lim Q)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htail_lim) (ε / 2) (half_pos hε))
  have hP_lt : ∑' k : ℕ, b (k + P) < ε / 2 := by
    have h0 := hP P le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ by positivity)] at h0
  filter_upwards [Filter.eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp (hhead_lim P)) (ε / 2) (half_pos hε)] with n hn hhead
  have hs_norm : Summable (fun p : ℕ ↦ ‖term n p‖) :=
    hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le hn)
  rw [dist_eq_norm, ← (hhasSum n).tsum_eq, ← hs_norm.of_norm.sum_add_tsum_nat_add P]
  have hhead_lt : ∑ p ∈ Finset.range P, ‖term n p‖ < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hhead
  have htail_le : ‖∑' k : ℕ, term n (k + P)‖ ≤ ∑' k : ℕ, b (k + P) :=
    (norm_tsum_le_tsum_norm (hs_norm.comp_injective (add_left_injective P))).trans
      ((hs_norm.comp_injective (add_left_injective P)).tsum_le_tsum
        (fun k ↦ hterm_le hn (k + P)) (hb.comp_injective (add_left_injective P)))
  linarith [norm_add_le (∑ p ∈ Finset.range P, term n p) (∑' k : ℕ, term n (k + P)),
    norm_sum_le (Finset.range P) (term n)]

/-- Via the prototypical Aharonov–Berry sequence with equidistant nodes $\lambda_{j,n} = 1 - 2j/n$
and binomial weights $C_j(n, a)$, the plane-wave kernel $\varphi_\lambda(x) = e^{i\lambda x}$
admits a supershift on $\mathbb{R}$ at every exterior frequency $|a| > 1$. -/
theorem admitsSupershiftAt_exp_of_aharonovBerry {a : ℝ} (ha : 1 < |a|) (x : ℝ) :
    AdmitsSupershiftAt Set.univ
      (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) a x := by
  rw [admitsSupershiftAt_iff]
  refine ⟨Set.ordConnected_univ, Set.subset_univ _, continuousOn_exp_planeWave x Set.univ,
    trivial, ha, equidistantBandFreq, fun n j ↦ (aharonovBerryCoeff n a j : ℂ),
    equidistantBandFreq_mem_Icc, ?_⟩
  have hcongr : (fun n : ℕ ↦ supershiftApprox
        (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ)))
        (equidistantBandFreq n) (fun j ↦ (aharonovBerryCoeff n a j : ℂ)) x) =
      fun n : ℕ ↦ aharonovBerrySeq n a x :=
    funext fun n ↦ by rw [supershiftApprox_apply, aharonovBerrySeq_apply]
  rw [hcongr]; exact tendsto_aharonovBerrySeq_aux a x

/-- The plane-wave family $\lambda \mapsto e^{i\lambda x}$ admits a supershift on $\mathbb{R}$
witnessed at any $|a| > 1$ via the Aharonov–Berry coefficients. -/
theorem admitsSupershift_exp_of_aharonovBerry {a : ℝ} (ha : 1 < |a|) (x : ℝ) :
    AdmitsSupershift Set.univ
      (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) x :=
  (admitsSupershiftAt_exp_of_aharonovBerry ha x).admitsSupershift

/-- Unconditional supershift realization for the plane-wave family $\lambda \mapsto e^{i\lambda x}$
at every $x \in \mathbb{R}$. -/
theorem admitsSupershift_exp (x : ℝ) :
    AdmitsSupershift Set.univ
      (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) x :=
  admitsSupershift_exp_of_aharonovBerry (a := 2) (by norm_num) x

/-- Every generalized Fourier sequence satisfying `IsSuperoscillatingOn X h g a K` induces a
compact-uniform supershift on $K$ for the plane-wave kernel $\varphi_\lambda(x) = e^{i\lambda x}$
at shifted frequency $g(a)$. -/
theorem IsSuperoscillatingOn.admitsUniformSupershiftAt
    {X : ∀ n : ℕ, Fin (n + 1) → ℂ} {h : ∀ n : ℕ, Fin (n + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {K : Set ℝ} (hSO : IsSuperoscillatingOn X h g a K) :
    AdmitsUniformSupershiftAt Set.univ
      (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) (g a) K := by
  rw [isSuperoscillatingOn_iff] at hSO
  rcases hSO with ⟨hh, hK, _, hga, hunif⟩
  rw [admitsUniformSupershiftAt_iff]
  refine ⟨Set.ordConnected_univ, Set.subset_univ _,
    fun x _ ↦ continuousOn_exp_planeWave x Set.univ,
    hK, trivial, hga, h, X, fun n j ↦ abs_le.mp (hh n j), ?_⟩
  refine hunif.congr ?_
  filter_upwards with n x _
  dsimp only; rw [genFourierSeq_apply, ← supershiftApprox_exp_eq_fourierSum]

/-- Every generalized Fourier sequence satisfying `IsSuperoscillatingOn X h g a K` induces a
pointwise supershift for $\varphi_\lambda(x) = e^{i\lambda x}$ at $g(a)$ for every $x \in K$. -/
theorem IsSuperoscillatingOn.admitsSupershiftAt
    {X : ∀ n : ℕ, Fin (n + 1) → ℂ} {h : ∀ n : ℕ, Fin (n + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {K : Set ℝ} (hSO : IsSuperoscillatingOn X h g a K) {x : ℝ} (hx : x ∈ K) :
    AdmitsSupershiftAt Set.univ
      (fun lam y ↦ Complex.exp (Complex.I * (lam : ℂ) * (y : ℂ))) (g a) x :=
  hSO.admitsUniformSupershiftAt.admitsSupershiftAt hx

/-! ### 2. Entire Supershift Sums, Lagrange Extrapolants, and Chain-Rule Calculus -/

/-- A function $G : \mathbb{C} \to \mathbb{C}$ is entire if and only if for every real parameter
$x \in \mathbb{R}$, the scaled map $\lambda \mapsto G(\lambda x)$ is entire on $\mathbb{C}$. -/
theorem differentiable_iff_forall_real_differentiable_mul (G : ℂ → ℂ) :
    Differentiable ℂ G ↔ ∀ x : ℝ, Differentiable ℂ (fun lam : ℂ ↦ G (lam * (x : ℂ))) :=
  ⟨fun hG x ↦ hG.comp (differentiable_id.mul_const (x : ℂ)), fun h ↦ by simpa using h 1⟩

/-- Explicit product-weight expansion
$f_n(x) = \sum_{j=0}^n \left(\prod_{k \neq j} \frac{h_k - a}{h_k - h_j}\right) G(h_j x)$. -/
theorem lagrangeSupershiftFun_eq_sum_prod {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (a x : ℝ) :
    lagrangeSupershiftFun G h a x =
      ∑ j : Fin (n + 1),
        ((∏ k ∈ Finset.univ.erase j, ((h k - a) / (h k - h j)) : ℝ) : ℂ) *
          G ((h j : ℂ) * (x : ℂ)) := by
  simp only [lagrangeSupershiftFun_apply, entireSupershiftSum_apply, Lagrange.cramerWeight_apply]

/-- Specializing `lagrangeSupershiftFun` to the entire exponential $G(z) = e^{iz}$ recovers the
Lagrange-weighted generalized Fourier sum. -/
theorem lagrangeSupershiftFun_exp_I {n : ℕ} (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSupershiftFun (fun z : ℂ ↦ Complex.exp (Complex.I * z)) h a x =
      fourierSum (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) h x := by
  rw [lagrangeSupershiftFun_apply, entireSupershiftSum_apply, fourierSum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc]

/-- Real chain rule for a complex-entire function along a real line $t \mapsto \lambda t$:
$\frac{d}{dt} f(\lambda t)\big|_{t=x} = \lambda f'(\lambda x)$. -/
theorem hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (lam x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f ((lam : ℂ) * (t : ℂ)))
      ((lam : ℂ) * deriv f ((lam : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (lam : ℂ) * z) (lam : ℂ) (x : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (x : ℂ)).const_mul (lam : ℂ)
  have hcomp : HasDerivAt (fun z : ℂ ↦ f ((lam : ℂ) * z))
      (deriv f ((lam : ℂ) * (x : ℂ)) * (lam : ℂ)) (x : ℂ) :=
    (hf ((lam : ℂ) * (x : ℂ))).hasDerivAt.comp (x : ℂ) hlin
  simpa only [mul_comm] using hcomp.comp_ofReal

/-- Higher-order real chain rule for an entire function $G : \mathbb{C} \to \mathbb{C}$: for all
$p \in \mathbb{N}$ and $\lambda, x \in \mathbb{R}$, the $p$-th real derivative of
$t \mapsto G(\lambda t)$ at $x$ equals $\lambda^p G^{(p)}(\lambda x)$. -/
theorem iteratedDeriv_comp_ofReal_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) (lam : ℝ)
    (p : ℕ) (x : ℝ) :
    iteratedDeriv p (fun t : ℝ ↦ G ((lam : ℂ) * (t : ℂ))) x =
      (lam : ℂ) ^ p * iteratedDeriv p G ((lam : ℂ) * (x : ℂ)) := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hGp : Differentiable ℂ (iteratedDeriv p G) :=
      (hG.contDiff (n := ((p + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv' p
    rw [((hasDerivAt_comp_ofReal_mul hGp lam x).const_mul ((lam : ℂ) ^ p)).deriv,
      iteratedDeriv_succ, pow_succ]; ring

/-- For an entire function $G : \mathbb{C} \to \mathbb{C}$, the $p$-th real derivative of
`entireSupershiftSum G h Y` is $\sum_{j=0}^n Y_j h_j^p G^{(p)}(h_j x)$. -/
theorem iteratedDeriv_entireSupershiftSum {G : ℂ → ℂ} (hG : Differentiable ℂ G) {n : ℕ}
    (h : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℂ) (p : ℕ) (x : ℝ) :
    iteratedDeriv p (entireSupershiftSum G h Y) x =
      ∑ j : Fin (n + 1), Y j * (h j : ℂ) ^ p * iteratedDeriv p G ((h j : ℂ) * (x : ℂ)) := by
  induction p generalizing x with
  | zero => simp [entireSupershiftSum_apply]
  | succ p ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hGp : Differentiable ℂ (iteratedDeriv p G) :=
      (hG.contDiff (n := ((p + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv' p
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin (n + 1),
          Y j * (h j : ℂ) ^ p * iteratedDeriv p G ((h j : ℂ) * (t : ℂ)))
        (∑ j : Fin (n + 1), (Y j * (h j : ℂ) ^ p) *
          ((h j : ℂ) * deriv (iteratedDeriv p G) ((h j : ℂ) * (x : ℂ)))) x :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_comp_ofReal_mul hGp (h j) x).const_mul (Y j * (h j : ℂ) ^ p)
    rw [hderiv.deriv, iteratedDeriv_succ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring

/-- At the origin $x = 0$, the $p$-th derivative of `entireSupershiftSum G h Y` factors as
$\left(\sum_{j=0}^n Y_j h_j^p\right) G^{(p)}(0)$. -/
theorem iteratedDeriv_entireSupershiftSum_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) {n : ℕ}
    (h : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℂ) (p : ℕ) :
    iteratedDeriv p (entireSupershiftSum G h Y) 0 =
      (∑ j : Fin (n + 1), Y j * (h j : ℂ) ^ p) * iteratedDeriv p G 0 := by
  rw [iteratedDeriv_entireSupershiftSum hG h Y p 0, Finset.sum_mul]
  simp only [Complex.ofReal_zero, mul_zero]

/-! ### 3. Existence, Uniqueness, Sharpness, and Convergence for Entire Supershifts -/

/-- When $G : \mathbb{C} \to \mathbb{C}$ is entire with $G^{(p)}(0) \neq 0$ for all $0 \le p \le n$
and $h : \mathrm{Fin}(n + 1) \to \mathbb{R}$ has pairwise distinct nodes, a coefficient vector
$Y : \mathrm{Fin}(n + 1) \to \mathbb{C}$ satisfies $f_n^{(p)}(0) = a^p G^{(p)}(0)$ for all
$0 \le p \le n$ if and only if $Y_j = \prod_{k \neq j} \frac{h_k - a}{h_k - h_j}$. -/
theorem deriv_entireSupershiftSum_zero_eq_iff_eq_cramerWeight {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : Function.Injective h)
    (hG0 : ∀ p ≤ n, iteratedDeriv p G 0 ≠ 0) (a : ℝ) (Y : Fin (n + 1) → ℂ) :
    (∀ p ≤ n, iteratedDeriv p (entireSupershiftSum G h Y) 0 =
        (a : ℂ) ^ p * iteratedDeriv p G 0) ↔
      Y = fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ) := by
  have hC_inj : Function.Injective (fun j : Fin (n + 1) ↦ (h j : ℂ)) :=
    Complex.ofReal_injective.comp hh
  have hstep :
      (∀ p ≤ n, iteratedDeriv p (entireSupershiftSum G h Y) 0 =
          (a : ℂ) ^ p * iteratedDeriv p G 0) ↔
        ∀ p : Fin (n + 1),
          ∑ j : Fin (n + 1), Y j * (h j : ℂ) ^ (p : ℕ) = (a : ℂ) ^ (p : ℕ) := by
    constructor
    · intro hY p
      have hp : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.isLt
      have hmul := hY (p : ℕ) hp
      rw [iteratedDeriv_entireSupershiftSum_zero hG h Y (p : ℕ)] at hmul
      exact mul_right_cancel₀ (hG0 (p : ℕ) hp) hmul
    · intro hmom p hp
      rw [iteratedDeriv_entireSupershiftSum_zero hG h Y p, hmom ⟨p, Nat.lt_succ_of_le hp⟩]
  rw [hstep, Lagrange.forall_sum_mul_pow_eq_iff_eq_cramerWeight hC_inj (a : ℂ) Y]
  simp only [funext_iff, Complex.ofReal_cramerWeight]

/-- Unique solvability of the supershift derivative-matching system
$f_n^{(p)}(0) = a^p G^{(p)}(0)$ ($0 \le p \le n$) when $h$ is injective and
$G^{(p)}(0) \neq 0$ for all $0 \le p \le n$. -/
theorem existsUnique_deriv_entireSupershiftSum_zero_eq {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : Function.Injective h)
    (hG0 : ∀ p ≤ n, iteratedDeriv p G 0 ≠ 0) (a : ℝ) :
    ∃! Y : Fin (n + 1) → ℂ,
      ∀ p ≤ n, iteratedDeriv p (entireSupershiftSum G h Y) 0 =
        (a : ℂ) ^ p * iteratedDeriv p G 0 :=
  ⟨fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ),
    (deriv_entireSupershiftSum_zero_eq_iff_eq_cramerWeight hG hh hG0 a _).mpr rfl,
    fun Y hY ↦ (deriv_entireSupershiftSum_zero_eq_iff_eq_cramerWeight hG hh hG0 a Y).mp hY⟩

/-- `Fin (n + 1)`-indexed formulation of unique solvability for the supershift derivative system. -/
theorem existsUnique_deriv_entireSupershiftSum_zero_eq_fin {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : Function.Injective h)
    (hG0 : ∀ p : Fin (n + 1), iteratedDeriv (p : ℕ) G 0 ≠ 0) (a : ℝ) :
    ∃! Y : Fin (n + 1) → ℂ,
      ∀ p : Fin (n + 1), iteratedDeriv (p : ℕ) (entireSupershiftSum G h Y) 0 =
        (a : ℂ) ^ (p : ℕ) * iteratedDeriv (p : ℕ) G 0 := by
  obtain ⟨Y, hY, huniq⟩ := existsUnique_deriv_entireSupershiftSum_zero_eq hG hh
    (fun p hp ↦ hG0 ⟨p, Nat.lt_succ_of_le hp⟩) a
  exact ⟨Y, fun p ↦ hY (p : ℕ) (Nat.lt_succ_iff.mp p.isLt),
    fun Y' hY' ↦ huniq Y' fun p hp ↦ hY' ⟨p, Nat.lt_succ_of_le hp⟩⟩

/-- For any entire function $G : \mathbb{C} \to \mathbb{C}$ and injective nodes $h$, the Lagrange
supershift function `lagrangeSupershiftFun G h a` matches every origin derivative
$f_n^{(p)}(0) = a^p G^{(p)}(0)$ for $0 \le p \le n$ unconditionally (even if $G^{(p)}(0) = 0$). -/
theorem iteratedDeriv_lagrangeSupershiftFun_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : Function.Injective h) (a : ℝ) {p : ℕ} (hp : p ≤ n) :
    iteratedDeriv p (lagrangeSupershiftFun G h a) 0 =
      (a : ℂ) ^ p * iteratedDeriv p G 0 := by
  have hfun : lagrangeSupershiftFun G h a =
      entireSupershiftSum G h (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) :=
    funext (lagrangeSupershiftFun_apply G h a)
  rw [hfun, iteratedDeriv_entireSupershiftSum_zero hG]
  have hmom := Lagrange.sum_cramerWeight_mul_pow_eq hh a ⟨p, Nat.lt_succ_of_le hp⟩
  have hcast : (∑ j : Fin (n + 1), ((Lagrange.cramerWeight h a j : ℝ) : ℂ) * (h j : ℂ) ^ p) =
      (a : ℂ) ^ p := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) hmom
  rw [hcast]

/-- Sharpness of the nonvanishing hypothesis $G^{(p)}(0) \neq 0$ for uniqueness: for the entire
function $G = \cos$ (which has $\cos'(0) = 0$), distinct nodes $h = (-1, 1) \in [-1, 1]^2$, and
exterior target $a = 2$, both $Y = (1, 0)$ and $Y = (0, 1)$ solve
$f_1^{(p)}(0) = 2^p \cos^{(p)}(0)$ for all $p \le 1$, refuting uniqueness. -/
theorem not_existsUnique_deriv_entireSupershiftSum_cos :
    ¬ ∃! Y : Fin 2 → ℂ,
      ∀ p ≤ 1, iteratedDeriv p (entireSupershiftSum Complex.cos ![-1, 1] Y) 0 =
        (2 : ℂ) ^ p * iteratedDeriv p Complex.cos 0 := by
  have hcos1 : iteratedDeriv 1 Complex.cos 0 = 0 := by
    rw [iteratedDeriv_one, (Complex.hasDerivAt_cos 0).deriv, Complex.sin_zero, neg_zero]
  have hsol : ∀ Y : Fin 2 → ℂ, Y 0 + Y 1 = 1 →
      ∀ p ≤ 1, iteratedDeriv p (entireSupershiftSum Complex.cos ![-1, 1] Y) 0 =
        (2 : ℂ) ^ p * iteratedDeriv p Complex.cos 0 := by
    intro Y hsum p hp
    rw [iteratedDeriv_entireSupershiftSum_zero Complex.differentiable_cos ![-1, 1] Y p]
    interval_cases p
    · simp [Fin.sum_univ_two, hsum]
    · simp [hcos1]
  rintro ⟨Y, _, huniq⟩
  have h10 : (![ (1 : ℂ), 0 ] : Fin 2 → ℂ) = Y := huniq ![1, 0] (hsol ![1, 0] (by simp))
  have h01 : (![ (0 : ℂ), 1 ] : Fin 2 → ℂ) = Y := huniq ![0, 1] (hsol ![0, 1] (by simp))
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun (h10.trans h01.symm) 0)

private lemma canonicalBandNodes_eq_equidistantBandFreq (n : ℕ) (j : Fin (n + 1)) :
    canonicalBandNodes n j = equidistantBandFreq (n + 1) j.castSucc := by
  rw [canonicalBandNodes_apply, equidistantBandFreq_apply, Fin.val_castSucc]

private lemma canonicalBandNodes_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    canonicalBandNodes n j ∈ Set.Icc (-1) 1 :=
  canonicalBandNodes_eq_equidistantBandFreq n j ▸ equidistantBandFreq_mem_Icc (n + 1) j.castSucc

private lemma abs_canonicalBandNodes_le_one (n : ℕ) (j : Fin (n + 1)) :
    |canonicalBandNodes n j| ≤ 1 := abs_le.mpr (canonicalBandNodes_mem_Icc n j)

private lemma injective_canonicalBandNodes (n : ℕ) :
    Function.Injective (canonicalBandNodes n) := fun i j hij ↦ by
  rw [canonicalBandNodes_eq_equidistantBandFreq, canonicalBandNodes_eq_equidistantBandFreq] at hij
  exact Fin.castSucc_inj.mp (injective_equidistantBandFreq (Nat.le_add_left 1 n) hij)

/-- For every entire function $G : \mathbb{C} \to \mathbb{C}$, uniformly bounded sequence of
injective real node tuples $h_n : \mathrm{Fin}(n + 1) \to \mathbb{R}$, target $a \in \mathbb{R}$,
and compact set $K \subseteq \mathbb{R}$, `lagrangeSupershiftFun G (h n) a` converges uniformly on
$K$ to $x \mapsto G(ax)$ as $n \to \infty$. -/
theorem tendstoUniformlyOn_lagrangeSupershiftFun {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {h : ∀ n : ℕ, Fin (n + 1) → ℝ} (hh_inj : ∀ n, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSupershiftFun G (h n) a x)
      (fun x : ℝ ↦ G ((a : ℂ) * (x : ℂ))) Filter.atTop K := by
  simpa only [lagrangeSupershiftFun_apply, entireSupershiftSum_apply] using
    Complex.tendstoUniformlyOn_sum_cramerWeight_mul_entire_real hG hh_inj hh_bdd a hK

/-- Compact-uniform convergence of `lagrangeSupershiftFun` when the node tuples $h_n$ are
eventually injective (covering families such as $1 - 2j/n$ that are injective for $n \ge 1$). -/
theorem tendstoUniformlyOn_lagrangeSupershiftFun_of_eventually_injective {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSupershiftFun G (h n) a x)
      (fun x : ℝ ↦ G ((a : ℂ) * (x : ℂ))) Filter.atTop K := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh_inj
  let h' : ∀ n : ℕ, Fin (n + 1) → ℝ := fun n ↦ if N ≤ n then h n else canonicalBandNodes n
  have hh'_inj : ∀ n, Function.Injective (h' n) := fun n ↦ by
    dsimp only [h']; split_ifs with hn; exacts [hN n hn, injective_canonicalBandNodes n]
  have hh'_bdd : ∀ n j, |h' n j| ≤ max B 1 := fun n j ↦ by
    dsimp only [h']; split_ifs
    exacts [(hh_bdd n j).trans (le_max_left B 1),
      (abs_canonicalBandNodes_le_one n j).trans (le_max_right B 1)]
  refine (tendstoUniformlyOn_lagrangeSupershiftFun hG hh'_inj hh'_bdd a hK).congr ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x _
  simp only [h', hn, ↓reduceIte]

/-- Pointwise convergence $\lim_{n \to \infty} f_n(x) = G(ax)$ for all $a, x \in \mathbb{R}$ when
$G : \mathbb{C} \to \mathbb{C}$ is entire and $h_n$ is uniformly bounded and injective. -/
theorem tendsto_lagrangeSupershiftFun {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {h : ∀ n : ℕ, Fin (n + 1) → ℝ} (hh_inj : ∀ n, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a x : ℝ) :
    Filter.Tendsto (fun n ↦ lagrangeSupershiftFun G (h n) a x)
      Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ)))) := by
  simpa only [lagrangeSupershiftFun_apply, entireSupershiftSum_apply] using
    Complex.tendsto_sum_cramerWeight_mul_entire_real hG hh_inj hh_bdd a x

/-- Pointwise convergence $\lim_{n \to \infty} f_n(x) = G(ax)$ when the node tuples $h_n$ are
uniformly bounded and eventually injective. -/
theorem tendsto_lagrangeSupershiftFun_of_eventually_injective {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a x : ℝ) :
    Filter.Tendsto (fun n ↦ lagrangeSupershiftFun G (h n) a x)
      Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_lagrangeSupershiftFun_of_eventually_injective hG hh_inj hh_bdd a
    (isCompact_singleton (x := x))).tendsto_at (Set.mem_singleton x)

private lemma continuousOn_entire_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) (x : ℝ) (I : Set ℝ) :
    ContinuousOn (fun lam : ℝ ↦ G ((lam : ℂ) * (x : ℂ))) I :=
  (hG.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn

/-- Combined existence, uniqueness, derivative-matching, pointwise convergence, and supershift
realization for entire functions $G : \mathbb{C} \to \mathbb{C}$ with nonvanishing origin
derivatives $G^{(p)}(0) \neq 0$, distinct band-limited nodes $h_{j,n} \in [-1, 1]$, and exterior
target $|a| > 1$. -/
theorem existsUnique_and_admitsSupershift_entire {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {h : ∀ n : ℕ, Fin (n + 1) → ℝ} (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1)
    (hh_inj : ∀ n, Function.Injective (h n)) (hG0 : ∀ p : ℕ, iteratedDeriv p G 0 ≠ 0)
    {a : ℝ} (ha : 1 < |a|) :
    (∀ n : ℕ, ∃! Y : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (entireSupershiftSum G (h n) Y) 0 =
          (a : ℂ) ^ p * iteratedDeriv p G 0) ∧
      (∀ n : ℕ, ∀ p ≤ n, iteratedDeriv p (lagrangeSupershiftFun G (h n) a) 0 =
        (a : ℂ) ^ p * iteratedDeriv p G 0) ∧
      (∀ x : ℝ, Filter.Tendsto (fun n ↦ lagrangeSupershiftFun G (h n) a x)
        Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ))))) ∧
      (∀ x : ℝ, AdmitsSupershiftAt Set.univ (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a x) := by
  have hconv : ∀ x : ℝ, Filter.Tendsto (fun n ↦ lagrangeSupershiftFun G (h n) a x)
      Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ)))) :=
    fun x ↦ tendsto_lagrangeSupershiftFun hG hh_inj (fun n j ↦ abs_le.mpr (hh_mem n j)) a x
  refine ⟨fun n ↦ existsUnique_deriv_entireSupershiftSum_zero_eq hG (hh_inj n) (fun p _ ↦ hG0 p) a,
    fun n _p hp ↦ iteratedDeriv_lagrangeSupershiftFun_zero hG (hh_inj n) a hp, hconv, fun x ↦ ?_⟩
  rw [admitsSupershiftAt_iff]
  refine ⟨Set.ordConnected_univ, Set.subset_univ _, continuousOn_entire_mul hG x Set.univ,
    trivial, ha, h, fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ), hh_mem, ?_⟩
  simpa only [lagrangeSupershiftFun_apply, entireSupershiftSum_eq_supershiftApprox] using hconv x

/-- Every entire function $G : \mathbb{C} \to \mathbb{C}$ (without any nonvanishing derivative
assumption) admits a compact-uniform supershift on every compact $K \subseteq \mathbb{R}$ at every
exterior parameter $|a| > 1$, witnessed by `canonicalBandNodes` and Cramer weights. -/
theorem admitsUniformSupershiftAt_entire_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {a : ℝ} (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    AdmitsUniformSupershiftAt Set.univ (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a K := by
  rw [admitsUniformSupershiftAt_iff]
  refine ⟨Set.ordConnected_univ, Set.subset_univ _,
    fun x _ ↦ continuousOn_entire_mul hG x Set.univ, hK, trivial, ha, canonicalBandNodes,
    fun n j ↦ ((Lagrange.cramerWeight (canonicalBandNodes n) a j : ℝ) : ℂ),
    canonicalBandNodes_mem_Icc, ?_⟩
  simpa only [lagrangeSupershiftFun_apply, entireSupershiftSum_eq_supershiftApprox] using
    tendstoUniformlyOn_lagrangeSupershiftFun hG injective_canonicalBandNodes
      abs_canonicalBandNodes_le_one a hK

/-- Every entire function $G : \mathbb{C} \to \mathbb{C}$ admits a pointwise supershift on
$\mathbb{R}$ at every exterior parameter $|a| > 1$ and every $x \in \mathbb{R}$. -/
theorem admitsSupershiftAt_entire_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) {a : ℝ}
    (ha : 1 < |a|) (x : ℝ) :
    AdmitsSupershiftAt Set.univ (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a x :=
  (admitsUniformSupershiftAt_entire_mul hG ha (isCompact_singleton (x := x))).admitsSupershiftAt
    (Set.mem_singleton x)

/-- Every entire function $G : \mathbb{C} \to \mathbb{C}$ admits a compact-uniform supershift on
every compact set $K \subseteq \mathbb{R}$ over any interval $I \supseteq [-1, 1]$ at every
exterior parameter $a \in I$ with $|a| > 1$. -/
theorem admitsUniformSupershiftAt_entire_mul_on {I : Set ℝ} (hI_ord : Set.OrdConnected I)
    (hI : Set.Icc (-1) 1 ⊆ I) {G : ℂ → ℂ} (hG : Differentiable ℂ G) {a : ℝ} (haI : a ∈ I)
    (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    AdmitsUniformSupershiftAt I (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a K :=
  (admitsUniformSupershiftAt_entire_mul hG ha hK).mono (Set.subset_univ I) hI_ord hI haI

/-- Every entire function $G : \mathbb{C} \to \mathbb{C}$ admits a pointwise supershift over any
interval $I \supseteq [-1, 1]$ at every exterior parameter $a \in I$ ($|a| > 1$) and
$x \in \mathbb{R}$. -/
theorem admitsSupershiftAt_entire_mul_on {I : Set ℝ} (hI_ord : Set.OrdConnected I)
    (hI : Set.Icc (-1) 1 ⊆ I) {G : ℂ → ℂ} (hG : Differentiable ℂ G) {a : ℝ} (haI : a ∈ I)
    (ha : 1 < |a|) (x : ℝ) :
    AdmitsSupershiftAt I (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a x :=
  (admitsSupershiftAt_entire_mul hG ha x).mono (Set.subset_univ I) hI_ord hI haI

/-- Direct entire supershift theorem under the hypothesis that $\lambda \mapsto G(\lambda x)$
is entire on $\mathbb{C}$ for every real $x \in \mathbb{R}$: when $G^{(p)}(0) \neq 0$ for all
$p \in \mathbb{N}$ and $h_{j,n} \in [-1, 1]$ are distinct nodes, the Lagrange weights uniquely
solve the origin derivative system and yield a supershift at any $|a| > 1$. -/
theorem existsUnique_and_admitsSupershift_of_forall_real_differentiable {G : ℂ → ℂ}
    (hG_mul : ∀ x : ℝ, Differentiable ℂ (fun lam : ℂ ↦ G (lam * (x : ℂ))))
    {h : ∀ n : ℕ, Fin (n + 1) → ℝ} (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1)
    (hh_inj : ∀ n, Function.Injective (h n)) (hG0 : ∀ p : ℕ, iteratedDeriv p G 0 ≠ 0)
    {a : ℝ} (ha : 1 < |a|) :
    (∀ n : ℕ, ∃! Y : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (entireSupershiftSum G (h n) Y) 0 =
          (a : ℂ) ^ p * iteratedDeriv p G 0) ∧
      (∀ n : ℕ, ∀ p ≤ n, iteratedDeriv p (lagrangeSupershiftFun G (h n) a) 0 =
        (a : ℂ) ^ p * iteratedDeriv p G 0) ∧
      (∀ x : ℝ, Filter.Tendsto (fun n ↦ lagrangeSupershiftFun G (h n) a x)
        Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ))))) ∧
      (∀ x : ℝ, AdmitsSupershiftAt Set.univ (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) a x) :=
  existsUnique_and_admitsSupershift_entire
    ((differentiable_iff_forall_real_differentiable_mul G).mpr hG_mul)
    hh_mem hh_inj hG0 ha

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

/-- Non-exponential entire witness function $G(z) = e^z + e^{2z}$ whose origin derivatives
$G^{(p)}(0) = 1 + 2^p$ are strictly nonzero for all $p \in \mathbb{N}$. -/
noncomputable def biExpEntire (z : ℂ) : ℂ := Complex.exp z + Complex.exp (2 * z)

/-- Definitional expansion of `biExpEntire`. -/
theorem biExpEntire_def (z : ℂ) : biExpEntire z = Complex.exp z + Complex.exp (2 * z) := by rfl

@[simp, grind =]
theorem biExpEntire_apply (z : ℂ) : biExpEntire z = Complex.exp z + Complex.exp (2 * z) := by rfl

private lemma differentiable_biExpEntire : Differentiable ℂ biExpEntire :=
  Complex.differentiable_exp.add (Complex.differentiable_exp.comp (differentiable_id.const_mul 2))

private lemma iteratedDeriv_biExpEntire (p : ℕ) (z : ℂ) :
    iteratedDeriv p biExpEntire z = Complex.exp z + (2 : ℂ) ^ p * Complex.exp (2 * z) := by
  induction p generalizing z with
  | zero => simp [biExpEntire_apply]
  | succ p ih =>
    rw [iteratedDeriv_succ, funext ih]
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ p * Complex.exp (2 * w))
        ((2 : ℂ) ^ p * (Complex.exp (2 * z) * 2)) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
        simpa [mul_one] using (hasDerivAt_id z).const_mul (2 : ℂ)
      exact ((Complex.hasDerivAt_exp (2 * z)).comp z hlin).const_mul ((2 : ℂ) ^ p)
    rw [((Complex.hasDerivAt_exp z).fun_add h2).deriv, pow_succ]; ring

/-- Joint non-vacuity witness instantiating every standing hypothesis and conclusion of the entire
supershift theorem on `biExpEntire` ($G(z) = e^z + e^{2z}$), `canonicalBandNodes` in $[-1, 1]$,
and exterior parameter $a = 3$. -/
theorem biExpEntire_supershift_witness :
    Differentiable ℂ biExpEntire ∧
      (∀ p : ℕ, iteratedDeriv p biExpEntire 0 = 1 + (2 : ℂ) ^ p) ∧
      (∀ p : ℕ, iteratedDeriv p biExpEntire 0 ≠ 0) ∧
      (∀ n j, canonicalBandNodes n j ∈ Set.Icc (-1) 1) ∧
      (∀ n, Function.Injective (canonicalBandNodes n)) ∧
      (1 : ℝ) < |(3 : ℝ)| ∧
      (∀ n : ℕ, ∃! Y : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (entireSupershiftSum biExpEntire (canonicalBandNodes n) Y) 0 =
          (3 : ℂ) ^ p * iteratedDeriv p biExpEntire 0) ∧
      (∀ x : ℝ, AdmitsSupershiftAt Set.univ
        (fun lam y ↦ biExpEntire ((lam : ℂ) * (y : ℂ))) 3 x) := by
  have hderiv0 : ∀ p : ℕ, iteratedDeriv p biExpEntire 0 = 1 + (2 : ℂ) ^ p :=
    fun p ↦ by simp [iteratedDeriv_biExpEntire]
  have hne0 : ∀ p : ℕ, iteratedDeriv p biExpEntire 0 ≠ 0 :=
    fun p ↦ by rw [hderiv0 p]; exact mod_cast (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ p).ne'
  have hmain := existsUnique_and_admitsSupershift_entire differentiable_biExpEntire
    canonicalBandNodes_mem_Icc injective_canonicalBandNodes hne0 (by norm_num : (1 : ℝ) < |(3 : ℝ)|)
  exact ⟨differentiable_biExpEntire, hderiv0, hne0, canonicalBandNodes_mem_Icc,
    injective_canonicalBandNodes, by norm_num, hmain.1, hmain.2.2.2⟩

end Papers.arxiv_2101_06416
end
