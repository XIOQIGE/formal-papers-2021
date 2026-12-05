module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Papers.arxiv_2101_03658.SphericalPoly

/-!
# Counterexample to Literal Lemma 3.1 (Missing `p₀` Dependence)

Constructs an explicit counterexample on $\mathbb{S}^2$ showing that the literal statement of
Lemma 3.1 (`main.tex:803-816`, ``), which asserts
a constant $C > 0$ depending only on $d$ and $q$ (omitting $p_0$), is false.

Given any $C > 0$, choose $N \ge 1$ with $(N + 1)^2 > 2 C$, set $\Gamma = \{e_0\}$ with
weight $\mu_{e_0} = 1$ and $C_1 = 2$, and prove via polar integration, Weierstrass substitution
along great circles, and compactness of the unit sphere of $\Pi_N^2$ that there exists
$p_0 > 0$ such that $|p(e_0)|^{p_0} \le 2 \int_{\mathbb{S}^2} |p(x)|^{p_0}\,d\sigma(x)$ for all
$p \in \Pi_N^2$. Testing $f = E_N(e_0, \cdot) \in \Pi_N^2$ at $M = N$ yields
$|f(e_0)|^2 = d_N^2 > 2 C d_N = 2 C \int_{\mathbb{S}^2} |f(y)|^2\,d\sigma(y)$.

## Main declarations

* `Papers.arxiv_2101_03658.not_literal_lemma_3_1_at_dim_two`
* `Papers.arxiv_2101_03658.literal_lemma_3_1_false`

## Source correspondence

* `main.tex:803-816` (``): disproved by
  `Papers.arxiv_2101_03658.not_literal_lemma_3_1_at_dim_two` and
  `Papers.arxiv_2101_03658.literal_lemma_3_1_false`.

## Formalization Notes

* `` omits the dependence of $C$ on $p_0$. The repaired theorem for fixed
  $d \ge 2$, $0 < p_0, q < \infty$ is proved in `DaiSampling.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Polynomial Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Zero-set measure zero for nonzero spherical polynomials on `𝕊²` -/

private lemma cos_sin_half_tan {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    let s := Real.tan (t / 2)
    1 + s ^ 2 ≠ 0 ∧
      Real.cos t = (1 - s ^ 2) / (1 + s ^ 2) ∧
      Real.sin t = (2 * s) / (1 + s ^ 2) := by
  intro s
  have hu : t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos : Real.cos (t / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hu).ne'
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  have h1 : 1 + s ^ 2 = (Real.cos (t / 2) ^ 2)⁻¹ := by
    dsimp only [s]
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  refine ⟨hden, ?_, ?_⟩
  · have hcos2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      simpa [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t / 2)
    rw [h1, hcos2]
    dsimp only [s]
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  · have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
    rw [h1, hsin2]
    dsimp only [s]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]

private lemma finite_polar_zero_set {N : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP_deg : P.totalDegree ≤ N) (x₀ : Sphere 2)
    (hx₀ : MvPolynomial.sphereEval P x₀ ≠ 0)
    (θ : sphere (0 : (ℝ ∙ (x₀ : EuclideanSpace ℝ (Fin 3)))ᗮ) 1) :
    {t ∈ Ioo (0 : ℝ) Real.pi |
      MvPolynomial.sphereEval P (Metric.polarSphere x₀ (θ, t)) = 0}.Finite := by
  let E := EuclideanSpace ℝ (Fin 3)
  let R : Fin 3 → Polynomial ℝ := fun i ↦
    Polynomial.C ((x₀ : E) i) * (1 - Polynomial.X ^ 2) +
      Polynomial.C (2 * ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E) i) * Polynomial.X
  let D : Polynomial ℝ := 1 + Polynomial.X ^ 2
  let Q : Polynomial ℝ :=
    ∑ d ∈ P.support,
      Polynomial.C (P.coeff d) * (∏ i : Fin 3, R i ^ d i) *
        D ^ (N - ∑ i : Fin 3, d i)
  have hQ0 : Q.eval 0 = MvPolynomial.sphereEval P x₀ := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_prod, R, D, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_one, mul_zero, add_zero, one_pow]
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_eq']
  have hQ_ne : Q ≠ 0 := by
    intro h
    apply hx₀
    rw [← hQ0, h, Polynomial.eval_zero]
  have hQ_eval : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      Q.eval (Real.tan (t / 2)) =
        (1 + Real.tan (t / 2) ^ 2) ^ N *
          MvPolynomial.sphereEval P (Metric.polarSphere x₀ (θ, t)) := by
    intro t ht
    obtain ⟨hden, hcos_eq, hsin_eq⟩ := cos_sin_half_tan ht.1 ht.2
    set s := Real.tan (t / 2)
    have hD : D.eval s = 1 + s ^ 2 := by simp [D]
    have hR : ∀ i : Fin 3,
        (R i).eval s = (1 + s ^ 2) * (Metric.polarSphere x₀ (θ, t) : E) i := by
      intro i
      simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        Metric.coe_polarSphere, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hcos_eq, hsin_eq]
      field_simp [hden]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_prod, hD]
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsum_le : ∑ i : Fin 3, d i ≤ N := by
      have hle := (MvPolynomial.le_totalDegree hd).trans hP_deg
      simpa [Finsupp.sum_fintype] using hle
    have hprod : ∏ i : Fin 3, (R i).eval s ^ d i =
        (1 + s ^ 2) ^ (∑ i : Fin 3, d i) *
          ∏ i : Fin 3, ((Metric.polarSphere x₀ (θ, t) : E) i) ^ d i := by
      simp_rw [hR, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    calc P.coeff d * ((1 + s ^ 2) ^ (∑ i : Fin 3, d i) *
          ∏ i : Fin 3, ((Metric.polarSphere x₀ (θ, t) : E) i) ^ d i) *
          (1 + s ^ 2) ^ (N - ∑ i : Fin 3, d i)
        = ((1 + s ^ 2) ^ (∑ i : Fin 3, d i) * (1 + s ^ 2) ^ (N - ∑ i : Fin 3, d i)) *
            (P.coeff d * ∏ i : Fin 3, ((Metric.polarSphere x₀ (θ, t) : E) i) ^ d i) := by ring
      _ = (1 + s ^ 2) ^ N *
            (P.coeff d * ∏ i : Fin 3, ((Metric.polarSphere x₀ (θ, t) : E) i) ^ d i) := by
          rw [← pow_add, Nat.add_sub_of_le hsum_le]
  let S : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) Real.pi |
      MvPolynomial.sphereEval P (Metric.polarSphere x₀ (θ, t)) = 0}
  have himg_sub : (fun t : ℝ ↦ Real.tan (t / 2)) '' S ⊆ (Q.roots.toFinset : Set ℝ) := by
    rintro r ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
      Polynomial.IsRoot.def, hQ_eval t ht.1, ht.2, mul_zero]
  have himg_fin : ((fun t : ℝ ↦ Real.tan (t / 2)) '' S).Finite :=
    (Finset.finite_toSet Q.roots.toFinset).subset himg_sub
  have hinj : Set.InjOn (fun t : ℝ ↦ Real.tan (t / 2)) S := by
    intro t₁ ht₁ t₂ ht₂ htan
    have h1 : t₁ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht₁.1.1, Real.pi_pos], by linarith [ht₁.1.2]⟩
    have h2 : t₂ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht₂.1.1, Real.pi_pos], by linarith [ht₂.1.2]⟩
    have hhalf := Real.strictMonoOn_tan.injOn h1 h2 htan
    linarith
  exact Set.Finite.of_finite_image himg_fin hinj

private lemma sphereMeasure_zeroSet_eq_zero {N : ℕ} {g : C(Sphere 2, ℝ)}
    (hg : g ∈ spherePolySubmodule 2 N) (hg0 : g ≠ 0) :
    sphereMeasure 2 {x : Sphere 2 | g x = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Sphere 2, g x₀ ≠ 0 := DFunLike.ne_iff.mp hg0
  obtain ⟨P, hP_deg, hP_eq⟩ := mem_spherePolySubmodule_iff.mp hg
  have hx₀' : MvPolynomial.sphereEval P x₀ ≠ 0 := by rwa [hP_eq]
  let E := EuclideanSpace ℝ (Fin 3)
  let s : Set (Sphere 2) := {x : Sphere 2 | g x = 0}
  have hs_meas : MeasurableSet s := (isClosed_eq g.continuous continuous_const).measurableSet
  have htoSphere : sphereMeasure 2 s = 0 ↔ (volume : Measure E).toSphere s = 0 := by
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure 2,
      smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero]
    have hpos := TauCeti.roundSphereVolume_pos 2
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h hpos.not_ge
      · exact h
  rw [htoSphere, ← lintegral_indicator_one hs_meas]
  have hd_fin : 2 ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [Metric.lintegral_toSphere_eq_lintegral_polar hd_fin x₀ (measurable_one.indicator hs_meas)]
  have hinner : ∀ θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1,
      ∫⁻ t in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Metric.polarSphere x₀ (θ, t)) ∂volume = 0 := by
    intro θ
    have hfin := finite_polar_zero_set hP_deg x₀ hx₀' θ
    have hnull : volume {t ∈ Ioo (0 : ℝ) Real.pi |
        MvPolynomial.sphereEval P (Metric.polarSphere x₀ (θ, t)) = 0} = 0 :=
      hfin.measure_zero volume
    have hae : (fun t : ℝ ↦
        ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Metric.polarSphere x₀ (θ, t))) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) Real.pi)] fun _ ↦ (0 : ℝ≥0∞) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hae_compl : ∀ᵐ t ∂volume,
          t ∉ {t ∈ Ioo (0 : ℝ) Real.pi |
            MvPolynomial.sphereEval P (Metric.polarSphere x₀ (θ, t)) = 0} := by
        rw [ae_iff]
        convert hnull using 2
        ext t
        simp [and_assoc]
      filter_upwards [hae_compl] with t ht htIoo
      have hne : g (Metric.polarSphere x₀ (θ, t)) ≠ 0 := by
        rw [← hP_eq]
        exact fun heq ↦ ht ⟨htIoo, heq⟩
      have hnot_s : Metric.polarSphere x₀ (θ, t) ∉ s := hne
      simp [Set.indicator_of_notMem hnot_s]
    rw [lintegral_congr_ae hae, lintegral_zero]
  refine (lintegral_congr fun θ ↦ hinner θ).trans lintegral_zero

/-! ### 2. Small-exponent `p₀` reverse inequality at `Γ = {e₀}` -/

private lemma exists_small_measure_sublevel {N : ℕ} (h : spherePolySubmodule 2 N)
    (hh : ‖h‖ = 1) :
    ∃ m : ℕ, sphereMeasure 2 {x : Sphere 2 | |(h : C(Sphere 2, ℝ)) x| < 2 / ((m : ℝ) + 1)} <
      (1 / 4 : ℝ≥0∞) := by
  have hh0 : (h : C(Sphere 2, ℝ)) ≠ 0 := by
    intro hzero
    have hn : ‖h‖ = 0 := by
      change ‖(h : C(Sphere 2, ℝ))‖ = 0
      rw [hzero, norm_zero]
    linarith
  have hzero := sphereMeasure_zeroSet_eq_zero h.2 hh0
  let A : ℕ → Set (Sphere 2) := fun m ↦
    {x : Sphere 2 | |(h : C(Sphere 2, ℝ)) x| < 2 / ((m : ℝ) + 1)}
  have hInter : ⋂ m : ℕ, A m = {x : Sphere 2 | (h : C(Sphere 2, ℝ)) x = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, A]
    constructor
    · intro hx
      by_contra hne
      have hpos : 0 < |(h : C(Sphere 2, ℝ)) x| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      have hx_m := hx m
      have hge : 2 / ((m : ℝ) + 1) < |(h : C(Sphere 2, ℝ)) x| := by
        rw [div_lt_iff₀ (by positivity)]
        have hm' : 1 < (|(h : C(Sphere 2, ℝ)) x| / 2) * ((m : ℝ) + 1) := by
          rwa [div_lt_iff₀ (by positivity)] at hm
        linarith
      linarith
    · intro hx m
      rw [hx, abs_zero]
      positivity
  have hAnti : Antitone A := by
    intro m n hmn x hx
    simp only [Set.mem_ofPred_eq, A] at hx ⊢
    refine hx.trans_le ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have hMeas : ∀ m : ℕ, NullMeasurableSet (A m) (sphereMeasure 2) := fun m ↦
    (isOpen_lt (h : C(Sphere 2, ℝ)).continuous.abs continuous_const).measurableSet.nullMeasurableSet
  have hFin : sphereMeasure 2 (A 0) ≠ ⊤ := measure_ne_top _ _
  have htend := tendsto_measure_iInter_atTop hMeas hAnti ⟨0, hFin⟩
  rw [hInter, hzero] at htend
  exact Filter.Eventually.exists (htend (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 4)))

private lemma exists_uniform_pos_exponent (N : ℕ) (e₀ : Sphere 2) :
    ∃ p₀ : ℝ, 0 < p₀ ∧
      ∀ p ∈ spherePolySubmodule 2 N,
        |p e₀| ^ p₀ ≤ (2 : ℝ) * ∫ x : Sphere 2, |p x| ^ p₀ ∂sphereMeasure 2 := by
  classical
  let S : Set (spherePolySubmodule 2 N) := Metric.sphere (0 : spherePolySubmodule 2 N) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : spherePolySubmodule 2 N) 1
  have hm_exists : ∀ h : spherePolySubmodule 2 N, h ∈ S →
      ∃ m : ℕ, sphereMeasure 2
        {x : Sphere 2 | |(h : C(Sphere 2, ℝ)) x| < 2 / ((m : ℝ) + 1)} < (1 / 4 : ℝ≥0∞) := by
    intro h hh
    refine exists_small_measure_sublevel h ?_
    simpa [S] using hh
  let m_of : spherePolySubmodule 2 N → ℕ := fun h ↦
    if hh : h ∈ S then Classical.choose (hm_exists h hh) else 0
  let U : spherePolySubmodule 2 N → Set (spherePolySubmodule 2 N) := fun h ↦
    Metric.ball h (1 / ((m_of h : ℝ) + 1))
  have hU_open : ∀ h ∈ S, IsOpen (U h) := fun _ _ ↦ isOpen_ball
  have hS_cov : S ⊆ ⋃ h ∈ S, U h := by
    intro h hh
    refine Set.mem_iUnion₂.mpr ⟨h, hh, ?_⟩
    simp only [U, mem_ball, dist_self]
    positivity
  obtain ⟨tSet, htS, htFin, htcov⟩ := hS_comp.elim_finite_subcover_image hU_open hS_cov
  let t : Finset (spherePolySubmodule 2 N) := htFin.toFinset
  let p₁ : spherePolySubmodule 2 N := ⟨1, one_mem_spherePolySubmodule 2 N⟩
  have hp₁ : p₁ ∈ S := by
    simp only [S, mem_sphere_zero_iff_norm]
    change ‖(1 : C(Sphere 2, ℝ))‖ = 1
    exact le_antisymm
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp)
      (by simpa using (1 : C(Sphere 2, ℝ)).norm_coe_le_norm e₀)
  have ht_ne : t.Nonempty := by
    obtain ⟨h, hh, _⟩ := Set.mem_iUnion₂.mp (htcov hp₁)
    exact ⟨h, htFin.mem_toFinset.mpr hh⟩
  let δ : ℝ := t.inf' ht_ne (fun h ↦ 1 / ((m_of h : ℝ) + 1))
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro h _
    positivity
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_lt : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left δ (1 / 2)
  let p₀ : ℝ := Real.log (2 / 3) / Real.log δ'
  have hlog23 : Real.log (2 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlogδ' : Real.log δ' < 0 := Real.log_neg hδ'_pos hδ'_lt
  have hp₀_pos : 0 < p₀ := div_pos_of_neg_of_neg hlog23 hlogδ'
  have hδ'_rpow : δ' ^ p₀ = 2 / 3 := by
    rw [Real.rpow_def_of_pos hδ'_pos]
    dsimp only [p₀]
    rw [mul_div_cancel₀ _ hlogδ'.ne, Real.exp_log (by norm_num)]
  have hδ_rpow : (2 / 3 : ℝ) ≤ δ ^ p₀ := by
    rw [← hδ'_rpow]
    exact Real.rpow_le_rpow hδ'_pos.le hδ'_le hp₀_pos.le
  refine ⟨p₀, hp₀_pos, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    simp [Real.zero_rpow hp₀_pos.ne']
  · let pSub : spherePolySubmodule 2 N := ⟨p, hp⟩
    let c : ℝ := ‖pSub‖
    have hc_pos : 0 < c := by
      rw [norm_pos_iff]
      intro hzero
      apply hp0
      exact congrArg Subtype.val hzero
    let g : spherePolySubmodule 2 N := c⁻¹ • pSub
    have hgS : g ∈ S := by
      simp only [S, mem_sphere_zero_iff_norm, g, norm_smul, norm_inv]
      change ‖c‖⁻¹ * c = 1
      rw [Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
    have hg_unit : |((g : C(Sphere 2, ℝ)) e₀)| ^ p₀ ≤
        (2 : ℝ) * ∫ x : Sphere 2, |((g : C(Sphere 2, ℝ)) x)| ^ p₀ ∂sphereMeasure 2 := by
      obtain ⟨h, hhtSet, hgh⟩ := Set.mem_iUnion₂.mp (htcov hgS)
      have hht : h ∈ t := htFin.mem_toFinset.mpr hhtSet
      have hhS : h ∈ S := htS hhtSet
      have hm_lt : sphereMeasure 2
          {x : Sphere 2 | |(h : C(Sphere 2, ℝ)) x| < 2 / ((m_of h : ℝ) + 1)} < (1 / 4 : ℝ≥0∞) := by
        have hspec := Classical.choose_spec (hm_exists h hhS)
        simpa only [m_of, dite_eq_left hhS] using hspec
      have hsub_lt : {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ} ⊆
          {x : Sphere 2 | |(h : C(Sphere 2, ℝ)) x| < 2 / ((m_of h : ℝ) + 1)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have hδ_le : δ ≤ 1 / ((m_of h : ℝ) + 1) := Finset.inf'_le _ hht
        have hdist : dist h g < 1 / ((m_of h : ℝ) + 1) := by
          rw [dist_comm]
          simpa [U, mem_ball] using hgh
        have hpt : |(h : C(Sphere 2, ℝ)) x - (g : C(Sphere 2, ℝ)) x| < 1 / ((m_of h : ℝ) + 1) := by
          refine lt_of_le_of_lt ?_ hdist
          simpa [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using
            ((h : C(Sphere 2, ℝ)) - (g : C(Sphere 2, ℝ))).norm_coe_le_norm x
        calc |(h : C(Sphere 2, ℝ)) x|
            = |(h : C(Sphere 2, ℝ)) x - (g : C(Sphere 2, ℝ)) x + (g : C(Sphere 2, ℝ)) x| := by
              ring_nf
          _ ≤ |(h : C(Sphere 2, ℝ)) x - (g : C(Sphere 2, ℝ)) x| + |(g : C(Sphere 2, ℝ)) x| :=
              abs_add_le _ _
          _ < 1 / ((m_of h : ℝ) + 1) + 1 / ((m_of h : ℝ) + 1) := add_lt_add hpt (hx.trans_le hδ_le)
          _ = 2 / ((m_of h : ℝ) + 1) := by ring
      have hmeas_lt : sphereMeasure 2 {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ} <
          (1 / 4 : ℝ≥0∞) :=
        (measure_mono hsub_lt).trans_lt hm_lt
      let V : Set (Sphere 2) := {x : Sphere 2 | δ ≤ |(g : C(Sphere 2, ℝ)) x|}
      have hV_closed : IsClosed V :=
        isClosed_le continuous_const (g : C(Sphere 2, ℝ)).continuous.abs
      have hV_meas : MeasurableSet V := hV_closed.measurableSet
      have hV_compl : V = {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ}ᶜ := by
        ext x
        simp [V, not_lt]
      have hlt_real : (sphereMeasure 2).real {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ} <
          1 / 4 := by
        rw [Measure.real]
        have hlt_top : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by norm_num
        calc (sphereMeasure 2 {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ}).toReal
            < (1 / 4 : ℝ≥0∞).toReal :=
              ENNReal.toReal_strict_mono hlt_top hmeas_lt
          _ = 1 / 4 := by norm_num
      have hV_real : (3 / 4 : ℝ) ≤ (sphereMeasure 2).real V := by
        have hlt_meas : MeasurableSet {x : Sphere 2 | |(g : C(Sphere 2, ℝ)) x| < δ} :=
          (isOpen_lt (g : C(Sphere 2, ℝ)).continuous.abs continuous_const).measurableSet
        rw [hV_compl, measureReal_compl hlt_meas, probReal_univ]
        linarith
      have hint_g : Integrable (fun x : Sphere 2 ↦ |(g : C(Sphere 2, ℝ)) x| ^ p₀)
          (sphereMeasure 2) :=
        ((g : C(Sphere 2, ℝ)).continuous.abs.rpow_const
          (fun _ ↦ Or.inr hp₀_pos.le)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_ind : Integrable (V.indicator (fun _ ↦ (2 / 3 : ℝ))) (sphereMeasure 2) :=
        (integrable_const (2 / 3 : ℝ)).indicator hV_meas
      have hmono_fn : V.indicator (fun _ ↦ (2 / 3 : ℝ)) ≤
          fun x : Sphere 2 ↦ |(g : C(Sphere 2, ℝ)) x| ^ p₀ := by
        intro x
        by_cases hx : x ∈ V
        · rw [Set.indicator_of_mem hx]
          exact hδ_rpow.trans (Real.rpow_le_rpow hδ_pos.le hx hp₀_pos.le)
        · rw [Set.indicator_of_notMem hx]
          exact Real.rpow_nonneg (abs_nonneg _) _
      have hint_ge :
          (1 / 2 : ℝ) ≤ ∫ x : Sphere 2, |(g : C(Sphere 2, ℝ)) x| ^ p₀ ∂sphereMeasure 2 := by
        calc (1 / 2 : ℝ) = (2 / 3 : ℝ) * (3 / 4 : ℝ) := by norm_num
          _ ≤ (2 / 3 : ℝ) * (sphereMeasure 2).real V := by linarith
          _ = ∫ x : Sphere 2, V.indicator (fun _ ↦ (2 / 3 : ℝ)) x ∂sphereMeasure 2 := by
            rw [integral_indicator_const _ hV_meas, smul_eq_mul, mul_comm]
          _ ≤ ∫ x : Sphere 2, |(g : C(Sphere 2, ℝ)) x| ^ p₀ ∂sphereMeasure 2 :=
            integral_mono hint_ind hint_g hmono_fn
      have hpt_le : |((g : C(Sphere 2, ℝ)) e₀)| ^ p₀ ≤ 1 := by
        have hle1 : |((g : C(Sphere 2, ℝ)) e₀)| ≤ 1 := by
          have hnorm : ‖(g : C(Sphere 2, ℝ))‖ = 1 := by simpa [S] using hgS
          simpa [Real.norm_eq_abs, hnorm] using (g : C(Sphere 2, ℝ)).norm_coe_le_norm e₀
        calc |((g : C(Sphere 2, ℝ)) e₀)| ^ p₀ ≤ (1 : ℝ) ^ p₀ :=
              Real.rpow_le_rpow (abs_nonneg _) hle1 hp₀_pos.le
          _ = 1 := Real.one_rpow p₀
      linarith
    have hp_eq : ∀ x : Sphere 2, p x = c * (g : C(Sphere 2, ℝ)) x := by
      intro x
      have hsmul : c • (g : C(Sphere 2, ℝ)) = p := by
        have h1 : c • g = pSub := by
          simp only [g, smul_inv_smul₀ hc_pos.ne']
        exact congrArg Subtype.val h1
      have hx := DFunLike.congr_fun hsmul x
      simpa [ContinuousMap.smul_apply, smul_eq_mul] using hx.symm
    have hpow_eq : ∀ x : Sphere 2,
        |p x| ^ p₀ = c ^ p₀ * |(g : C(Sphere 2, ℝ)) x| ^ p₀ := by
      intro x
      rw [hp_eq x, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
    simp_rw [hpow_eq, integral_const_mul]
    calc c ^ p₀ * |((g : C(Sphere 2, ℝ)) e₀)| ^ p₀
        ≤ c ^ p₀ * ((2 : ℝ) *
            ∫ x : Sphere 2, |((g : C(Sphere 2, ℝ)) x)| ^ p₀ ∂sphereMeasure 2) :=
          mul_le_mul_of_nonneg_left hg_unit (Real.rpow_nonneg hc_pos.le _)
      _ = (2 : ℝ) * (c ^ p₀ *
            ∫ x : Sphere 2, |((g : C(Sphere 2, ℝ)) x)| ^ p₀ ∂sphereMeasure 2) := by
          ring

/-! ### 3. Refutation of literal Lemma 3.1 -/

private lemma finrank_spherePolySubmodule_dim_two_ge (N : ℕ) :
    N + 1 ≤ Module.finrank ℝ (spherePolySubmodule 2 N) := by
  rw [finrank_spherePolySubmodule_eq_choose (by omega : 2 ≤ 2) N]
  have hchoose : N + 1 ≤ (N + 2).choose 2 := by
    rw [Nat.choose_two_right, show N + 2 - 1 = N + 1 by omega]
    have h1 : 2 * (N + 1) ≤ (N + 2) * (N + 1) := Nat.mul_le_mul_right (N + 1) (by omega)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
  omega

/-- Concrete counterexample on $\mathbb{S}^2$ for any proposed constant $C > 0$: taking
$\Gamma = \{e_0\}$, $\mu \equiv 1$, $C_1 = 2$, $N = \lceil 2C \rceil$, small $p_0 > 0$,
and $f = E_N(e_0, \cdot) \in \Pi_N^2$ falsifies the literal $q = 2$ sampling inequality when
$C$ does not depend on $p_0$. -/
theorem not_literal_lemma_3_1_at_dim_two (C : ℝ) (hC : 0 < C) :
    let e₀ : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let Γ : Finset (Sphere 2) := {e₀}
    let μ : Sphere 2 → ℝ := fun _ ↦ 1
    ∃ (N : ℕ) (p₀ : ℝ), 1 ≤ N ∧ 0 < p₀ ∧
      (∀ ω ∈ Γ, 0 < μ ω) ∧
      (∀ p ∈ spherePolySubmodule 2 N,
        ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤
          (2 : ℝ) * ∫ x : Sphere 2, |p x| ^ p₀ ∂sphereMeasure 2) ∧
      reproducingKernelCont 2 N e₀ ∈ spherePolySubmodule 2 N ∧
      C * (2 : ℝ) * ((N : ℝ) / (N : ℝ)) ^ 2 *
        ∫ y : Sphere 2, |reproducingKernelCont 2 N e₀ y| ^ (2 : ℝ) ∂sphereMeasure 2 <
        ∑ ω ∈ Γ, μ ω * |reproducingKernelCont 2 N e₀ ω| ^ (2 : ℝ) := by
  intro e₀ Γ μ
  let N : ℕ := Nat.ceil (2 * C)
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (by linarith)
  have hN_gt : 2 * C < (N : ℝ) + 1 := by
    have h1 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    dsimp only [N]
    linarith
  obtain ⟨p₀, hp₀, hp₀_ineq⟩ := exists_uniform_pos_exponent N e₀
  refine ⟨N, p₀, hN, hp₀, fun ω _ ↦ by norm_num [μ], ?_, reproducingKernelCont_mem 2 N e₀, ?_⟩
  · intro p hp
    simpa [Γ, μ] using hp₀_ineq p hp
  · let f : C(Sphere 2, ℝ) := reproducingKernelCont 2 N e₀
    set dN : ℝ := (Module.finrank ℝ (spherePolySubmodule 2 N) : ℝ)
    have hdN_pos : 0 < dN := by
      dsimp only [dN]
      exact_mod_cast finrank_spherePolySubmodule_pos 2 N
    have hdN_gt : 2 * C < dN := by
      have hle : (N : ℝ) + 1 ≤ dN := by
        dsimp only [dN]
        exact_mod_cast finrank_spherePolySubmodule_dim_two_ge N
      linarith
    have hfe₀ : f e₀ = dN := by
      simp only [f, reproducingKernelCont_apply, reproducingKernel_self_eq_finrank, dN]
    have hint_f : ∫ y : Sphere 2, |f y| ^ (2 : ℝ) ∂sphereMeasure 2 = dN := by
      have hfun : (fun y : Sphere 2 ↦ |f y| ^ (2 : ℝ)) =
          fun y ↦ f y * reproducingKernel 2 N e₀ y := by
        ext y
        rw [Real.rpow_two, sq_abs, sq]
        congr 1
        dsimp only [f]
        rw [reproducingKernelCont_apply, reproducingKernel_symm]
      rw [hfun, reproducing_property (reproducingKernelCont_mem 2 N e₀) e₀]
      exact hfe₀
    have hlhs : ∑ ω ∈ Γ, μ ω * |f ω| ^ (2 : ℝ) = dN ^ 2 := by
      simp only [Γ, μ, Finset.sum_singleton, one_mul, hfe₀, Real.rpow_two, abs_of_pos hdN_pos]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrhs : C * (2 : ℝ) * ((N : ℝ) / (N : ℝ)) ^ 2 *
        ∫ y : Sphere 2, |f y| ^ (2 : ℝ) ∂sphereMeasure 2 = 2 * C * dN := by
      rw [hint_f, div_self hN_ne, one_pow, mul_one]
      ring
    change C * (2 : ℝ) * ((N : ℝ) / (N : ℝ)) ^ 2 *
        ∫ y : Sphere 2, |f y| ^ (2 : ℝ) ∂sphereMeasure 2 <
        ∑ ω ∈ Γ, μ ω * |f ω| ^ (2 : ℝ)
    rw [hlhs, hrhs, sq]
    exact mul_lt_mul_of_pos_right hdN_gt hdN_pos

/-- Refutation of the literal constant independence claim without $p_0$ dependence: there exists
no constant $C > 0$ depending only on $d$ (at $d = 2$) and $q$ (at $q = 2$) valid uniformly over
all exponents $p_0 > 0$. -/
theorem literal_lemma_3_1_false :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : Finset (Sphere 2)) (μ : Sphere 2 → ℝ),
        (∀ ω ∈ Γ, 0 < μ ω) →
        ∀ (N M : ℕ), 1 ≤ N → N ≤ M →
        ∀ (p₀ C₁ : ℝ), 0 < p₀ → 0 ≤ C₁ →
          (∀ p ∈ spherePolySubmodule 2 N,
            ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤
              C₁ * ∫ x : Sphere 2, |p x| ^ p₀ ∂sphereMeasure 2) →
          ∀ f ∈ spherePolySubmodule 2 M,
            ∑ ω ∈ Γ, μ ω * |f ω| ^ (2 : ℝ) ≤
              C * C₁ * ((M : ℝ) / (N : ℝ)) ^ 2 *
                ∫ y : Sphere 2, |f y| ^ (2 : ℝ) ∂sphereMeasure 2 := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, p₀, hN, hp₀, hμ, hp, hf, hlt⟩ := not_literal_lemma_3_1_at_dim_two C hC
  exact hlt.not_ge
    (h _ _ hμ N N hN le_rfl p₀ (2 : ℝ) hp₀ (by norm_num) hp _ hf)

end Papers.arxiv_2101_03658

end
