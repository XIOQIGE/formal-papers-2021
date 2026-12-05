module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2108_04854.ConditionalLaw
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
public import Papers.arxiv_2108_04854.LikelihoodStationarity
public import Papers.arxiv_2108_04854.Recovery

/-!
# Discrete Random Left-Truncation: Nonparametric Maximum Likelihood Estimation

Sequential stationary uniqueness, empirical marginal and at-risk matching, global maximum
likelihood optimality via Gibbs divergence, hazard/reverse-hazard parameterization invariance,
and a genuine-carrier counterexample establishing necessity of the risk-set overlap condition.

## Main declarations

- **Reconstructed empirical distributions and sequential uniqueness**:
  `empPmf_mem_simplexInteriorParamSet`, `isLeftTruncSupport_empMeasure`,
  `hazardVec_empMeasureX`, `revHazardVec_empMeasureY`, `atRiskProb_empMeasure`,
  `margXCondPmf_empMeasure`, `margYCondPmf_empMeasure`, `isStationaryParam_empPmf`,
  `isStationaryParam_unique_and_overlap`.
- **Global maximum likelihood optimality and overlap necessity**:
  `scaledLogLikelihood_le_empPmf`, `scaledLogLikelihood_eq_empPmf_iff`,
  `sampleLikelihood_le_empPmf`, `sampleLikelihood_eq_empPmf_iff`,
  `thm_mle_hazard_revHazard`, `counterexample_thm_mle_without_overlap`.

## Source correspondence

- `arXiv:2108.04854`, Section 2.3 (``, ``,
  ``, ``, ``) and Appendix B.1
  (``).

## Formalization Notes

Theorem 2.1 (``) requires the empirical risk-set overlap condition
`∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)` in addition to positive empirical
marginals `empFStar` and `empGStar`; see `README.md#formalization-notes`.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2108_04854

private noncomputable def pmfMeasure (s : Finset ℕ) (w : ℕ → ℝ) : Measure ℕ :=
  ∑ z ∈ s, ENNReal.ofReal (w z) • Measure.dirac z

private lemma pmfMeasure_compl_eq_zero (s : Finset ℕ) (w : ℕ → ℝ) :
    pmfMeasure s w (s : Set ℕ)ᶜ = 0 := by
  simp only [pmfMeasure, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun z hz ↦ by
    simp [Measure.dirac_apply' z .of_discrete, show z ∉ (s : Set ℕ)ᶜ by simpa using hz]

private lemma pmfMeasure_real_singleton {s : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ z ∈ s, 0 ≤ w z) (hw_out : ∀ z ∉ s, w z = 0) (u : ℕ) :
    (pmfMeasure s w).real {u} = w u := by
  rw [Measure.real, pmfMeasure]; simp only [sum_apply, smul_apply, smul_eq_mul]
  by_cases hu : u ∈ s
  · rw [Finset.sum_eq_single u (fun z _ hzu ↦ by
      simp [Measure.dirac_apply' z .of_discrete, show z ∉ ({u} : Set ℕ) by simpa using hzu])
      (fun h ↦ absurd hu h)]
    simp [Measure.dirac_apply' u .of_discrete, ENNReal.toReal_ofReal (hw_nn u hu)]
  · rw [hw_out u hu, Finset.sum_eq_zero fun z hz ↦ by
      simp [Measure.dirac_apply' z .of_discrete,
        show z ∉ ({u} : Set ℕ) from fun h ↦ hu (Set.mem_singleton_iff.mp h ▸ hz)]]
    exact ENNReal.toReal_zero

private lemma isProbabilityMeasure_pmfMeasure {s : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ z ∈ s, 0 ≤ w z) (hw_sum : ∑ z ∈ s, w z = 1) :
    IsProbabilityMeasure (pmfMeasure s w) := by
  refine ⟨?_⟩
  simp only [pmfMeasure, sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z hz ↦ hw_nn z hz, hw_sum, ENNReal.ofReal_one]

private lemma pmfMeasure_pair_spec {Δ m ω : ℕ} {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    IsProbabilityMeasure (pmfMeasure (xSupport Δ ω) f) ∧
      IsProbabilityMeasure (pmfMeasure (ySupport Δ m) g) ∧
      IsLeftTruncSupport Δ m ω (pmfMeasure (xSupport Δ ω) f) (pmfMeasure (ySupport Δ m) g) ∧
      pmfX (pmfMeasure (xSupport Δ ω) f) = f ∧ pmfY (pmfMeasure (ySupport Δ m) g) = g := by
  have hp' := hp; simp only [mem_simplexInteriorParamSet] at hp'
  rcases hp' with ⟨hfp, hfo, hfs, hgp, hgo, hgs⟩
  have hf0 := fun u hu ↦ (hfp u hu).le; have hg0 := fun v hv ↦ (hgp v hv).le
  have hX := fun u ↦ pmfMeasure_real_singleton hf0 hfo u
  have hY := fun v ↦ pmfMeasure_real_singleton hg0 hgo v
  refine ⟨isProbabilityMeasure_pmfMeasure hf0 hfs, isProbabilityMeasure_pmfMeasure hg0 hgs,
    isLeftTruncSupport_iff.mpr ⟨hm, hm_le, pmfMeasure_compl_eq_zero _ _,
      pmfMeasure_compl_eq_zero _ _, ?_, ?_, ?_, ?_⟩,
    funext fun u ↦ by rw [pmfX_def, hX], funext fun v ↦ by rw [pmfY_def, hY]⟩
  · rw [hX]; exact hfp _ (mem_xSupport.mpr ⟨le_rfl, by omega⟩)
  · rw [hX]; exact hfp _ (mem_xSupport.mpr ⟨by omega, le_rfl⟩)
  · rw [hY]; exact hgp _ (mem_ySupport.mpr ⟨le_rfl, by omega⟩)
  · rw [hY]; exact hgp _ (mem_ySupport.mpr ⟨by omega, le_rfl⟩)

section EmpRegularity

variable {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}

private lemma empAtRisk_pos_of_empFStar_pos (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u) {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    0 < empAtRisk obs x := by
  linarith [empAtRisk_sub_empFStar hobs x, hf_emp x hx, empJointAtRisk_nonneg obs x (x + 1)]

private lemma empHazard_top_eq_one (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u) (hm : 0 < m) (hm_le : Δ + m ≤ ω) :
    empHazard obs ω = 1 := by
  rw [empHazard_def, empAtRisk_top_eq_empFStar hobs]
  exact div_self (hf_emp ω (mem_xSupport.mpr ⟨by omega, le_rfl⟩)).ne'

private lemma empRevHazard_bot_eq_one (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v) (hm : 0 < m) :
    empRevHazard obs (Δ + 1) = 1 := by
  rw [empRevHazard_def, empAtRisk_bot_eq_empGStar hobs]
  exact div_self (hg_emp (Δ + 1) (mem_ySupport.mpr ⟨le_rfl, by omega⟩)).ne'

private lemma one_sub_empHazard_pos (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {k : ℕ} (hk : k ∈ Finset.Ico (Δ + 1) ω) : 0 < 1 - empHazard obs k := by
  have hk_s : k ∈ xSupport Δ ω := by simp only [Finset.mem_Ico, mem_xSupport] at hk ⊢; omega
  have hC := empAtRisk_pos_of_empFStar_pos hobs hf_emp hk_s
  rw [show 1 - empHazard obs k = empJointAtRisk obs k (k + 1) / empAtRisk obs k by
    rw [empHazard_def, ← empAtRisk_sub_empFStar hobs k]; field_simp]
  exact div_pos (hoverlap k hk) hC

private lemma one_sub_empRevHazard_pos (hm_le : Δ + m ≤ ω) (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {k : ℕ} (hk : k ∈ yTestSupport Δ m) : 0 < 1 - empRevHazard obs k := by
  have hk_mem := mem_yTestSupport.mp hk
  have hC := empAtRisk_pos_of_empFStar_pos hobs hf_emp
    (mem_xSupport.mpr ⟨by omega, hk_mem.2.trans hm_le⟩)
  rw [show 1 - empRevHazard obs k = empJointAtRisk obs (k - 1) k / empAtRisk obs k by
    rw [empRevHazard_def, ← empAtRisk_sub_empGStar hobs (by omega : 1 ≤ k)]; field_simp]
  exact div_pos (by
    simpa [show k - 1 + 1 = k by omega] using hoverlap (k - 1) (by simp; omega)) hC

/-- Under positive empirical conditional marginals and the risk-set overlap condition,
`(empPmfX Δ ω obs, empPmfY Δ m obs)` lies in `simplexInteriorParamSet Δ m ω`. -/
theorem empPmf_mem_simplexInteriorParamSet (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    (empPmfX Δ ω obs, empPmfY Δ m obs) ∈ simplexInteriorParamSet Δ m ω := by
  simp only [mem_simplexInteriorParamSet]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ by simp [empPmfX_def, hu], ?_,
    fun v hv ↦ ?_, fun v hv ↦ by simp [empPmfY_def, hv], ?_⟩
  · rw [empPmfX_def, ite_eq_left hu, empHazard_def]
    exact mul_pos (div_pos (hf_emp u hu) (empAtRisk_pos_of_empFStar_pos hobs hf_emp hu))
      (Finset.prod_pos fun k hk ↦ one_sub_empHazard_pos hobs hf_emp hoverlap
        (by simp only [Finset.mem_Ico, mem_xSupport] at hk hu ⊢; omega))
  · have hIco : xSupport Δ ω = Finset.Ico (Δ + 1) (ω + 1) := by
      ext u; simp only [mem_xSupport, Finset.mem_Ico]; omega
    have h1 := one_sub_sum_empPmfX (Δ := Δ) (ω := ω) obs (le_rfl : ω + 1 ≤ ω + 1)
    have hprod0 : ∏ k ∈ Finset.Ico (Δ + 1) (ω + 1), (1 - empHazard obs k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self ω⟩)
        (by rw [empHazard_top_eq_one hobs hf_emp hm hm_le, sub_self])
    rw [hIco]; linarith
  · rw [empPmfY_def, ite_eq_left hv, empRevHazard_def]
    exact mul_pos (div_pos (hg_emp v hv)
        (empAtRisk_pos_of_empFStar_pos hobs hf_emp (ySupport_subset_xSupport hm_le hv)))
      (Finset.prod_pos fun k hk ↦ one_sub_empRevHazard_pos hm_le hobs hf_emp hoverlap
        (by simp only [Finset.mem_Ioc, mem_ySupport, mem_yTestSupport] at hk hv ⊢; omega))
  · have hIoc : ySupport Δ m = Finset.Ioc Δ (Δ + m) := by
      ext v; simp only [mem_ySupport, Finset.mem_Ioc]; omega
    have h1 := one_sub_sum_empPmfY (m := m) obs (le_rfl : Δ ≤ Δ)
    have hprod0 : ∏ k ∈ Finset.Ioc Δ (Δ + m), (1 - empRevHazard obs k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self Δ, by omega⟩)
        (by rw [empRevHazard_bot_eq_one hobs hg_emp hm, sub_self])
    rw [hIoc]; linarith

private lemma empMeasure_pair_spec (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    IsProbabilityMeasure (empMeasureX Δ ω obs) ∧ IsProbabilityMeasure (empMeasureY Δ m obs) ∧
      IsLeftTruncSupport Δ m ω (empMeasureX Δ ω obs) (empMeasureY Δ m obs) ∧
      pmfX (empMeasureX Δ ω obs) = empPmfX Δ ω obs ∧
      pmfY (empMeasureY Δ m obs) = empPmfY Δ m obs := by
  rw [empMeasureX_def, empMeasureY_def]
  exact pmfMeasure_pair_spec hm hm_le
    (empPmf_mem_simplexInteriorParamSet hm hm_le hobs hf_emp hg_emp hoverlap)

/-- Under sample regularity and overlap, `empMeasureX Δ ω obs` is a probability measure. -/
lemma isProbabilityMeasure_empMeasureX (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    IsProbabilityMeasure (empMeasureX Δ ω obs) :=
  (empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap).1

/-- Under sample regularity and overlap, `empMeasureY Δ m obs` is a probability measure. -/
lemma isProbabilityMeasure_empMeasureY (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    IsProbabilityMeasure (empMeasureY Δ m obs) :=
  (empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap).2.1

/-- Under sample regularity and overlap, `(empMeasureX, empMeasureY)` satisfies
`IsLeftTruncSupport Δ m ω`. -/
theorem isLeftTruncSupport_empMeasure (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    IsLeftTruncSupport Δ m ω (empMeasureX Δ ω obs) (empMeasureY Δ m obs) :=
  (empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap).2.2.1

/-- Under sample regularity and overlap, `pmfX (empMeasureX Δ ω obs)` equals `empPmfX Δ ω obs`. -/
lemma pmfX_empMeasureX (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) (u : ℕ) :
    pmfX (empMeasureX Δ ω obs) u = empPmfX Δ ω obs u :=
  congrFun (empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap).2.2.2.1 u

/-- Under sample regularity and overlap, `pmfY (empMeasureY Δ m obs)` equals `empPmfY Δ m obs`. -/
lemma pmfY_empMeasureY (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) (v : ℕ) :
    pmfY (empMeasureY Δ m obs) v = empPmfY Δ m obs v :=
  congrFun (empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap).2.2.2.2 v

/-- Under sample regularity and overlap, `hazardRate (empMeasureX Δ ω obs)` equals `empHazard obs`
on `xSupport Δ ω`. -/
lemma hazardRate_empMeasureX (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {u : ℕ} (hu : u ∈ xSupport Δ ω) :
    hazardRate (empMeasureX Δ ω obs) u = empHazard obs u := by
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, hpx, _⟩
  rw [hazardRate_eq_pmfX_div_one_sub_sum hsupp hu, hpx,
    one_sub_sum_empPmfX obs ((mem_xSupport.mp hu).2.trans (Nat.le_succ ω)), empPmfX_def,
    ite_eq_left hu]
  exact mul_div_cancel_right₀ _ (Finset.prod_pos fun k hk ↦ one_sub_empHazard_pos hobs hf_emp
    hoverlap (by simp only [Finset.mem_Ico, mem_xSupport] at hk hu ⊢; omega)).ne'

/-- Under sample regularity and overlap, `revHazardRate (empMeasureY Δ m obs)` equals
`empRevHazard obs` on `ySupport Δ m`. -/
lemma revHazardRate_empMeasureY (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {v : ℕ} (hv : v ∈ ySupport Δ m) :
    revHazardRate (empMeasureY Δ m obs) v = empRevHazard obs v := by
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, _, hpy⟩
  rw [revHazardRate_eq_pmfY_div_one_sub_sum hsupp hv, hpy,
    one_sub_sum_empPmfY obs (by have := (mem_ySupport.mp hv).1; omega), empPmfY_def,
    ite_eq_left hv]
  exact mul_div_cancel_right₀ _ (Finset.prod_pos fun k hk ↦ one_sub_empRevHazard_pos hm_le hobs
    hf_emp hoverlap
    (by simp only [Finset.mem_Ioc, mem_ySupport, mem_yTestSupport] at hk hv ⊢; omega)).ne'

/-- Under sample regularity and overlap, `hazardVec` of `empMeasureX` equals `empHazardVec`. -/
theorem hazardVec_empMeasureX (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    hazardVec Δ ω (empMeasureX Δ ω obs) = empHazardVec Δ ω obs := by
  ext x; rw [hazardVec_apply, empHazardVec_apply,
    hazardRate_empMeasureX hm hm_le hobs hf_emp hg_emp hoverlap x.2]
  by_cases hx : x.1 = ω
  · rw [ite_eq_left hx, hx, empHazard_top_eq_one hobs hf_emp hm hm_le]
  · rw [ite_eq_right hx]

/-- Under sample regularity and overlap, `revHazardVec` of `empMeasureY` equals
`empRevHazardVec`. -/
theorem revHazardVec_empMeasureY (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    revHazardVec Δ m (empMeasureY Δ m obs) = empRevHazardVec Δ m obs := by
  ext y; rw [revHazardVec_apply, empRevHazardVec_apply,
    revHazardRate_empMeasureY hm hm_le hobs hf_emp hg_emp hoverlap y.2]
  by_cases hy : y.1 = Δ + 1
  · rw [ite_eq_left hy, hy, empRevHazard_bot_eq_one hobs hg_emp hm]
  · rw [ite_eq_right hy]

private lemma cdfY_eq_one_of_ge {μX μY : Measure ℕ} [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {z : ℕ} (hz : Δ + m ≤ z) : cdfY μY z = 1 := by
  refine le_antisymm
    (by rw [cdfY_def, ← probReal_univ (μ := μY)]; exact measureReal_mono (by simp)) ?_
  rw [← cdfY_top h, cdfY_def, cdfY_def]
  exact measureReal_mono fun k hk ↦ by simp only [Set.mem_Iic] at hk ⊢; omega

private lemma empGStar_eq_zero_of_notMem (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    {y : ℕ} (hy : y ∉ ySupport Δ m) : empGStar obs y = 0 := by
  have hall : ∀ i : Fin n, (obs i).2 ≠ y := fun i h ↦
    hy (h ▸ mem_ySupport.mpr (mem_trapezoid.mp (hobs i)).2.1)
  simp [empGStar_def, hall]

private lemma empAtRisk_ratio_const (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    ∀ x ∈ xSupport Δ ω,
      cdfY (empMeasureY Δ m obs) x * tailX (empMeasureX Δ ω obs) x / empAtRisk obs x =
        cdfY (empMeasureY Δ m obs) (Δ + 1) * tailX (empMeasureX Δ ω obs) (Δ + 1) /
          empAtRisk obs (Δ + 1) := by
  let μXh := empMeasureX Δ ω obs; let μYh := empMeasureY Δ m obs
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, _, _⟩
  have hstep : ∀ x, Δ + 1 ≤ x → x < ω →
      cdfY μYh (x + 1) * tailX μXh (x + 1) / empAtRisk obs (x + 1) =
        cdfY μYh x * tailX μXh x / empAtRisk obs x := fun x hx₁ hx₂ ↦ by
    have hCx := (empAtRisk_pos_of_empFStar_pos hobs hf_emp (mem_xSupport.mpr ⟨hx₁, hx₂.le⟩)).ne'
    have hCx1 :=
      (empAtRisk_pos_of_empFStar_pos hobs hf_emp (mem_xSupport.mpr ⟨by omega, hx₂⟩)).ne'
    have hT :
        tailX μXh (x + 1) = tailX μXh x * (empJointAtRisk obs x (x + 1) / empAtRisk obs x) := by
      have h1 := tailX_add_one_add_pmfX (μX := μXh) x
      have h2 := hazardRate_empMeasureX hm hm_le hobs hf_emp hg_emp hoverlap
        (mem_xSupport.mpr ⟨hx₁, hx₂.le⟩)
      rw [hazardRate_def, empHazard_def] at h2
      rw [show tailX μXh (x + 1) = tailX μXh x - pmfX μXh x by linarith,
        (div_eq_iff (hsupp.tailX_pos hx₂.le).ne').mp h2, ← empAtRisk_sub_empFStar hobs x]
      field_simp; ring
    have hsub := empAtRisk_sub_empGStar hobs (y := x + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsub
    by_cases hxm : x + 1 ≤ Δ + m
    · have h1 := cdfY_sub_one_add_pmfY (μY := μYh) (y := x + 1) (by omega)
      have h2 := revHazardRate_empMeasureY hm hm_le hobs hf_emp hg_emp hoverlap
        (mem_ySupport.mpr ⟨by omega, hxm⟩)
      rw [revHazardRate_def, empRevHazard_def] at h2; simp only [Nat.add_sub_cancel] at h1
      have hG : cdfY μYh x =
          cdfY μYh (x + 1) * (empJointAtRisk obs x (x + 1) / empAtRisk obs (x + 1)) := by
        rw [show cdfY μYh x = cdfY μYh (x + 1) - pmfY μYh (x + 1) by linarith,
          (div_eq_iff (hsupp.cdfY_pos (by omega)).ne').mp h2, ← hsub]; field_simp; ring
      rw [hT, hG]; field_simp
    · have hy_out : x + 1 ∉ ySupport Δ m := by rw [mem_ySupport]; omega
      simp only [empGStar_eq_zero_of_notMem hobs hy_out, sub_zero] at hsub
      rw [cdfY_eq_one_of_ge hsupp (by omega), cdfY_eq_one_of_ge hsupp (by omega), hT, ← hsub]
      field_simp
  suffices ∀ d, Δ + 1 + d ≤ ω →
      cdfY μYh (Δ + 1 + d) * tailX μXh (Δ + 1 + d) / empAtRisk obs (Δ + 1 + d) =
        cdfY μYh (Δ + 1) * tailX μXh (Δ + 1) / empAtRisk obs (Δ + 1) from fun x hx ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_xSupport.mp hx).1
    exact this d (mem_xSupport.mp hx).2
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih => intro hd; rw [Nat.add_succ, hstep _ (by omega) (by omega), ih (by omega)]

/-- Under sample regularity and overlap, `atRiskProb` of `(empMeasureX, empMeasureY)` equals
`empAtRisk` on `xSupport Δ ω`. -/
theorem atRiskProb_empMeasure (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    atRiskProb (empMeasureX Δ ω obs) (empMeasureY Δ m obs) x = empAtRisk obs x := by
  let μXh := empMeasureX Δ ω obs; let μYh := empMeasureY Δ m obs
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, _, _⟩
  let c := cdfY μYh (Δ + 1) * tailX μXh (Δ + 1) / empAtRisk obs (Δ + 1)
  have hprod_eq : ∀ z ∈ xSupport Δ ω, cdfY μYh z * tailX μXh z = c * empAtRisk obs z :=
    fun z hz ↦ (div_eq_iff (empAtRisk_pos_of_empFStar_pos hobs hf_emp hz).ne').mp
      (empAtRisk_ratio_const hm hm_le hobs hf_emp hg_emp hoverlap z hz)
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    exact (hf_emp (Δ + 1) (mem_xSupport.mpr ⟨le_rfl, by omega⟩)).ne' (by simp [empFStar_def])
  have hc_eq : truncProb μXh μYh = c := by
    rw [truncProb_eq_sum_pmfX_cdfY hsupp]
    have hterm : ∀ u ∈ xSupport Δ ω, pmfX μXh u * cdfY μYh u = c * empFStar obs u := fun u hu ↦ by
      have hTu := (hsupp.tailX_pos (mem_xSupport.mp hu).2).ne'
      have hCu := (empAtRisk_pos_of_empFStar_pos hobs hf_emp hu).ne'
      have hhaz := hazardRate_empMeasureX hm hm_le hobs hf_emp hg_emp hoverlap hu
      rw [hazardRate_def, empHazard_def] at hhaz
      rw [(div_eq_iff hTu).mp hhaz, mul_assoc, mul_comm (tailX μXh u), hprod_eq u hu]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_xSupport_empFStar hn hobs, mul_one]
  rw [atRiskProb_eq, hprod_eq x hx, hc_eq]
  exact mul_div_cancel_left₀ _ (hc_eq ▸ (truncProb_pos hsupp).ne')

/-- Under sample regularity and overlap, `margXCondPmf` of `(empMeasureX, empMeasureY)` equals
`empFStar` on `xSupport Δ ω`. -/
theorem margXCondPmf_empMeasure (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {u : ℕ} (hu : u ∈ xSupport Δ ω) :
    margXCondPmf (empMeasureX Δ ω obs) (empMeasureY Δ m obs) u = empFStar obs u := by
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, _, _⟩
  have hhaz := hazardRate_eq_margXCondPmf_div_atRiskProb hsupp hu
  rw [hazardRate_empMeasureX hm hm_le hobs hf_emp hg_emp hoverlap hu,
    atRiskProb_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hu, empHazard_def] at hhaz
  exact ((div_left_inj₀ (empAtRisk_pos_of_empFStar_pos hobs hf_emp hu).ne').mp hhaz).symm

/-- Under sample regularity and overlap, `margYCondPmf` of `(empMeasureX, empMeasureY)` equals
`empGStar` on `ySupport Δ m`. -/
theorem margYCondPmf_empMeasure (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    {v : ℕ} (hv : v ∈ ySupport Δ m) :
    margYCondPmf (empMeasureX Δ ω obs) (empMeasureY Δ m obs) v = empGStar obs v := by
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap with ⟨_, _, hsupp, _, _⟩
  have hv_x : v ∈ xSupport Δ ω := ySupport_subset_xSupport hm_le hv
  have hrev := revHazardRate_eq_margYCondPmf_div_atRiskProb hsupp hv
  rw [revHazardRate_empMeasureY hm hm_le hobs hf_emp hg_emp hoverlap hv,
    atRiskProb_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hv_x, empRevHazard_def] at hrev
  exact ((div_left_inj₀ (empAtRisk_pos_of_empFStar_pos hobs hf_emp hv_x).ne').mp hrev).symm

/-- Under sample regularity and overlap, `(empPmfX Δ ω obs, empPmfY Δ m obs)` satisfies
`IsStationaryParam`. -/
theorem isStationaryParam_empPmf (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    IsStationaryParam Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) := by
  have hp' := empPmf_mem_simplexInteriorParamSet hm hm_le hobs hf_emp hg_emp hoverlap
  have hp := mem_simplexInteriorParamSet.mp hp'
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap
    with ⟨_, _, hsupp, hpmfX, hpmfY⟩
  have hα_eq : paramTruncProb Δ m ω (empPmfX Δ ω obs) (empPmfY Δ m obs) =
      truncProb (empMeasureX Δ ω obs) (empMeasureY Δ m obs) := by
    rw [truncProb_eq_paramTruncProb hsupp, hpmfX, hpmfY]
  have hα0 := (truncProb_pos hsupp).ne'
  rw [isStationaryParam_iff hm hm_le hobs]
  refine ⟨hp', fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← margXCondPmf_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hu, margXCondPmf_eq,
      hpmfX, hα_eq, cdfY_def, hsupp.measureReal_eq_sum_pmfY (Set.Iic u), hpmfY,
      show (∑ v ∈ ySupport Δ m, (Set.Iic u).indicator (empPmfY Δ m obs) v) =
        ∑ v ∈ ySupport Δ m with v ≤ u, empPmfY Δ m obs v from by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ ↦ by by_cases hvu : v ≤ u <;> simp [hvu]]
    have hfu := (hp.1 u hu).ne'; field_simp; ring
  · rw [← margYCondPmf_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hv, margYCondPmf_eq,
      hpmfY, hα_eq, tailX_def, hsupp.measureReal_eq_sum_pmfX (Set.Ici v), hpmfX,
      show (∑ u ∈ xSupport Δ ω, (Set.Ici v).indicator (empPmfX Δ ω obs) u) =
        ∑ u ∈ xSupport Δ ω with v ≤ u, empPmfX Δ ω obs u from by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ ↦ by by_cases hvu : v ≤ u <;> simp [hvu]]
    have hgv := (hp.2.2.2.1 v hv).ne'; field_simp; ring

private lemma pmf_eq_empPmf_of_hazard_eq {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (hsupp : IsLeftTruncSupport Δ m ω μX μY)
    (hhaz : ∀ x ∈ xSupport Δ ω, hazardRate μX x = empHazard obs x)
    (hrev : ∀ y ∈ ySupport Δ m, revHazardRate μY y = empRevHazard obs y) :
    pmfX μX = empPmfX Δ ω obs ∧ pmfY μY = empPmfY Δ m obs := by
  refine ⟨funext fun u ↦ ?_, funext fun v ↦ ?_⟩
  · by_cases hu : u ∈ xSupport Δ ω
    · rw [pmfX_eq_hazardRate_mul_prod hsupp hu, empPmfX_def, ite_eq_left hu, hhaz u hu]
      exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
        rw [hhaz k (by simp only [Finset.mem_Ico, mem_xSupport] at hk hu ⊢; omega)])
    · rw [hsupp.pmfX_eq_zero_of_notMem hu, empPmfX_def, ite_eq_right hu]
  · by_cases hv : v ∈ ySupport Δ m
    · rw [pmfY_eq_revHazardRate_mul_prod hsupp hv, empPmfY_def, ite_eq_left hv, hrev v hv]
      exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
        rw [hrev k (by simp only [Finset.mem_Ioc, mem_ySupport] at hk hv ⊢; omega)])
    · rw [hsupp.pmfY_eq_zero_of_notMem hv, empPmfY_def, ite_eq_right hv]

end EmpRegularity

/-- **Sequential uniqueness and necessity of risk-set overlap**: if any interior pair
`(f, g) ∈ simplexInteriorParamSet Δ m ω` satisfies `IsStationaryParam Δ m ω obs f g`, then
risk-set overlap `∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)` holds AND
`(f, g) = (empPmfX Δ ω obs, empPmfY Δ m obs)`. -/
theorem isStationaryParam_unique_and_overlap {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} {f g : ℕ → ℝ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hstat : IsStationaryParam Δ m ω obs f g) :
    (∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) ∧
      f = empPmfX Δ ω obs ∧ g = empPmfY Δ m obs := by
  rw [isStationaryParam_iff hm hm_le hobs] at hstat
  rcases hstat with ⟨hp_orig, hstat_f, hstat_g⟩
  have hp := hp_orig; simp only [mem_simplexInteriorParamSet] at hp
  rcases hp with ⟨hf_pos, _, _, hg_pos, _, _⟩
  let μX := pmfMeasure (xSupport Δ ω) f; let μY := pmfMeasure (ySupport Δ m) g
  rcases pmfMeasure_pair_spec hm hm_le hp_orig with ⟨_, _, hsupp, hpmfX, hpmfY⟩
  have hα_eq : truncProb μX μY = paramTruncProb Δ m ω f g := by
    rw [truncProb_eq_paramTruncProb hsupp, hpmfX, hpmfY]
  have hα0 := hα_eq ▸ (truncProb_pos hsupp).ne'
  have hmargX : ∀ u ∈ xSupport Δ ω, margXCondPmf μX μY u = empFStar obs u := fun u hu ↦ by
    have hfu := (hf_pos u hu).ne'
    have hcdf : cdfY μY u = ∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v := by
      rw [cdfY_def, hsupp.measureReal_eq_sum_pmfY (Set.Iic u), Finset.sum_filter, hpmfY]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hvu : v ≤ u <;> simp [hvu]
    rw [margXCondPmf_eq, hpmfX, hcdf, hα_eq]
    have hst := sub_eq_zero.mp (hstat_f u hu); field_simp at hst ⊢; linarith
  have hmargY_all : ∀ v, margYCondPmf μX μY v = empGStar obs v := fun v ↦ by
    by_cases hv : v ∈ ySupport Δ m
    · have hgv := (hg_pos v hv).ne'
      have htail : tailX μX v = ∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u := by
        rw [tailX_def, hsupp.measureReal_eq_sum_pmfX (Set.Ici v), Finset.sum_filter, hpmfX]
        exact Finset.sum_congr rfl fun u _ ↦ by by_cases hvu : v ≤ u <;> simp [hvu]
      rw [margYCondPmf_eq, hpmfY, htail, hα_eq]
      have hst := sub_eq_zero.mp (hstat_g v hv); field_simp at hst ⊢; linarith
    · rw [margYCondPmf_eq, hsupp.pmfY_eq_zero_of_notMem hv, zero_mul, zero_div,
        empGStar_eq_zero_of_notMem hobs hv]
  have hatRisk : ∀ x ∈ xSupport Δ ω, atRiskProb μX μY x = empAtRisk obs x := by
    suffices ∀ d, Δ + 1 + d ≤ ω → atRiskProb μX μY (Δ + 1 + d) = empAtRisk obs (Δ + 1 + d) from
      fun x hx ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_xSupport.mp hx).1
        exact this d (mem_xSupport.mp hx).2
    intro d; induction d with
    | zero => intro _; rw [Nat.add_zero, atRiskProb_bot_eq_margYCondPmf hsupp,
        empAtRisk_bot_eq_empGStar hobs, hmargY_all]
    | succ d ih =>
      intro hd
      have h2 := atRiskProb_sub_margYCondPmf (μX := μX) (μY := μY) (y := Δ + 1 + d + 1) (by omega)
      have h4 := empAtRisk_sub_empGStar hobs (y := Δ + 1 + d + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2 h4; rw [Nat.add_succ]
      linarith [ih (by omega), atRiskProb_sub_margXCondPmf (μX := μX) (μY := μY) (Δ + 1 + d),
        empAtRisk_sub_empFStar hobs (Δ + 1 + d),
        hmargX (Δ + 1 + d) (mem_xSupport.mpr ⟨by omega, by omega⟩), hmargY_all (Δ + 1 + d + 1)]
  have hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1) := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp hk
    have hk_s : k ∈ xSupport Δ ω := mem_xSupport.mpr ⟨hk_mem.1, hk_mem.2.le⟩
    rw [← empAtRisk_sub_empFStar hobs k, ← hatRisk k hk_s, ← hmargX k hk_s,
      atRiskProb_sub_margXCondPmf]
    exact jointAtRiskProb_succ_pos hsupp hk_s hk_mem.2
  have hpmf_eq := pmf_eq_empPmf_of_hazard_eq hsupp
    (fun x hx ↦ by rw [hazardRate_eq_margXCondPmf_div_atRiskProb hsupp hx, hmargX x hx,
      hatRisk x hx, empHazard_def])
    (fun y hy ↦ by rw [revHazardRate_eq_margYCondPmf_div_atRiskProb hsupp hy, hmargY_all y,
      hatRisk y (ySupport_subset_xSupport hm_le hy), empRevHazard_def])
  exact ⟨hoverlap, hpmfX ▸ hpmf_eq.1, hpmfY ▸ hpmf_eq.2⟩

/-! ### Global maximum likelihood optimality (``) -/

section GlobalMLE

variable {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}

private lemma scaledLogLikelihood_sub_le_and_eq {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    (scaledLogLikelihood Δ m ω obs f g ≤
        scaledLogLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs)) ∧
      (scaledLogLikelihood Δ m ω obs f g =
          scaledLogLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) →
        f = empPmfX Δ ω obs ∧ g = empPmfY Δ m obs) := by
  let μXh := empMeasureX Δ ω obs; let μYh := empMeasureY Δ m obs
  have hp_emp := empPmf_mem_simplexInteriorParamSet hm hm_le hobs hf_emp hg_emp hoverlap
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap
    with ⟨_, _, hsupp_h, hpxh, hpyh⟩
  rcases pmfMeasure_pair_spec hm hm_le hp with ⟨_, _, hsupp, hpx, hpy⟩
  have hpos : ∀ {f' g' : ℕ → ℝ} (hp0 : (f', g') ∈ simplexInteriorParamSet Δ m ω) {p : ℕ × ℕ},
      p ∈ trapezoid Δ m ω → 0 < jointCondPmf
        (pmfMeasure (xSupport Δ ω) f') (pmfMeasure (ySupport Δ m) g') p.1 p.2 := by
    intro f' g' hp0 p hp_tr
    have hp0' := hp0; simp only [mem_simplexInteriorParamSet] at hp0
    rcases pmfMeasure_pair_spec hm hm_le hp0' with ⟨_, _, hs', hpx', hpy'⟩
    have htr := mem_trapezoid.mp hp_tr
    rw [jointCondPmf_of_le htr.2.2, hpx', hpy']
    exact div_pos (mul_pos (hp0.1 _ (mem_xSupport.mpr htr.1))
      (hp0.2.2.2.1 _ (mem_ySupport.mpr htr.2.1))) (truncProb_pos hs')
  have hsum_log : ∀ {f' g' : ℕ → ℝ} (hp0 : (f', g') ∈ simplexInteriorParamSet Δ m ω),
      scaledLogLikelihood Δ m ω obs f' g' = ∑ p ∈ trapezoid Δ m ω,
        jointCondPmf μXh μYh p.1 p.2 * Real.log (jointCondPmf
          (pmfMeasure (xSupport Δ ω) f') (pmfMeasure (ySupport Δ m) g') p.1 p.2) := by
    intro f' g' hp0
    let μX' := pmfMeasure (xSupport Δ ω) f'; let μY' := pmfMeasure (ySupport Δ m) g'
    have hp0' := hp0; simp only [mem_simplexInteriorParamSet] at hp0
    rcases pmfMeasure_pair_spec hm hm_le hp0' with ⟨_, _, hs', hpx', hpy'⟩
    have hα : truncProb μX' μY' = paramTruncProb Δ m ω f' g' := by
      rw [truncProb_eq_paramTruncProb hs', hpx', hpy']
    have htr_prod : ∀ ψ : ℕ × ℕ → ℝ,
        ∑ p ∈ trapezoid Δ m ω, jointCondPmf μXh μYh p.1 p.2 * ψ p =
        ∑ p ∈ xSupport Δ ω ×ˢ ySupport Δ m, jointCondPmf μXh μYh p.1 p.2 * ψ p := fun ψ ↦ by
      rw [trapezoid_def, Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases hvu : p.2 ≤ p.1
        · simp [hvu]
        · simp [hvu, jointCondPmf_of_lt μXh μYh (lt_of_not_ge hvu)]
    have hlog : ∀ p ∈ trapezoid Δ m ω, jointCondPmf μXh μYh p.1 p.2 *
        Real.log (jointCondPmf μX' μY' p.1 p.2) =
        jointCondPmf μXh μYh p.1 p.2 * (-Real.log (paramTruncProb Δ m ω f' g')) +
          jointCondPmf μXh μYh p.1 p.2 * Real.log (f' p.1) +
          jointCondPmf μXh μYh p.1 p.2 * Real.log (g' p.2) := fun p hp_tr ↦ by
      have htr := mem_trapezoid.mp hp_tr
      have hf1 := hp0.1 p.1 (mem_xSupport.mpr htr.1)
      have hg1 := hp0.2.2.2.1 p.2 (mem_ySupport.mpr htr.2.1)
      rw [jointCondPmf_of_le (μX := μX') (μY := μY') htr.2.2, hpx', hpy', hα,
        Real.log_div (mul_pos hf1 hg1).ne' (hα ▸ truncProb_pos hs').ne',
        Real.log_mul hf1.ne' hg1.ne']; ring
    rw [Finset.sum_congr rfl hlog, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_trapezoid_jointCondPmf hsupp_h, one_mul,
      htr_prod (fun p ↦ Real.log (f' p.1)), htr_prod (fun p ↦ Real.log (g' p.2)),
      scaledLogLikelihood_eq_marginals hobs]
    congr 1
    · congr 1; rw [Finset.sum_product]; exact Finset.sum_congr rfl fun u hu ↦ by
        rw [← margXCondPmf_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hu,
          margXCondPmf_eq_sum_ySupport hsupp_h, Finset.sum_mul]
    · rw [Finset.sum_product, Finset.sum_comm]; exact Finset.sum_congr rfl fun v hv ↦ by
        rw [← margYCondPmf_empMeasure hm hm_le hobs hf_emp hg_emp hoverlap hv,
          margYCondPmf_eq_sum_xSupport hsupp_h, Finset.sum_mul]
  let qh := fun p : ℕ × ℕ ↦ jointCondPmf μXh μYh p.1 p.2
  let q := fun p : ℕ × ℕ ↦
    jointCondPmf (pmfMeasure (xSupport Δ ω) f) (pmfMeasure (ySupport Δ m) g) p.1 p.2
  have heqX : pmfMeasure (xSupport Δ ω) (empPmfX Δ ω obs) = μXh := by
    dsimp only [μXh]; rw [empMeasureX_def, pmfMeasure]
  have heqY : pmfMeasure (ySupport Δ m) (empPmfY Δ m obs) = μYh := by
    dsimp only [μYh]; rw [empMeasureY_def, pmfMeasure]
  have hqh_pos : ∀ p ∈ trapezoid Δ m ω, 0 < qh p := fun p hp_tr ↦ by
    simpa only [qh, heqX, heqY] using hpos hp_emp hp_tr
  have hsub : scaledLogLikelihood Δ m ω obs f g -
      scaledLogLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) =
        ∑ p ∈ trapezoid Δ m ω, qh p * Real.log (q p / qh p) := by
    rw [hsum_log hp, hsum_log hp_emp, heqX, heqY, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp_tr ↦ by
      rw [Real.log_div (hpos hp hp_tr).ne' (hqh_pos p hp_tr).ne', mul_sub]
  have hle : ∀ p ∈ trapezoid Δ m ω, qh p * Real.log (q p / qh p) ≤ q p - qh p := fun p hp_tr ↦ by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (hpos hp hp_tr) (hqh_pos p hp_tr))) (hqh_pos p hp_tr).le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (hqh_pos p hp_tr).ne'] at h
  have hsum0 : ∑ p ∈ trapezoid Δ m ω, (q p - qh p) = 0 := by
    rw [Finset.sum_sub_distrib, sum_trapezoid_jointCondPmf hsupp,
      sum_trapezoid_jointCondPmf hsupp_h, sub_self]
  refine ⟨by linarith [Finset.sum_le_sum hle], fun heq ↦ ?_⟩
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hle).mp (by linarith)
  have hlaw_eq : leftTruncLaw (pmfMeasure (xSupport Δ ω) f) (pmfMeasure (ySupport Δ m) g) =
      leftTruncLaw μXh μYh := by
    have := isProbabilityMeasure_leftTruncLaw hsupp
    have := isProbabilityMeasure_leftTruncLaw hsupp_h
    refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change (leftTruncLaw (pmfMeasure (xSupport Δ ω) f) (pmfMeasure (ySupport Δ m) g)).real
      {(u, v)} = (leftTruncLaw μXh μYh).real {(u, v)}
    simp only [← jointCondPmf_def]
    by_cases hp_tr : (u, v) ∈ trapezoid Δ m ω
    · by_contra hne
      have hq := hpos hp hp_tr; have hqh := hqh_pos (u, v) hp_tr
      have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hqh)
        (fun h1 ↦ hne ((div_eq_one_iff_eq hqh.ne').mp h1))) hqh
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hqh.ne'] at hlt
      exact hlt.ne (hterm_eq (u, v) hp_tr)
    · rw [jointCondPmf_eq_zero_of_notMem_trapezoid hsupp hp_tr,
        jointCondPmf_eq_zero_of_notMem_trapezoid hsupp_h hp_tr]
  rcases eq_of_leftTruncLaw_eq hsupp hsupp_h hlaw_eq with ⟨hμX, hμY⟩
  exact ⟨by rw [← hpx, hμX, hpxh], by rw [← hpy, hμY, hpyh]⟩

/-- Under positive empirical conditional marginals and risk-set overlap, `(empPmfX, empPmfY)`
globally maximizes `scaledLogLikelihood` over `simplexInteriorParamSet Δ m ω`. -/
theorem scaledLogLikelihood_le_empPmf {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    scaledLogLikelihood Δ m ω obs f g ≤
      scaledLogLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) :=
  (scaledLogLikelihood_sub_le_and_eq hm hm_le hobs hf_emp hg_emp hoverlap hp).1

/-- Equality in `scaledLogLikelihood_le_empPmf` on `simplexInteriorParamSet Δ m ω` holds iff
`(f, g) = (empPmfX Δ ω obs, empPmfY Δ m obs)`. -/
theorem scaledLogLikelihood_eq_empPmf_iff {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    scaledLogLikelihood Δ m ω obs f g =
      scaledLogLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) ↔
        f = empPmfX Δ ω obs ∧ g = empPmfY Δ m obs :=
  ⟨(scaledLogLikelihood_sub_le_and_eq hm hm_le hobs hf_emp hg_emp hoverlap hp).2,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Under positive empirical conditional marginals and risk-set overlap, `(empPmfX, empPmfY)`
globally maximizes `sampleLikelihood` over `validParamSet Δ m ω`. -/
theorem sampleLikelihood_le_empPmf {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    (hp : (f, g) ∈ validParamSet Δ m ω) :
    sampleLikelihood Δ m ω obs f g ≤
      sampleLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) := by
  have hp_emp := empPmf_mem_simplexInteriorParamSet hm hm_le hobs hf_emp hg_emp hoverlap
  by_cases hint : (f, g) ∈ simplexInteriorParamSet Δ m ω
  · rw [← exp_mul_scaledLogLikelihood hm hm_le hobs hint,
      ← exp_mul_scaledLogLikelihood hm hm_le hobs hp_emp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (scaledLogLikelihood_le_empPmf hm hm_le hobs hf_emp hg_emp hoverlap hint)
      (Nat.cast_nonneg n))
  · rw [sampleLikelihood_eq_zero_of_notMem_simplexInteriorParamSet hp hint hf_emp hg_emp]
    exact sampleLikelihood_nonneg hobs
      (simplexInteriorParamSet_subset_validParamSet hm hm_le hp_emp)

/-- Equality in `sampleLikelihood_le_empPmf` on `validParamSet Δ m ω` holds iff
`(f, g) = (empPmfX Δ ω obs, empPmfY Δ m obs)`. -/
theorem sampleLikelihood_eq_empPmf_iff {f g : ℕ → ℝ} (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1))
    (hp : (f, g) ∈ validParamSet Δ m ω) :
    sampleLikelihood Δ m ω obs f g =
      sampleLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs) ↔
        f = empPmfX Δ ω obs ∧ g = empPmfY Δ m obs := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hp_emp := empPmf_mem_simplexInteriorParamSet hm hm_le hobs hf_emp hg_emp hoverlap
  have hint : (f, g) ∈ simplexInteriorParamSet Δ m ω := by
    by_contra hnot
    rw [sampleLikelihood_eq_zero_of_notMem_simplexInteriorParamSet hp hnot hf_emp hg_emp] at heq
    exact (by rw [← exp_mul_scaledLogLikelihood hm hm_le hobs hp_emp]; exact Real.exp_pos _ :
      0 < sampleLikelihood Δ m ω obs (empPmfX Δ ω obs) (empPmfY Δ m obs)).ne heq
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
    subst h0; exact (hf_emp (Δ + 1) (mem_xSupport.mpr ⟨le_rfl, by omega⟩)).ne'
      (by simp [empFStar_def])
  rw [← exp_mul_scaledLogLikelihood hm hm_le hobs hint,
    ← exp_mul_scaledLogLikelihood hm hm_le hobs hp_emp] at heq
  exact (scaledLogLikelihood_eq_empPmf_iff hm hm_le hobs hf_emp hg_emp hoverlap hint).mp
    (mul_left_cancel₀ hn (Real.exp_injective heq))

/-- Under positive empirical conditional marginals and risk-set overlap,
`(empMeasureX, empMeasureY)` is a valid probability-measure pair with hazard and reverse-hazard
vectors `(empHazardVec, empRevHazardVec)` that uniquely maximizes conditional sample likelihood
over all probability-measure pairs satisfying `IsLeftTruncSupport Δ m ω`. -/
theorem thm_mle_hazard_revHazard (hm : 0 < m) (hm_le : Δ + m ≤ ω)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v)
    (hoverlap : ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1)) :
    (IsProbabilityMeasure (empMeasureX Δ ω obs) ∧ IsProbabilityMeasure (empMeasureY Δ m obs) ∧
      IsLeftTruncSupport Δ m ω (empMeasureX Δ ω obs) (empMeasureY Δ m obs) ∧
      hazardVec Δ ω (empMeasureX Δ ω obs) = empHazardVec Δ ω obs ∧
      revHazardVec Δ m (empMeasureY Δ m obs) = empRevHazardVec Δ m obs) ∧
    ∀ (μX μY : Measure ℕ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY],
      IsLeftTruncSupport Δ m ω μX μY →
        (∏ i : Fin n, jointCondPmf μX μY (obs i).1 (obs i).2 ≤
          ∏ i : Fin n,
            jointCondPmf (empMeasureX Δ ω obs) (empMeasureY Δ m obs) (obs i).1 (obs i).2) ∧
        ((∏ i : Fin n, jointCondPmf μX μY (obs i).1 (obs i).2 =
            ∏ i : Fin n,
              jointCondPmf (empMeasureX Δ ω obs) (empMeasureY Δ m obs) (obs i).1 (obs i).2) ↔
          hazardVec Δ ω μX = empHazardVec Δ ω obs ∧
            revHazardVec Δ m μY = empRevHazardVec Δ m obs) ∧
        (hazardVec Δ ω μX = empHazardVec Δ ω obs ∧
            revHazardVec Δ m μY = empRevHazardVec Δ m obs ↔
          μX = empMeasureX Δ ω obs ∧ μY = empMeasureY Δ m obs) := by
  rcases empMeasure_pair_spec hm hm_le hobs hf_emp hg_emp hoverlap
    with ⟨hprobXh, hprobYh, hsupp_h, hpmfXh, hpmfYh⟩
  have hhaz_h := hazardVec_empMeasureX hm hm_le hobs hf_emp hg_emp hoverlap
  have hrev_h := revHazardVec_empMeasureY hm hm_le hobs hf_emp hg_emp hoverlap
  refine ⟨⟨hprobXh, hprobYh, hsupp_h, hhaz_h, hrev_h⟩, fun μX μY _ _ hsupp ↦ ?_⟩
  have hvalid : (pmfX μX, pmfY μY) ∈ validParamSet Δ m ω := mem_validParamSet.mpr
    ⟨fun _ _ ↦ by dsimp only; rw [pmfX_def]; exact measureReal_nonneg,
     fun _ hu ↦ hsupp.pmfX_eq_zero_of_notMem hu, hsupp.sum_pmfX,
     fun _ _ ↦ by dsimp only; rw [pmfY_def]; exact measureReal_nonneg,
     fun _ hv ↦ hsupp.pmfY_eq_zero_of_notMem hv, hsupp.sum_pmfY,
     truncProb_eq_paramTruncProb hsupp ▸ truncProb_pos hsupp⟩
  have hprod_eq : ∀ (νX νY : Measure ℕ) [IsProbabilityMeasure νX] [IsProbabilityMeasure νY],
      IsLeftTruncSupport Δ m ω νX νY → ∏ i : Fin n, jointCondPmf νX νY (obs i).1 (obs i).2 =
        sampleLikelihood Δ m ω obs (pmfX νX) (pmfY νY) := fun νX νY _ _ hν ↦ by
    rw [sampleLikelihood_def, ← truncProb_eq_paramTruncProb hν]
    exact Finset.prod_congr rfl fun i _ ↦ jointCondPmf_of_le (mem_trapezoid.mp (hobs i)).2.2
  have hprod_h := hprod_eq (empMeasureX Δ ω obs) (empMeasureY Δ m obs) hsupp_h
  rw [hpmfXh, hpmfYh] at hprod_h
  have hpmf_iff : (pmfX μX = empPmfX Δ ω obs ∧ pmfY μY = empPmfY Δ m obs) ↔
      μX = empMeasureX Δ ω obs ∧ μY = empMeasureY Δ m obs :=
    ⟨fun ⟨hx, hy⟩ ↦ ⟨Measure.ext_of_singleton fun u ↦ (ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top _ _) (measure_ne_top _ _)).mp (by
        simpa [Measure.real, pmfX_def] using congrFun (hx.trans hpmfXh.symm) u),
      Measure.ext_of_singleton fun v ↦ (ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top _ _) (measure_ne_top _ _)).mp (by
        simpa [Measure.real, pmfY_def] using congrFun (hy.trans hpmfYh.symm) v)⟩,
     by rintro ⟨rfl, rfl⟩; exact ⟨hpmfXh, hpmfYh⟩⟩
  have hhaz_iff : (hazardVec Δ ω μX = empHazardVec Δ ω obs ∧
      revHazardVec Δ m μY = empRevHazardVec Δ m obs) ↔
        μX = empMeasureX Δ ω obs ∧ μY = empMeasureY Δ m obs := by
    refine ⟨fun ⟨hhX, hhY⟩ ↦ hpmf_iff.mp (pmf_eq_empPmf_of_hazard_eq hsupp (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)), by rintro ⟨rfl, rfl⟩; exact ⟨hhaz_h, hrev_h⟩⟩
    · by_cases hxω : x = ω
      · rw [hxω, hazardRate_top hsupp, empHazard_top_eq_one hobs hf_emp hm hm_le]
      · simpa [hazardVec_apply, empHazardVec_apply, hxω] using
          congrArg (fun v ↦ v.ofLp ⟨x, hx⟩) hhX
    · by_cases hyΔ : y = Δ + 1
      · rw [hyΔ, revHazardRate_bot hsupp, empRevHazard_bot_eq_one hobs hg_emp hm]
      · simpa [revHazardVec_apply, empRevHazardVec_apply, hyΔ] using
          congrArg (fun w ↦ w.ofLp ⟨y, hy⟩) hhY
  rw [hprod_eq μX μY hsupp, hprod_h]
  exact ⟨sampleLikelihood_le_empPmf hm hm_le hobs hf_emp hg_emp hoverlap hvalid,
    (sampleLikelihood_eq_empPmf_iff hm hm_le hobs hf_emp hg_emp hoverlap hvalid).trans
      (hpmf_iff.trans hhaz_iff.symm), hhaz_iff⟩

end GlobalMLE

/-! ### Genuine-carrier counterexample establishing necessity of overlap -/

/-- On `Δ = 0`, `m = 2`, `ω = 2` with uniform benchmark law `μ₀ = discreteUnifMeasure 0 2`, the
sample `obs = ![(1, 1), (2, 2)]` has strictly positive draw probability under `leftTruncLaw μ₀ μ₀`
and strictly positive empirical marginals `empFStar` and `empGStar`, yet violates
`0 < empJointAtRisk obs 1 2`: `(empPmfX 0 2 obs, empPmfY 0 2 obs)` lies outside `validParamSet`,
no interior stationary point exists, and no global MLE exists on `validParamSet 0 2 2`. -/
theorem counterexample_thm_mle_without_overlap :
    let obs : Fin 2 → ℕ × ℕ := ![(1, 1), (2, 2)]
    let μ₀ : Measure ℕ := discreteUnifMeasure 0 2
    IsProbabilityMeasure μ₀ ∧ IsLeftTruncSupport 0 2 2 μ₀ μ₀ ∧
      0 < (leftTruncLaw μ₀ μ₀).real {(1, 1)} ∧ 0 < (leftTruncLaw μ₀ μ₀).real {(2, 2)} ∧
      (∀ i : Fin 2, obs i ∈ trapezoid 0 2 2) ∧
      (∀ u ∈ xSupport 0 2, 0 < empFStar obs u) ∧ (∀ v ∈ ySupport 0 2, 0 < empGStar obs v) ∧
      empJointAtRisk obs 1 2 = 0 ∧
      paramTruncProb 0 2 2 (empPmfX 0 2 obs) (empPmfY 0 2 obs) = 0 ∧
      (empPmfX 0 2 obs, empPmfY 0 2 obs) ∉ validParamSet 0 2 2 ∧
      (¬ ∃ f g, IsStationaryParam 0 2 2 obs f g) ∧
      ∀ p ∈ validParamSet 0 2 2, ∃ q ∈ simplexInteriorParamSet 0 2 2,
        sampleLikelihood 0 2 2 obs p.1 p.2 < sampleLikelihood 0 2 2 obs q.1 q.2 := by
  intro obs μ₀
  have hobs_eq : obs = ![(1, 1), (2, 2)] := rfl
  have hprob₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteUnifMeasure (by omega)
  have hx_eq : xSupport 0 2 = {1, 2} := by rw [xSupport_def]; decide
  have hy_eq : ySupport 0 2 = {1, 2} := by rw [ySupport_def]; decide
  have htr_eq : trapezoid 0 2 2 = {(1, 1), (2, 1), (2, 2)} := by
    rw [trapezoid_def, xSupport_def, ySupport_def]; decide
  have hμ₀_pos : ∀ z ∈ ({1, 2} : Finset ℕ), 0 < μ₀.real {z} := fun z hz ↦ by
    rw [← pmfY_def, pmfY_discreteUnifMeasure, ite_eq_left (hy_eq ▸ hz)]; norm_num
  have hsupp₀ : IsLeftTruncSupport 0 2 2 μ₀ μ₀ := isLeftTruncSupport_discreteUnifMeasure
    (by omega) (by omega) (by rw [hx_eq, ← hy_eq]; exact discreteUnifMeasure_compl_eq_zero 0 2)
    (hμ₀_pos 1 (by simp)) (hμ₀_pos 2 (by simp))
  have hobs : ∀ i : Fin 2, obs i ∈ trapezoid 0 2 2 := by
    rw [Fin.forall_fin_two, hobs_eq]; simp [mem_trapezoid]
  have hf_emp : ∀ u ∈ xSupport 0 2, 0 < empFStar obs u := fun u hu ↦ by
    simp only [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> (rw [empFStar_def, Fin.sum_univ_two, hobs_eq]; norm_num)
  have hg_emp : ∀ v ∈ ySupport 0 2, 0 < empGStar obs v := fun v hv ↦ by
    simp only [hy_eq, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> (rw [empGStar_def, Fin.sum_univ_two, hobs_eq]; norm_num)
  have hjar0 : empJointAtRisk obs 1 2 = 0 := by
    rw [empJointAtRisk_def, Fin.sum_univ_two, hobs_eq]; norm_num
  have hα_emp0 : paramTruncProb 0 2 2 (empPmfX 0 2 obs) (empPmfY 0 2 obs) = 0 := by
    have h1 : empHazard obs 1 = 1 ∧ empRevHazard obs 2 = 1 := by
      simp only [empHazard_def, empRevHazard_def, empFStar_def, empGStar_def, empAtRisk_def,
        Fin.sum_univ_two, hobs_eq]; norm_num
    have hf2 : empPmfX 0 2 obs 2 = 0 := by
      rw [empPmfX_def, ite_eq_left (by simp [mem_xSupport]), show Finset.Ico 1 2 = {1} by decide,
        Finset.prod_singleton, h1.1, sub_self, mul_zero]
    have hg1 : empPmfY 0 2 obs 1 = 0 := by
      rw [empPmfY_def, ite_eq_left (by simp [mem_ySupport]), show Finset.Ioc 1 2 = {2} by decide,
        Finset.prod_singleton, h1.2, sub_self, mul_zero]
    rw [paramTruncProb_def, htr_eq]; simp [hf2, hg1]
  have hlaw_pos : ∀ z ∈ ({1, 2} : Finset ℕ), 0 < (leftTruncLaw μ₀ μ₀).real {(z, z)} :=
    fun z hz ↦ by
      rw [← jointCondPmf_def, jointCondPmf_of_le le_rfl, pmfX_def, pmfY_def]
      exact div_pos (mul_pos (hμ₀_pos z hz) (hμ₀_pos z hz)) (truncProb_pos hsupp₀)
  refine ⟨hprob₀, hsupp₀, hlaw_pos 1 (by simp), hlaw_pos 2 (by simp), hobs, hf_emp, hg_emp, hjar0,
    hα_emp0, fun hmem ↦ (mem_validParamSet.mp hmem).2.2.2.2.2.2.ne' hα_emp0,
    fun ⟨f, g, hst⟩ ↦ ((isStationaryParam_unique_and_overlap (by omega) (by omega) hobs hst).1
      1 (by simp)).ne' hjar0, ?_⟩
  rintro ⟨f, g⟩ hp
  have hL_nn : 0 ≤ sampleLikelihood 0 2 2 obs f g := sampleLikelihood_nonneg hobs hp
  have hp' := hp; simp only [mem_validParamSet] at hp'
  rcases hp' with ⟨hf_nn, _, _, hg_nn, _, _, hα_pos⟩
  have hα_exp : ∀ f' g', paramTruncProb 0 2 2 f' g' = f' 1 * g' 1 + f' 2 * g' 1 + f' 2 * g' 2 :=
    fun f' g' ↦ by rw [paramTruncProb_def, htr_eq]; simp [add_assoc]
  have hL_exp : ∀ f' g', sampleLikelihood 0 2 2 obs f' g' =
      (f' 1 * g' 1) * (f' 2 * g' 2) / paramTruncProb 0 2 2 f' g' ^ 2 := fun f' g' ↦ by
    rw [sampleLikelihood_def, Fin.prod_univ_two, hobs_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hL_lt : sampleLikelihood 0 2 2 obs f g < 1 / 4 := by
    rw [hL_exp, div_lt_iff₀ (pow_pos hα_pos 2)]
    have hf1 := hf_nn 1 (by simp [mem_xSupport]); have hf2 := hf_nn 2 (by simp [mem_xSupport])
    have hg1 := hg_nn 1 (by simp [mem_ySupport]); have hg2 := hg_nn 2 (by simp [mem_ySupport])
    rcases hf2.eq_or_lt with h0 | hf2'; · rw [← h0, zero_mul, mul_zero]; positivity
    rcases hg1.eq_or_lt with h0 | hg1'; · rw [← h0, mul_zero, zero_mul]; positivity
    rw [hα_exp]; nlinarith [sq_nonneg (f 1 * g 1 - f 2 * g 2), mul_pos hf2' hg1',
      mul_nonneg hf1 hg1, mul_nonneg hf2 hg2]
  set L := sampleLikelihood 0 2 2 obs f g; set t := 1 / 4 - L
  have ht0 : 0 < t := sub_pos.mpr hL_lt
  have ht_lt1 : t < 1 := by have : t = 1 / 4 - L := rfl; linarith [hL_nn]
  let ft : ℕ → ℝ := fun u ↦ if u = 1 then 1 - t else if u = 2 then t else 0
  let gt : ℕ → ℝ := fun v ↦ if v = 1 then t else if v = 2 then 1 - t else 0
  refine ⟨(ft, gt), ?_, ?_⟩
  · simp only [mem_simplexInteriorParamSet, hx_eq, hy_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro u (rfl | rfl) <;> simp [ft, ht0, sub_pos.mpr ht_lt1],
      fun u hu ↦ by rcases not_or.mp hu with ⟨h1, h2⟩; simp [ft, h1, h2], by simp [ft],
      by rintro v (rfl | rfl) <;> simp [gt, ht0, sub_pos.mpr ht_lt1],
      fun v hv ↦ by rcases not_or.mp hv with ⟨h1, h2⟩; simp [gt, h1, h2], by simp [gt]⟩
  · have hα_t : paramTruncProb 0 2 2 ft gt = t * (2 - t) := by
      rw [hα_exp]; simp only [ft, gt]; norm_num; ring
    rw [hL_exp, hα_t, show ft 1 * gt 1 * (ft 2 * gt 2) / (t * (2 - t)) ^ 2 =
      (1 - t) ^ 2 / (2 - t) ^ 2 by simp only [ft, gt]; norm_num; have := ht0.ne'; field_simp,
      lt_div_iff₀ (pow_pos (by linarith : 0 < 2 - t) 2)]
    have hid : (1 - t) ^ 2 - L * (2 - t) ^ 2 = t * (3 - 13 / 4 * t + t ^ 2) := by
      rw [show L = 1 / 4 - t from (sub_sub_cancel (1 / 4) L).symm]; ring
    linarith [mul_pos ht0 (by nlinarith [hL_nn] : 0 < 3 - 13 / 4 * t + t ^ 2)]

end Papers.arxiv_2108_04854
