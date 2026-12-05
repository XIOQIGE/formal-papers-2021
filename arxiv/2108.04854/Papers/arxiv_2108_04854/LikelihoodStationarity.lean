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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_04854.ConditionalLaw
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
public import Papers.arxiv_2108_04854.Recovery
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete Random Left-Truncation: Parametric Likelihood and Coordinate Stationarity

Parametric likelihood and normalized log-likelihood over probability mass pairs `(f, g)`, simplex
interior convexity, boundary likelihood vanishing, coordinate partial derivatives, interior
stationarity characterization, and empirical product-limit probability mass definitions.

## Main declarations

- **Parametric likelihood family**: `paramTruncProb`, `simplexInteriorParamSet`, `validParamSet`,
  `sampleLikelihood`, `scaledLogLikelihood`, `convex_simplexInteriorParamSet`,
  `simplexInteriorParamSet_subset_validParamSet`, `sum_trapezoid_empPMF`, `sum_xSupport_empFStar`,
  `sum_ySupport_empGStar`, `sampleLikelihood_eq_prod_trapezoid_pow`,
  `scaledLogLikelihood_eq_marginals`, `exp_mul_scaledLogLikelihood`, `sampleLikelihood_nonneg`,
  `sampleLikelihood_eq_zero_of_notMem_simplexInteriorParamSet`.
- **Coordinate calculus and stationarity**: `hasDerivAt_paramTruncProb_left`,
  `hasDerivAt_paramTruncProb_right`, `hasDerivAt_scaledLogLikelihood_left`,
  `hasDerivAt_scaledLogLikelihood_right`, `IsStationaryParam`, `isStationaryParam_iff`.
- **Empirical reconstructed pmfs and measures**: `empPmfX`, `empPmfY`, `empMeasureX`, `empMeasureY`,
  `one_sub_sum_empPmfX`, `one_sub_sum_empPmfY`, `empJointAtRisk_succ_pos_of_empPMF_top_bot_pos`.

## Source correspondence

- `arXiv:2108.04854`, Section 2.3 (``, ``,
  ``) and Appendix B.1 (``, ``,
  ``, ``, ``, ``,
  ``).

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2108_04854

/-! ### Parametric family over probability mass pairs `(f, g)` -/

/-- Parametric non-truncation probability `\alpha(f, g) = \sum_{(u, v) \in \mathcal{A}} f(u) g(v)`
over `trapezoid Δ m ω`. -/
noncomputable def paramTruncProb (Δ m ω : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ trapezoid Δ m ω, f p.1 * g p.2

/-- Interior simplex parameter space `\Psi` of strictly positive probability mass functions `f` on
`xSupport Δ ω` and `g` on `ySupport Δ m` vanishing outside their respective supports. -/
def simplexInteriorParamSet (Δ m ω : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {p | (∀ u ∈ xSupport Δ ω, 0 < p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
    (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
    (∀ v ∈ ySupport Δ m, 0 < p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
    (∑ v ∈ ySupport Δ m, p.2 v = 1)}

/-- Full valid probability mass parameter space of pairs `(f, g)` supported on `xSupport Δ ω` and
`ySupport Δ m` with `0 < paramTruncProb Δ m ω f g`. -/
def validParamSet (Δ m ω : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {p | (∀ u ∈ xSupport Δ ω, 0 ≤ p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
    (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
    (∀ v ∈ ySupport Δ m, 0 ≤ p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
    (∑ v ∈ ySupport Δ m, p.2 v = 1) ∧ 0 < paramTruncProb Δ m ω p.1 p.2}

/-- Finite-sample conditional likelihood
`L(f, g) = \prod_{i=1}^n f(X_i) g(Y_i) / \alpha(f, g)`. -/
noncomputable def sampleLikelihood (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∏ i : Fin n, (f (obs i).1 * g (obs i).2 / paramTruncProb Δ m ω f g)

/-- Normalized sample log-likelihood
`l(f, g) = -\log \alpha(f, g) + \sum_{(u, v) \in \mathcal{A}} \hat{h}_{vu} (\log f(u) + \log g(v))`.
-/
noncomputable def scaledLogLikelihood (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ)
    (f g : ℕ → ℝ) : ℝ :=
  -Real.log (paramTruncProb Δ m ω f g) +
    ∑ p ∈ trapezoid Δ m ω, empPMF obs p.1 p.2 * (Real.log (f p.1) + Real.log (g p.2))

lemma paramTruncProb_def (Δ m ω : ℕ) (f g : ℕ → ℝ) :
    paramTruncProb Δ m ω f g = ∑ p ∈ trapezoid Δ m ω, f p.1 * g p.2 := by rfl

lemma simplexInteriorParamSet_def (Δ m ω : ℕ) :
    simplexInteriorParamSet Δ m ω =
      {p | (∀ u ∈ xSupport Δ ω, 0 < p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
        (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
        (∀ v ∈ ySupport Δ m, 0 < p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
        (∑ v ∈ ySupport Δ m, p.2 v = 1)} := by rfl

lemma validParamSet_def (Δ m ω : ℕ) :
    validParamSet Δ m ω =
      {p | (∀ u ∈ xSupport Δ ω, 0 ≤ p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
        (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
        (∀ v ∈ ySupport Δ m, 0 ≤ p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
        (∑ v ∈ ySupport Δ m, p.2 v = 1) ∧ 0 < paramTruncProb Δ m ω p.1 p.2} := by rfl

lemma sampleLikelihood_def (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (f g : ℕ → ℝ) :
    sampleLikelihood Δ m ω obs f g =
      ∏ i : Fin n, (f (obs i).1 * g (obs i).2 / paramTruncProb Δ m ω f g) := by rfl

lemma scaledLogLikelihood_def (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (f g : ℕ → ℝ) :
    scaledLogLikelihood Δ m ω obs f g =
      -Real.log (paramTruncProb Δ m ω f g) +
        ∑ p ∈ trapezoid Δ m ω, empPMF obs p.1 p.2 * (Real.log (f p.1) + Real.log (g p.2)) := by rfl

@[simp, grind =]
lemma mem_simplexInteriorParamSet {Δ m ω : ℕ} {p : (ℕ → ℝ) × (ℕ → ℝ)} :
    p ∈ simplexInteriorParamSet Δ m ω ↔
      (∀ u ∈ xSupport Δ ω, 0 < p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
      (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
      (∀ v ∈ ySupport Δ m, 0 < p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
      (∑ v ∈ ySupport Δ m, p.2 v = 1) := by rfl

@[simp, grind =]
lemma mem_validParamSet {Δ m ω : ℕ} {p : (ℕ → ℝ) × (ℕ → ℝ)} :
    p ∈ validParamSet Δ m ω ↔
      (∀ u ∈ xSupport Δ ω, 0 ≤ p.1 u) ∧ (∀ u ∉ xSupport Δ ω, p.1 u = 0) ∧
      (∑ u ∈ xSupport Δ ω, p.1 u = 1) ∧
      (∀ v ∈ ySupport Δ m, 0 ≤ p.2 v) ∧ (∀ v ∉ ySupport Δ m, p.2 v = 0) ∧
      (∑ v ∈ ySupport Δ m, p.2 v = 1) ∧ 0 < paramTruncProb Δ m ω p.1 p.2 := by rfl

/-- Column-sum decomposition `\alpha(f, g) = \sum_u f(u) \sum_{v \le u} g(v)`. -/
lemma paramTruncProb_eq_sum_xSupport (Δ m ω : ℕ) (f g : ℕ → ℝ) :
    paramTruncProb Δ m ω f g =
      ∑ u ∈ xSupport Δ ω, f u * ∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v := by
  rw [paramTruncProb_def, trapezoid_def, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]

/-- Row-sum decomposition `\alpha(f, g) = \sum_v g(v) \sum_{u \ge v} f(u)`. -/
lemma paramTruncProb_eq_sum_ySupport (Δ m ω : ℕ) (f g : ℕ → ℝ) :
    paramTruncProb Δ m ω f g =
      ∑ v ∈ ySupport Δ m, g v * ∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u := by
  rw [paramTruncProb_def, trapezoid_def, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hvu : v ≤ u <;> simp [hvu, mul_comm]

/-- Interval column-sum form `\alpha(f, g) = \sum_{u=\Delta+1}^\omega f(u)
\sum_{v=\Delta+1}^{\min(u, \Delta+m)} g(v)`. -/
lemma paramTruncProb_eq_sum_xSupport_Icc (Δ m ω : ℕ) (f g : ℕ → ℝ) :
    paramTruncProb Δ m ω f g =
      ∑ u ∈ xSupport Δ ω, f u * ∑ v ∈ Finset.Icc (Δ + 1) (min u (Δ + m)), g v := by
  rw [paramTruncProb_eq_sum_xSupport]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg (f u * ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext v; simp only [Finset.mem_filter, mem_ySupport, Finset.mem_Icc, le_min_iff]; omega

/-- Interval row-sum form `\alpha(f, g) = \sum_{v=\Delta+1}^{\Delta+m} g(v)
\sum_{u=v}^\omega f(u)`. -/
lemma paramTruncProb_eq_sum_ySupport_Icc (Δ m ω : ℕ) (f g : ℕ → ℝ) :
    paramTruncProb Δ m ω f g =
      ∑ v ∈ ySupport Δ m, g v * ∑ u ∈ Finset.Icc v ω, f u := by
  rw [paramTruncProb_eq_sum_ySupport]
  refine Finset.sum_congr rfl fun v hv ↦ congrArg (g v * ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  have hv₁ := (mem_ySupport.mp hv).1
  ext u; simp only [Finset.mem_filter, mem_xSupport, Finset.mem_Icc]; omega

/-- Under `IsLeftTruncSupport`, `truncProb μX μY` agrees with `paramTruncProb` on `(pmfX, pmfY)`. -/
lemma truncProb_eq_paramTruncProb {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    truncProb μX μY = paramTruncProb Δ m ω (pmfX μX) (pmfY μY) := by
  rw [truncProb_eq_sum_pmfX_cdfY h, paramTruncProb_eq_sum_xSupport]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg (pmfX μX u * ·) ?_
  rw [cdfY_def, h.measureReal_eq_sum_pmfY (Set.Iic u), Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvu : v ≤ u <;> simp [hvu]

/-- Convexity of the interior simplex parameter space `simplexInteriorParamSet Δ m ω`. -/
theorem convex_simplexInteriorParamSet (Δ m ω : ℕ) :
    Convex ℝ (simplexInteriorParamSet Δ m ω) := by
  rintro ⟨f₁, g₁⟩ hp₁ ⟨f₂, g₂⟩ hp₂ a b ha hb hab
  simp only [mem_simplexInteriorParamSet] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hf₁_pos, hf₁_out, hf₁_sum, hg₁_pos, hg₁_out, hg₁_sum⟩
  rcases hp₂ with ⟨hf₂_pos, hf₂_out, hf₂_sum, hg₂_pos, hg₂_out, hg₂_sum⟩
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy ↦ by
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp [hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  refine ⟨fun u hu ↦ hpos (hf₁_pos u hu) (hf₂_pos u hu),
    fun u hu ↦ by simp [hf₁_out u hu, hf₂_out u hu], ?_,
    fun v hv ↦ hpos (hg₁_pos v hv) (hg₂_pos v hv),
    fun v hv ↦ by simp [hg₁_out v hv, hg₂_out v hv], ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hf₁_sum, hf₂_sum, mul_one, hab]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hg₁_sum, hg₂_sum, mul_one, hab]

private lemma lt_one_of_pos_sum_eq_one {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ z ∈ s, 0 < w z)
    (hsum : ∑ z ∈ s, w z = 1) {z z' : ℕ} (hz : z ∈ s) (hz' : z' ∈ s) (hne : z' ≠ z) :
    w z < 1 := by
  have hpair : ({z, z'} : Finset ℕ) ⊆ s := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hle : w z + w z' ≤ ∑ k ∈ s, w k := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun k hk _ ↦ (hw k hk).le
  linarith [hw z' hz']

/-- When `Δ + 1 < ω`, every `(f, g) ∈ simplexInteriorParamSet Δ m ω` satisfies `f u < 1` on
`xSupport Δ ω`. -/
lemma fst_lt_one_of_mem_simplexInteriorParamSet {Δ m ω : ℕ} {f g : ℕ → ℝ}
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) (hω : Δ + 1 < ω) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) : f u < 1 := by
  rcases mem_simplexInteriorParamSet.mp hp with ⟨hf_pos, _, hf_sum, _, _, _⟩
  refine lt_one_of_pos_sum_eq_one hf_pos hf_sum hu
    (z' := if u = Δ + 1 then ω else Δ + 1) ?_ ?_
  · by_cases h : u = Δ + 1 <;> simp [h, mem_xSupport] <;> omega
  · by_cases h : u = Δ + 1 <;> simp [h] <;> omega

/-- When `1 < m`, every `(f, g) ∈ simplexInteriorParamSet Δ m ω` satisfies `g v < 1` on
`ySupport Δ m`. -/
lemma snd_lt_one_of_mem_simplexInteriorParamSet {Δ m ω : ℕ} {f g : ℕ → ℝ}
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) (hm : 1 < m) {v : ℕ}
    (hv : v ∈ ySupport Δ m) : g v < 1 := by
  rcases mem_simplexInteriorParamSet.mp hp with ⟨_, _, _, hg_pos, _, hg_sum⟩
  refine lt_one_of_pos_sum_eq_one hg_pos hg_sum hv
    (z' := if v = Δ + 1 then Δ + m else Δ + 1) ?_ ?_
  · by_cases h : v = Δ + 1 <;> simp [h, mem_ySupport] <;> omega
  · by_cases h : v = Δ + 1 <;> simp [h] <;> omega

/-- On a non-empty truncation geometry (`0 < m` and `Δ + m ≤ ω`), every `(f, g)` in
`simplexInteriorParamSet Δ m ω` has `0 < paramTruncProb Δ m ω f g`. -/
lemma paramTruncProb_pos_of_mem_simplexInteriorParamSet {Δ m ω : ℕ} {f g : ℕ → ℝ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    0 < paramTruncProb Δ m ω f g := by
  rcases mem_simplexInteriorParamSet.mp hp with ⟨hf_pos, _, _, hg_pos, _, _⟩
  rw [paramTruncProb_def]
  have hmem : (ω, Δ + 1) ∈ trapezoid Δ m ω := by rw [mem_trapezoid]; omega
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun p hp' ↦ ?_) hmem)
  · exact mul_pos (hf_pos ω (by rw [mem_xSupport]; omega))
      (hg_pos (Δ + 1) (by rw [mem_ySupport]; omega))
  · exact mul_nonneg (hf_pos p.1 (mem_xSupport.mpr (mem_trapezoid.mp hp').1)).le
      (hg_pos p.2 (mem_ySupport.mpr (mem_trapezoid.mp hp').2.1)).le

/-- `simplexInteriorParamSet Δ m ω` is contained in `validParamSet Δ m ω` when `0 < m` and
`Δ + m ≤ ω`. -/
lemma simplexInteriorParamSet_subset_validParamSet {Δ m ω : ℕ} (hm : 0 < m) (hm_le : Δ + m ≤ ω) :
    simplexInteriorParamSet Δ m ω ⊆ validParamSet Δ m ω := by
  rintro ⟨f, g⟩ hp
  have hα := paramTruncProb_pos_of_mem_simplexInteriorParamSet hm hm_le hp
  rcases mem_simplexInteriorParamSet.mp hp with ⟨hf_pos, hf_out, hf_sum, hg_pos, hg_out, hg_sum⟩
  exact ⟨fun u hu ↦ (hf_pos u hu).le, hf_out, hf_sum,
    fun v hv ↦ (hg_pos v hv).le, hg_out, hg_sum, hα⟩

/-! ### Empirical trapezoid sums, sample likelihood, and scaled log-likelihood -/

private lemma empAvg_eq_sum_trapezoid_filter {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (proj : ℕ × ℕ → ℕ) (z : ℕ) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, if proj (obs i) = z then (1 : ℝ) else 0) =
      ∑ p ∈ (trapezoid Δ m ω).filter (fun p ↦ proj p = z), empPMF obs p.1 p.2 := by
  simp_rw [empPMF_def, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : proj (obs i) = z
  · rw [ite_eq_left hi, Finset.sum_eq_single (obs i)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hobs i, hi⟩) hnot
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    intro p hp
    have hne : obs i ≠ p := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hp).2)
    simp [hne]

/-- When all observations lie in `trapezoid Δ m ω` and `0 < n`, `empPMF` sums to `1` over
`trapezoid Δ m ω`. -/
lemma sum_trapezoid_empPMF {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} (hn : 0 < n)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    ∑ p ∈ trapezoid Δ m ω, empPMF obs p.1 p.2 = 1 := by
  simp_rw [empPMF_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin n, ∑ p ∈ trapezoid Δ m ω, (if obs i = (p.1, p.2) then (1 : ℝ) else 0) = 1 :=
    fun i ↦ by
      rw [Finset.sum_eq_single (obs i)]
      · simp
      · intro p _ hp; have hne : obs i ≠ (p.1, p.2) := hp.symm; simp [hne]
      · exact fun hnot ↦ absurd (hobs i) hnot
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- When all observations lie in `trapezoid Δ m ω` and `0 < n`, `empFStar` sums to `1` over
`xSupport Δ ω`. -/
lemma sum_xSupport_empFStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} (hn : 0 < n)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    ∑ u ∈ xSupport Δ ω, empFStar obs u = 1 := by
  rw [← sum_trapezoid_empPMF hn hobs,
    ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ mem_xSupport.mpr (mem_trapezoid.mp hp).1)]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [empFStar_def, empAvg_eq_sum_trapezoid_filter hobs Prod.fst u]

/-- When all observations lie in `trapezoid Δ m ω` and `0 < n`, `empGStar` sums to `1` over
`ySupport Δ m`. -/
lemma sum_ySupport_empGStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} (hn : 0 < n)
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    ∑ v ∈ ySupport Δ m, empGStar obs v = 1 := by
  rw [← sum_trapezoid_empPMF hn hobs,
    ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ mem_ySupport.mpr (mem_trapezoid.mp hp).2.1)]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [empGStar_def, empAvg_eq_sum_trapezoid_filter hobs Prod.snd v]

/-- Grouping identical observations over `trapezoid Δ m ω` expresses `sampleLikelihood` as a
multiplicity-weighted product over `trapezoid Δ m ω`. -/
lemma sampleLikelihood_eq_prod_trapezoid_pow {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (f g : ℕ → ℝ) :
    sampleLikelihood Δ m ω obs f g =
      ∏ p ∈ trapezoid Δ m ω,
        (f p.1 * g p.2 / paramTruncProb Δ m ω f g) ^
          (Finset.univ.filter (fun i : Fin n ↦ obs i = p)).card := by
  rw [sampleLikelihood_def, ← Finset.prod_fiberwise_of_maps_to (fun i _ ↦ hobs i)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ obs i = p),
        (f (obs i).1 * g (obs i).2 / paramTruncProb Δ m ω f g)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ obs i = p),
          (f p.1 * g p.2 / paramTruncProb Δ m ω f g) :=
        Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = (f p.1 * g p.2 / paramTruncProb Δ m ω f g) ^
          (Finset.univ.filter (fun i : Fin n ↦ obs i = p)).card := Finset.prod_const _

/-- Decomposition of `scaledLogLikelihood` in terms of the empirical conditional marginals
`empFStar` and `empGStar`. -/
lemma scaledLogLikelihood_eq_marginals {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (f g : ℕ → ℝ) :
    scaledLogLikelihood Δ m ω obs f g =
      -Real.log (paramTruncProb Δ m ω f g) +
        (∑ u ∈ xSupport Δ ω, empFStar obs u * Real.log (f u)) +
        (∑ v ∈ ySupport Δ m, empGStar obs v * Real.log (g v)) := by
  rw [scaledLogLikelihood_def, add_assoc]
  congr 1
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ mem_xSupport.mpr (mem_trapezoid.mp hp).1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [empFStar_def, empAvg_eq_sum_trapezoid_filter hobs Prod.fst u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  · rw [← Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ mem_ySupport.mpr (mem_trapezoid.mp hp).2.1)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [empGStar_def, empAvg_eq_sum_trapezoid_filter hobs Prod.snd v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- On `simplexInteriorParamSet Δ m ω`, exponentiating `n * scaledLogLikelihood` recovers
`sampleLikelihood`. -/
theorem exp_mul_scaledLogLikelihood {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} {f g : ℕ → ℝ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hobs : ∀ i, obs i ∈ trapezoid Δ m ω)
    (hp : (f, g) ∈ simplexInteriorParamSet Δ m ω) :
    Real.exp ((n : ℝ) * scaledLogLikelihood Δ m ω obs f g) = sampleLikelihood Δ m ω obs f g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleLikelihood_def]
  · have hα : 0 < paramTruncProb Δ m ω f g :=
      paramTruncProb_pos_of_mem_simplexInteriorParamSet hm hm_le hp
    rcases mem_simplexInteriorParamSet.mp hp with ⟨hf_pos, _, _, hg_pos, _, _⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsum : (n : ℝ) *
        (∑ p ∈ trapezoid Δ m ω, empPMF obs p.1 p.2 * (Real.log (f p.1) + Real.log (g p.2))) =
        ∑ i : Fin n, (Real.log (f (obs i).1) + Real.log (g (obs i).2)) := by
      rw [Finset.mul_sum]
      simp_rw [empPMF_def, mul_assoc, mul_inv_cancel_left₀ hn_ne, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (obs i)]
      · simp
      · intro p _ hp'; have hne : obs i ≠ (p.1, p.2) := hp'.symm; simp [hne]
      · exact fun hnot ↦ absurd (hobs i) hnot
    have hconst : -(n : ℝ) * Real.log (paramTruncProb Δ m ω f g) =
        ∑ _i : Fin n, -Real.log (paramTruncProb Δ m ω f g) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hexp_eq : (n : ℝ) * scaledLogLikelihood Δ m ω obs f g =
        ∑ i : Fin n, Real.log (f (obs i).1 * g (obs i).2 / paramTruncProb Δ m ω f g) := by
      rw [scaledLogLikelihood_def, mul_add, mul_neg, ← neg_mul, hconst, hsum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := mem_trapezoid.mp (hobs i)
      have hfi : 0 < f (obs i).1 := hf_pos _ (mem_xSupport.mpr hi.1)
      have hgi : 0 < g (obs i).2 := hg_pos _ (mem_ySupport.mpr hi.2.1)
      rw [Real.log_div (mul_pos hfi hgi).ne' hα.ne', Real.log_mul hfi.ne' hgi.ne']
      ring
    rw [hexp_eq, Real.exp_sum, sampleLikelihood_def]
    refine Finset.prod_congr rfl fun i _ ↦ Real.exp_log ?_
    have hi := mem_trapezoid.mp (hobs i)
    exact div_pos (mul_pos (hf_pos _ (mem_xSupport.mpr hi.1))
      (hg_pos _ (mem_ySupport.mpr hi.2.1))) hα

/-- On `validParamSet Δ m ω`, `sampleLikelihood` is nonnegative. -/
lemma sampleLikelihood_nonneg {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} {f g : ℕ → ℝ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (hp : (f, g) ∈ validParamSet Δ m ω) :
    0 ≤ sampleLikelihood Δ m ω obs f g := by
  rcases mem_validParamSet.mp hp with ⟨hf_nn, _, _, hg_nn, _, _, hα⟩
  rw [sampleLikelihood_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have hi := mem_trapezoid.mp (hobs i)
  exact div_nonneg (mul_nonneg (hf_nn _ (mem_xSupport.mpr hi.1))
    (hg_nn _ (mem_ySupport.mpr hi.2.1))) hα.le

/-- Any boundary point `(f, g) ∈ validParamSet Δ m ω \ simplexInteriorParamSet Δ m ω` has zero
`sampleLikelihood` when all empirical conditional marginals `empFStar` and `empGStar` are strictly
positive. -/
lemma sampleLikelihood_eq_zero_of_notMem_simplexInteriorParamSet {Δ m ω n : ℕ}
    {obs : Fin n → ℕ × ℕ} {f g : ℕ → ℝ} (hp : (f, g) ∈ validParamSet Δ m ω)
    (hnot : (f, g) ∉ simplexInteriorParamSet Δ m ω)
    (hf_emp : ∀ u ∈ xSupport Δ ω, 0 < empFStar obs u)
    (hg_emp : ∀ v ∈ ySupport Δ m, 0 < empGStar obs v) :
    sampleLikelihood Δ m ω obs f g = 0 := by
  simp only [mem_validParamSet] at hp
  rcases hp with ⟨hf_nn, hf_out, hf_sum, hg_nn, hg_out, hg_sum, _⟩
  by_contra hne
  apply hnot
  simp only [mem_simplexInteriorParamSet]
  refine ⟨fun u hu ↦ lt_of_le_of_ne (hf_nn u hu) fun hfu0 ↦ hne ?_, hf_out, hf_sum,
    fun v hv ↦ lt_of_le_of_ne (hg_nn v hv) fun hgv0 ↦ hne ?_, hg_out, hg_sum⟩
  · have hex : ∃ i : Fin n, (obs i).1 = u := by
      by_contra hall; push Not at hall
      exact (hf_emp u hu).ne' (by simp [empFStar_def, hall])
    rcases hex with ⟨i, hi⟩
    exact sampleLikelihood_def Δ m ω obs f g ▸
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hfu0.symm])
  · have hex : ∃ i : Fin n, (obs i).2 = v := by
      by_contra hall; push Not at hall
      exact (hg_emp v hv).ne' (by simp [empGStar_def, hall])
    rcases hex with ⟨i, hi⟩
    exact sampleLikelihood_def Δ m ω obs f g ▸
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hgv0.symm])

/-! ### Partial derivatives and stationary equations -/

private lemma sum_update_split {s : Finset ℕ} {z₀ : ℕ} (hz₀ : z₀ ∈ s) (w : ℕ → ℝ) (φ : ℝ → ℝ)
    (q : ℕ → ℝ) (t : ℝ) :
    (∑ z ∈ s, w z * φ (Function.update q z₀ t z)) =
      w z₀ * φ t + ∑ z ∈ s.erase z₀, w z * φ (q z) := by
  rw [← Finset.add_sum_erase _ _ hz₀, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]

/-- Coordinate partial derivative `\partial \alpha / \partial f(u) = \sum_{v \le u} g(v)` for
`u ∈ xSupport Δ ω`. -/
theorem hasDerivAt_paramTruncProb_left {Δ m ω : ℕ} (f g : ℕ → ℝ) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ paramTruncProb Δ m ω (Function.update f u t) g)
      (∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v) t₀ := by
  let c := ∑ z ∈ (xSupport Δ ω).erase u, f z * ∑ v ∈ (ySupport Δ m).filter (· ≤ z), g v
  have heq : (fun t ↦ paramTruncProb Δ m ω (Function.update f u t) g) =
      fun t ↦ t * (∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v) + c := by
    ext t
    rw [paramTruncProb_eq_sum_xSupport, ← Finset.add_sum_erase _ _ hu, Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun z hz ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)])
  rw [heq]
  simpa using ((hasDerivAt_id t₀).mul_const (∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v)).add_const c

/-- Coordinate partial derivative `\partial \alpha / \partial g(v) = \sum_{u \ge v} f(u)` for
`v ∈ ySupport Δ m`. -/
theorem hasDerivAt_paramTruncProb_right {Δ m ω : ℕ} (f g : ℕ → ℝ) {v : ℕ}
    (hv : v ∈ ySupport Δ m) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ paramTruncProb Δ m ω f (Function.update g v t))
      (∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u) t₀ := by
  let c := ∑ z ∈ (ySupport Δ m).erase v, g z * ∑ u ∈ (xSupport Δ ω).filter (z ≤ ·), f u
  have heq : (fun t ↦ paramTruncProb Δ m ω f (Function.update g v t)) =
      fun t ↦ t * (∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u) + c := by
    ext t
    rw [paramTruncProb_eq_sum_ySupport, ← Finset.add_sum_erase _ _ hv, Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun z hz ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)])
  rw [heq]
  simpa using ((hasDerivAt_id t₀).mul_const (∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u)).add_const c

/-- Coordinate partial derivative of `scaledLogLikelihood` with respect to `f u` for
`u ∈ xSupport Δ ω`. -/
theorem hasDerivAt_scaledLogLikelihood_left {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) {f g : ℕ → ℝ} {u : ℕ} (hu : u ∈ xSupport Δ ω)
    (hfu : 0 < f u) (hα : 0 < paramTruncProb Δ m ω f g) :
    HasDerivAt (fun t ↦ scaledLogLikelihood Δ m ω obs (Function.update f u t) g)
      (empFStar obs u / f u -
        (∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v) / paramTruncProb Δ m ω f g) (f u) := by
  have hα_self : paramTruncProb Δ m ω (Function.update f u (f u)) g = paramTruncProb Δ m ω f g := by
    rw [Function.update_eq_self]
  have hd_α : HasDerivAt (fun t ↦ -Real.log (paramTruncProb Δ m ω (Function.update f u t) g))
      (-((∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v) / paramTruncProb Δ m ω f g)) (f u) := by
    have h1 := (Real.hasDerivAt_log (hα_self.symm ▸ hα.ne')).comp (f u)
      (hasDerivAt_paramTruncProb_left f g hu (f u))
    rw [hα_self, inv_mul_eq_div] at h1
    exact h1.neg
  have hd_f : HasDerivAt
      (fun t ↦ ∑ z ∈ xSupport Δ ω, empFStar obs z * Real.log (Function.update f u t z))
      (empFStar obs u / f u) (f u) := by
    have heq : (fun t ↦ ∑ z ∈ xSupport Δ ω, empFStar obs z * Real.log (Function.update f u t z)) =
        fun t ↦ empFStar obs u * Real.log t +
          ∑ z ∈ (xSupport Δ ω).erase u, empFStar obs z * Real.log (f z) :=
      funext (sum_update_split hu (empFStar obs) Real.log f)
    rw [heq]
    convert ((Real.hasDerivAt_log hfu.ne').const_mul (empFStar obs u)).add_const _ using 1
    rw [div_eq_mul_inv]
  have heq_tot : (fun t ↦ scaledLogLikelihood Δ m ω obs (Function.update f u t) g) =
      fun t ↦ (-Real.log (paramTruncProb Δ m ω (Function.update f u t) g) +
        ∑ z ∈ xSupport Δ ω, empFStar obs z * Real.log (Function.update f u t z)) +
        ∑ v ∈ ySupport Δ m, empGStar obs v * Real.log (g v) :=
    funext fun _ ↦ scaledLogLikelihood_eq_marginals hobs _ _
  rw [heq_tot]
  convert (hd_α.add hd_f).add_const _ using 1
  ring

/-- Coordinate partial derivative of `scaledLogLikelihood` with respect to `g v` for
`v ∈ ySupport Δ m`. -/
theorem hasDerivAt_scaledLogLikelihood_right {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) {f g : ℕ → ℝ} {v : ℕ} (hv : v ∈ ySupport Δ m)
    (hgv : 0 < g v) (hα : 0 < paramTruncProb Δ m ω f g) :
    HasDerivAt (fun t ↦ scaledLogLikelihood Δ m ω obs f (Function.update g v t))
      (empGStar obs v / g v -
        (∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u) / paramTruncProb Δ m ω f g) (g v) := by
  have hα_self : paramTruncProb Δ m ω f (Function.update g v (g v)) = paramTruncProb Δ m ω f g := by
    rw [Function.update_eq_self]
  have hd_α : HasDerivAt (fun t ↦ -Real.log (paramTruncProb Δ m ω f (Function.update g v t)))
      (-((∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u) / paramTruncProb Δ m ω f g)) (g v) := by
    have h1 := (Real.hasDerivAt_log (hα_self.symm ▸ hα.ne')).comp (g v)
      (hasDerivAt_paramTruncProb_right f g hv (g v))
    rw [hα_self, inv_mul_eq_div] at h1
    exact h1.neg
  have hd_g : HasDerivAt
      (fun t ↦ ∑ z ∈ ySupport Δ m, empGStar obs z * Real.log (Function.update g v t z))
      (empGStar obs v / g v) (g v) := by
    have heq : (fun t ↦ ∑ z ∈ ySupport Δ m, empGStar obs z * Real.log (Function.update g v t z)) =
        fun t ↦ empGStar obs v * Real.log t +
          ∑ z ∈ (ySupport Δ m).erase v, empGStar obs z * Real.log (g z) :=
      funext (sum_update_split hv (empGStar obs) Real.log g)
    rw [heq]
    convert ((Real.hasDerivAt_log hgv.ne').const_mul (empGStar obs v)).add_const _ using 1
    rw [div_eq_mul_inv]
  have heq_tot : (fun t ↦ scaledLogLikelihood Δ m ω obs f (Function.update g v t)) =
      fun t ↦ (-Real.log (paramTruncProb Δ m ω f (Function.update g v t)) +
        ∑ u ∈ xSupport Δ ω, empFStar obs u * Real.log (f u)) +
        ∑ z ∈ ySupport Δ m, empGStar obs z * Real.log (Function.update g v t z) :=
    funext fun _ ↦ scaledLogLikelihood_eq_marginals hobs _ _
  rw [heq_tot]
  convert (hd_α.add_const _).add hd_g using 1
  ring

/-- Interior stationarity predicate: `(f, g) ∈ simplexInteriorParamSet Δ m ω` and all coordinate
partial derivatives of `scaledLogLikelihood` on `xSupport Δ ω` and `ySupport Δ m` vanish. -/
def IsStationaryParam (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (f g : ℕ → ℝ) : Prop :=
  (f, g) ∈ simplexInteriorParamSet Δ m ω ∧
    (∀ u ∈ xSupport Δ ω,
      deriv (fun t ↦ scaledLogLikelihood Δ m ω obs (Function.update f u t) g) (f u) = 0) ∧
    (∀ v ∈ ySupport Δ m,
      deriv (fun t ↦ scaledLogLikelihood Δ m ω obs f (Function.update g v t)) (g v) = 0)

lemma isStationaryParam_def (Δ m ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (f g : ℕ → ℝ) :
    IsStationaryParam Δ m ω obs f g ↔
      (f, g) ∈ simplexInteriorParamSet Δ m ω ∧
        (∀ u ∈ xSupport Δ ω,
          deriv (fun t ↦ scaledLogLikelihood Δ m ω obs (Function.update f u t) g) (f u) = 0) ∧
        (∀ v ∈ ySupport Δ m,
          deriv (fun t ↦ scaledLogLikelihood Δ m ω obs f (Function.update g v t)) (g v) = 0) := by
  rfl

/-- Algebraic characterization of `IsStationaryParam` in terms of coordinate score equations
when `0 < m`, `Δ + m ≤ ω`, and all observations lie in `trapezoid Δ m ω`. -/
theorem isStationaryParam_iff {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ} {f g : ℕ → ℝ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    IsStationaryParam Δ m ω obs f g ↔
      (f, g) ∈ simplexInteriorParamSet Δ m ω ∧
        (∀ u ∈ xSupport Δ ω,
          empFStar obs u / f u -
            (∑ v ∈ (ySupport Δ m).filter (· ≤ u), g v) / paramTruncProb Δ m ω f g = 0) ∧
        (∀ v ∈ ySupport Δ m,
          empGStar obs v / g v -
            (∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), f u) / paramTruncProb Δ m ω f g = 0) := by
  rw [isStationaryParam_def]
  refine and_congr_right fun hp ↦ ?_
  have hα := paramTruncProb_pos_of_mem_simplexInteriorParamSet hm hm_le hp
  rcases mem_simplexInteriorParamSet.mp hp with ⟨hf_pos, _, _, hg_pos, _, _⟩
  refine and_congr (forall₂_congr fun u hu ↦ ?_) (forall₂_congr fun v hv ↦ ?_)
  · rw [(hasDerivAt_scaledLogLikelihood_left hobs hu (hf_pos u hu) hα).deriv]
  · rw [(hasDerivAt_scaledLogLikelihood_right hobs hv (hg_pos v hv) hα).deriv]

/-! ### Empirical reconstructed probability mass functions and measures -/

/-- Empirical reconstructed lifetime pmf
`\hat{f}_n(u) = \hat{\lambda}_n(u) \prod_{k = \Delta + 1}^{u - 1} (1 - \hat{\lambda}_n(k))` on
`xSupport Δ ω`, and `0` outside. -/
noncomputable def empPmfX (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (u : ℕ) : ℝ :=
  if u ∈ xSupport Δ ω then empHazard obs u * ∏ k ∈ Finset.Ico (Δ + 1) u, (1 - empHazard obs k)
  else 0

/-- Empirical reconstructed truncation pmf
`\hat{g}_n(v) = \hat{\beta}_n(v) \prod_{k = v + 1}^{\Delta + m} (1 - \hat{\beta}_n(k))` on
`ySupport Δ m`, and `0` outside. -/
noncomputable def empPmfY (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (v : ℕ) : ℝ :=
  if v ∈ ySupport Δ m then empRevHazard obs v * ∏ k ∈ Finset.Ioc v (Δ + m), (1 - empRevHazard obs k)
  else 0

/-- Empirical reconstructed lifetime measure on `ℕ` with pmf `empPmfX Δ ω obs`. -/
noncomputable def empMeasureX (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) : Measure ℕ :=
  ∑ u ∈ xSupport Δ ω, ENNReal.ofReal (empPmfX Δ ω obs u) • Measure.dirac u

/-- Empirical reconstructed truncation measure on `ℕ` with pmf `empPmfY Δ m obs`. -/
noncomputable def empMeasureY (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) : Measure ℕ :=
  ∑ v ∈ ySupport Δ m, ENNReal.ofReal (empPmfY Δ m obs v) • Measure.dirac v

lemma empPmfX_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (u : ℕ) :
    empPmfX Δ ω obs u =
      if u ∈ xSupport Δ ω then empHazard obs u * ∏ k ∈ Finset.Ico (Δ + 1) u, (1 - empHazard obs k)
      else 0 := by rfl

lemma empPmfY_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (v : ℕ) :
    empPmfY Δ m obs v =
      if v ∈ ySupport Δ m then
        empRevHazard obs v * ∏ k ∈ Finset.Ioc v (Δ + m), (1 - empRevHazard obs k)
      else 0 := by rfl

lemma empMeasureX_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empMeasureX Δ ω obs =
      ∑ u ∈ xSupport Δ ω, ENNReal.ofReal (empPmfX Δ ω obs u) • Measure.dirac u := by rfl

lemma empMeasureY_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empMeasureY Δ m obs =
      ∑ v ∈ ySupport Δ m, ENNReal.ofReal (empPmfY Δ m obs v) • Measure.dirac v := by rfl

/-- Telescoping tail-product identity relating partial sums of `empPmfX` to products of
`1 - empHazard`. -/
lemma one_sub_sum_empPmfX {Δ ω n : ℕ} (obs : Fin n → ℕ × ℕ) {r : ℕ} (hr : r ≤ ω + 1) :
    1 - ∑ u ∈ Finset.Ico (Δ + 1) r, empPmfX Δ ω obs u =
      ∏ k ∈ Finset.Ico (Δ + 1) r, (1 - empHazard obs k) := by
  induction r with
  | zero => simp
  | succ z ih =>
    by_cases hz : z < Δ + 1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.prod_empty, sub_zero]
    · push Not at hz
      have hmem : z ∈ xSupport Δ ω := mem_xSupport.mpr ⟨hz, by omega⟩
      rw [Finset.sum_Ico_succ_top hz, Finset.prod_Ico_succ_top hz,
        empPmfX_def, ite_eq_left hmem]
      have ihz := ih (by omega)
      linarith [ihz]

/-- Reverse telescoping identity `1 - \sum_{z = v + 1}^{\Delta + m} \hat{g}_n(z) =
\prod_{k = v + 1}^{\Delta + m} (1 - \hat{\beta}_n(k))` for `Δ ≤ v`. -/
lemma one_sub_sum_empPmfY {Δ m n : ℕ} (obs : Fin n → ℕ × ℕ) {v : ℕ} (hv : Δ ≤ v) :
    1 - ∑ z ∈ Finset.Ioc v (Δ + m), empPmfY Δ m obs z =
      ∏ k ∈ Finset.Ioc v (Δ + m), (1 - empRevHazard obs k) := by
  by_cases hle : Δ + m ≤ v
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.prod_empty, sub_zero]
  · push Not at hle
    suffices ∀ d y, Δ ≤ y → y + d = Δ + m →
        1 - ∑ z ∈ Finset.Ioc y (Δ + m), empPmfY Δ m obs z =
          ∏ k ∈ Finset.Ioc y (Δ + m), (1 - empRevHazard obs k) from
      this (Δ + m - v) v hv (by omega)
    intro d; induction d with
    | zero =>
      intro y _ hyd; have hy : y = Δ + m := by omega
      rw [hy, Finset.Ioc_self, Finset.sum_empty, Finset.prod_empty, sub_zero]
    | succ d ih =>
      intro y hy hyd
      have hIoc : Finset.Ioc y (Δ + m) = insert (y + 1) (Finset.Ioc (y + 1) (Δ + m)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hmem : y + 1 ∈ ySupport Δ m := mem_ySupport.mpr ⟨by omega, by omega⟩
      rw [hIoc, Finset.sum_insert (by simp), Finset.prod_insert (by simp),
        empPmfY_def, ite_eq_left hmem]
      have ihy := ih (y + 1) (by omega) (by omega)
      linarith [ihy]

/-- Observing the south-east corner `(ω, Δ + 1)` at least once (`0 < empPMF obs ω (Δ + 1)`)
automatically implies the risk-set overlap condition on `Finset.Ico (Δ + 1) ω`. -/
theorem empJointAtRisk_succ_pos_of_empPMF_top_bot_pos {Δ ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hpos : 0 < empPMF obs ω (Δ + 1)) :
    ∀ k ∈ Finset.Ico (Δ + 1) ω, 0 < empJointAtRisk obs k (k + 1) := by
  intro k hk
  have hk_mem := Finset.mem_Ico.mp hk
  refine lt_of_lt_of_le hpos ?_
  rw [empPMF_def, empJointAtRisk_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  by_cases hi : obs i = (ω, Δ + 1)
  · have hcond : (obs i).2 ≤ min k (k + 1) ∧ max k (k + 1) ≤ (obs i).1 := by
      rw [hi]; simp only [Nat.min_eq_left (Nat.le_succ k), Nat.max_eq_right (Nat.le_succ k)]
      exact ⟨hk_mem.1, hk_mem.2⟩
    rw [ite_eq_left hi, ite_eq_left hcond]
  · rw [ite_eq_right hi]; split_ifs <;> norm_num

end Papers.arxiv_2108_04854
