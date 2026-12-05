module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04274.Lemmas
public import Papers.arxiv_2111_04274.SevastyanovAndExamples

/-!
# Section 4.1–4.2: Multi-Dimensional Generating Functions and Lemma 5

Formalizes the multi-dimensional probability generating functions $P_k(\bar t, \bar z)$,
$Q_k(\bar t, \bar z)$, $P_k^*(t, \bar y, \bar z)$, $Q_k^*(t, \bar y, \bar z)$, the conditioned
multi-time generating function $\mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)} \mid Z(t) > 0)$,
shifted multi-time functions $P_k(t)$ and $Q_k(t)$, parameters $g_k$ and $h_k$, two-sided
comparison bounds with $Q(t)$, the multi-time branching decomposition
(4.5), Lemma 5, the quadratic equation $b h_k^2 = a h_k + d g_k$,
and the Section 4.2 conditioned generating function decompositions from Serik Sagitov,
*Critical branching as a pure death process coming down from infinity* (`arXiv:2111.04274`,
lines 775–935).

## Main declarations

- `Papers.arxiv_2111_04274.gwoMultiPGF`, `Papers.arxiv_2111_04274.gwoMultiQ`,
  `Papers.arxiv_2111_04274.gwoMultiStarPGF`, `Papers.arxiv_2111_04274.gwoMultiStarQ`,
  `Papers.arxiv_2111_04274.gwoCondMultiPGF`, `Papers.arxiv_2111_04274.gwoShiftedMultiPGF`,
  `Papers.arxiv_2111_04274.gwoShiftedMultiQ`:
  multi-dimensional generating functions $P_k$, $Q_k$, $P_k^*$, $Q_k^*$ ((4.1) `\label{Q*}`),
  conditioned PGF, and shifted multi-time generating functions $P_k(t)$ and $Q_k(t)$
  ((4.2) `\label{krik}`).
- `Papers.arxiv_2111_04274.gwoGk`, `Papers.arxiv_2111_04274.gwoHk`,
  `Papers.arxiv_2111_04274.gwoLifespanInterval`, `Papers.arxiv_2111_04274.gwoWk`,
  `Papers.arxiv_2111_04274.gwoDk`:
  multi-time asymptotic weight $g_k$ and constant $h_k$ ((4.3) `\label{hk}`), lifespan intervals
  $\{t_i < L \le t_{i+1}\}$, and Lemma 5 functionals $W_k(t)$ ((4.7) `\label{tWt}`) and
  $D_k(u, t)$ ((4.8) `\label{tDut}`).
- `Papers.arxiv_2111_04274.gwoMultiPGF_eq_apes`:
  multi-time branching equation (4.5).
- `Papers.arxiv_2111_04274.gwoPhi_gwoHk_eq_lemma5`:
  Lemma 5 (`\label{fad}`, equation (4.6) `\label{arr}`).
- `Papers.arxiv_2111_04274.gwoGk_pos`, `Papers.arxiv_2111_04274.gwoHk_eq_quad_root`,
  `Papers.arxiv_2111_04274.gwoHk_quad_eq`:
  positivity $g_k > 0$, radical form of $h_k$, and quadratic equation $b h_k^2 = a h_k + d g_k$.
- `Papers.arxiv_2111_04274.gwoCondMultiPGF_eq_of_pivotal`,
  `Papers.arxiv_2111_04274.gwoCondMultiPGF_eq_of_ge_one`,
  `Papers.arxiv_2111_04274.gwoMultiStarPGF_eq_gwoMultiPGF_snoc`,
  `Papers.arxiv_2111_04274.gwoMultiStarQ_eq_gwoMultiQ_snoc`:
  Section 4.2 conditioned generating function decompositions.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Multi-Dimensional Generating Function Definitions (Section 4.1) -/

/-- $k$-dimensional probability generating function
$P_k(\bar t, \bar z) := \mathrm{E}(z_1^{Z(t_1)} \cdots z_k^{Z(t_k)})$ from Section 4 (line 779). -/
def gwoMultiPGF (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec zVec : Fin k → ℝ) : ℝ :=
  ∫ ω, (∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) ∂gwoTreeMeasure μ

/-- Definitional unfolding of `gwoMultiPGF`. -/
theorem gwoMultiPGF_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec zVec : Fin k → ℝ) :
    gwoMultiPGF μ k tVec zVec =
      ∫ ω, (∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) ∂gwoTreeMeasure μ := by rfl

/-- Complementary $k$-dimensional generating function
$Q_k(\bar t, \bar z) := 1 - P_k(\bar t, \bar z)$ from (4.1) (`\label{Q*}`, line 792). -/
def gwoMultiQ (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec zVec : Fin k → ℝ) : ℝ :=
  1 - gwoMultiPGF μ k tVec zVec

/-- Definitional unfolding of `gwoMultiQ`. -/
theorem gwoMultiQ_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec zVec : Fin k → ℝ) :
    gwoMultiQ μ k tVec zVec = 1 - gwoMultiPGF μ k tVec zVec := by rfl

/-- Extinction-restricted $k$-dimensional generating function
$P_k^*(t, \bar y, \bar z) := \mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)}; Z(t) = 0)$
from Section 4 (line 786). -/
def gwoMultiStarPGF (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ) (yVec zVec : Fin k → ℝ) : ℝ :=
  ∫ ω in {ω | gwoPopReal ω t = 0},
    (∏ i : Fin k, zVec i ^ gwoPopReal ω (t * yVec i)) ∂gwoTreeMeasure μ

/-- Definitional unfolding of `gwoMultiStarPGF`. -/
theorem gwoMultiStarPGF_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ)
    (yVec zVec : Fin k → ℝ) :
    gwoMultiStarPGF μ k t yVec zVec =
      ∫ ω in {ω | gwoPopReal ω t = 0},
        (∏ i : Fin k, zVec i ^ gwoPopReal ω (t * yVec i)) ∂gwoTreeMeasure μ := by rfl

/-- Complementary extinction-restricted generating function
$Q_k^*(t, \bar y, \bar z) := 1 - P_k^*(t, \bar y, \bar z)$ from (4.1) (`\label{Q*}`, line 792). -/
def gwoMultiStarQ (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ) (yVec zVec : Fin k → ℝ) : ℝ :=
  1 - gwoMultiStarPGF μ k t yVec zVec

/-- Definitional unfolding of `gwoMultiStarQ`. -/
theorem gwoMultiStarQ_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ)
    (yVec zVec : Fin k → ℝ) :
    gwoMultiStarQ μ k t yVec zVec = 1 - gwoMultiStarPGF μ k t yVec zVec := by rfl

/-- Survival-conditioned $k$-dimensional probability generating function
$\mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)} \mid Z(t) > 0)$ from Section 4.2 (line 914). -/
def gwoCondMultiPGF (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ) (yVec zVec : Fin k → ℝ) : ℝ :=
  (∫ ω in {ω | 0 < gwoPopReal ω t},
    (∏ i : Fin k, zVec i ^ gwoPopReal ω (t * yVec i)) ∂gwoTreeMeasure μ) /
    gwoSurvivalProbReal μ t

/-- Definitional unfolding of `gwoCondMultiPGF`. -/
theorem gwoCondMultiPGF_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (t : ℝ)
    (yVec zVec : Fin k → ℝ) :
    gwoCondMultiPGF μ k t yVec zVec =
      (∫ ω in {ω | 0 < gwoPopReal ω t},
        (∏ i : Fin k, zVec i ^ gwoPopReal ω (t * yVec i)) ∂gwoTreeMeasure μ) /
        gwoSurvivalProbReal μ t := by rfl

/-- Time-shifted $k$-dimensional generating function
$P_k(t) := P_k(t + \bar t, \bar z)$ from Section 4 (lines 781 and 844). -/
def gwoShiftedMultiPGF (μ : Measure (ℕ × List ℕ)) (k : ℕ)
    (tShift zVec : Fin k → ℝ) (t : ℝ) : ℝ :=
  gwoMultiPGF μ k (fun i ↦ t + tShift i) zVec

/-- Definitional unfolding of `gwoShiftedMultiPGF`. -/
theorem gwoShiftedMultiPGF_def (μ : Measure (ℕ × List ℕ)) (k : ℕ)
    (tShift zVec : Fin k → ℝ) (t : ℝ) :
    gwoShiftedMultiPGF μ k tShift zVec t =
      gwoMultiPGF μ k (fun i ↦ t + tShift i) zVec := by rfl

/-- Time-shifted complementary generating function
$Q_k(t) := Q_k(t + \bar t, \bar z) = 1 - P_k(t)$ from (4.2) (`\label{krik}`, line 796). -/
def gwoShiftedMultiQ (μ : Measure (ℕ × List ℕ)) (k : ℕ)
    (tShift zVec : Fin k → ℝ) (t : ℝ) : ℝ :=
  gwoMultiQ μ k (fun i ↦ t + tShift i) zVec

/-- Definitional unfolding of `gwoShiftedMultiQ`. -/
theorem gwoShiftedMultiQ_def (μ : Measure (ℕ × List ℕ)) (k : ℕ)
    (tShift zVec : Fin k → ℝ) (t : ℝ) :
    gwoShiftedMultiQ μ k tShift zVec t =
      gwoMultiQ μ k (fun i ↦ t + tShift i) zVec := by rfl

/-- Multi-time weight $g_k(\bar y, \bar z) := \sum_{i=1}^k z_1 \cdots z_{i-1} (1 - z_i) y_i^{-2}$
from (4.3) (`\label{hk}`, line 800). -/
def gwoGk (k : ℕ) (yVec zVec : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) / (yVec i ^ 2)

/-- Definitional unfolding of `gwoGk`. -/
theorem gwoGk_def (k : ℕ) (yVec zVec : Fin k → ℝ) :
    gwoGk k yVec zVec =
      ∑ i : Fin k,
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) / (yVec i ^ 2) := by rfl

/-- Asymptotic multi-time constant
$h_k := h \frac{1 + \sqrt{1 + c g_k}}{1 + \sqrt{1 + c}}$ from (4.3) (`\label{hk}`, line 800). -/
def gwoHk (μ : Measure (ℕ × List ℕ)) (d : ℝ) (k : ℕ) (yVec zVec : Fin k → ℝ) : ℝ :=
  asymptoticSurvivalConst μ d *
    (1 + Real.sqrt (1 + gwoCompoundParam μ d * gwoGk k yVec zVec)) /
    (1 + Real.sqrt (1 + gwoCompoundParam μ d))

/-- Definitional unfolding of `gwoHk`. -/
theorem gwoHk_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) (k : ℕ) (yVec zVec : Fin k → ℝ) :
    gwoHk μ d k yVec zVec =
      asymptoticSurvivalConst μ d *
        (1 + Real.sqrt (1 + gwoCompoundParam μ d * gwoGk k yVec zVec)) /
        (1 + Real.sqrt (1 + gwoCompoundParam μ d)) := by rfl

/-- Founder lifespan interval $\{t_i < L \le t_{i+1}\}$ (with $t_{k+1} = \infty$) appearing in
(4.5) (`\label{apes}`, line 826) and Lemma 5 (`\label{fad}`, line 847). -/
def gwoLifespanInterval (k : ℕ) (tVec : Fin k → ℝ) (i : Fin k) : Set (ℕ × List ℕ) :=
  if h : i.val + 1 < k then
    {r : ℕ × List ℕ | tVec i < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ tVec ⟨i.val + 1, h⟩}
  else
    {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)}

/-- Definitional unfolding of `gwoLifespanInterval`. -/
theorem gwoLifespanInterval_def (k : ℕ) (tVec : Fin k → ℝ) (i : Fin k) :
    gwoLifespanInterval k tVec i =
      if h : i.val + 1 < k then
        {r : ℕ × List ℕ | tVec i < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ tVec ⟨i.val + 1, h⟩}
      else
        {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} := by rfl

/-- Random variable
$W_k(t) := (1 - h_k t^{-1})^N + N h_k t^{-1} - \sum_{j=1}^N Q_k(t - \tau_j) -
\prod_{j=1}^N P_k(t - \tau_j)$ from Lemma 5 ((4.7) `\label{tWt}`, line 852). -/
def gwoWk (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tShift zVec : Fin k → ℝ)
    (hk t : ℝ) (r : ℕ × List ℕ) : ℝ :=
  (1 - hk * t⁻¹) ^ r.2.length + (r.2.length : ℝ) * hk * t⁻¹ -
    (∑ j ∈ Finset.range r.2.length,
      gwoShiftedMultiQ μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) -
    (∏ j ∈ Finset.range r.2.length,
      gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ)))

/-- Definitional unfolding of `gwoWk`. -/
theorem gwoWk_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tShift zVec : Fin k → ℝ)
    (hk t : ℝ) (r : ℕ × List ℕ) :
    gwoWk μ k tShift zVec hk t r =
      (1 - hk * t⁻¹) ^ r.2.length + (r.2.length : ℝ) * hk * t⁻¹ -
        (∑ j ∈ Finset.range r.2.length,
          gwoShiftedMultiQ μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) -
        (∏ j ∈ Finset.range r.2.length,
          gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) := by rfl

/-- Remainder functional $D_k(u, t)$ from Lemma 5 ((4.8) `\label{tDut}`, lines 856–858):
$D_k(u, t) := \mathrm{E}(1 - \prod_{j=1}^N P_k(t - \tau_j); u < L \le t) +
\mathrm{E}((1 - h_k t^{-1})^N - 1 + N h_k t^{-1}; L > u) +
\sum_{i=1}^k z_1 \cdots z_i \mathrm{E}(1 - \prod_{j=1}^N P_k(t - \tau_j);
t + t_i < L \le t + t_{i+1})$. -/
def gwoDk (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tShift zVec : Fin k → ℝ)
    (hk u t : ℝ) : ℝ :=
  (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t},
    (1 - ∏ j ∈ Finset.range r.2.length,
      gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ∂μ) +
  (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
    ((1 - hk * t⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * hk * t⁻¹) ∂μ) +
  ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
    ∫ r in gwoLifespanInterval k (fun m ↦ t + tShift m) i,
      (1 - ∏ j ∈ Finset.range r.2.length,
        gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ∂μ

/-- Definitional unfolding of `gwoDk`. -/
theorem gwoDk_def (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tShift zVec : Fin k → ℝ)
    (hk u t : ℝ) :
    gwoDk μ k tShift zVec hk u t =
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t},
        (1 - ∏ j ∈ Finset.range r.2.length,
          gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ∂μ) +
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
        ((1 - hk * t⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * hk * t⁻¹) ∂μ) +
      ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k (fun m ↦ t + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ∂μ := by rfl

/-! ### 2. Range and Monotonicity Bounds on $P_k$ and $Q_k$ (Lines 808–818) -/

private lemma measurable_gwoMultiPGF_integrand (k : ℕ) (tVec zVec : Fin k → ℝ) :
    Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_of_countable (fun n : ℕ ↦ zVec i ^ n)).comp (measurable_gwoPopReal (tVec i))

private lemma gwoMultiPGF_integrand_nonneg {k : ℕ} (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (ω : List ℕ → ℕ × List ℕ) :
    0 ≤ ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i) :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz0 i) _

private lemma prod_le_one_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ih0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ih1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma gwoMultiPGF_integrand_le_one {k : ℕ} (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (ω : List ℕ → ℕ × List ℕ) :
    (∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) ≤ 1 :=
  prod_le_one_of_le Finset.univ _ (fun i _ ↦ pow_nonneg (hz0 i) _)
    (fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i))

private lemma integrable_gwoMultiPGF_integrand (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    Integrable (fun ω : List ℕ → ℕ × List ℕ ↦ ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i))
      (gwoTreeMeasure μ) :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_gwoMultiPGF_integrand k tVec zVec).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (gwoMultiPGF_integrand_nonneg tVec hz0 ω)]
      exact gwoMultiPGF_integrand_le_one tVec hz0 hz1 ω)

/-- Nonnegativity $0 \le P_k(\bar t, \bar z)$ when $z_i \ge 0$. -/
theorem gwoMultiPGF_nonneg (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec : Fin k → ℝ)
    {zVec : Fin k → ℝ} (hz0 : ∀ i, 0 ≤ zVec i) :
    0 ≤ gwoMultiPGF μ k tVec zVec := by
  rw [gwoMultiPGF_def]
  exact integral_nonneg (gwoMultiPGF_integrand_nonneg tVec hz0)

/-- Upper bound $P_k(\bar t, \bar z) \le 1$ when $z_i \in [0, 1]$. -/
theorem gwoMultiPGF_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    (k : ℕ) (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    gwoMultiPGF μ k tVec zVec ≤ 1 := by
  rw [gwoMultiPGF_def]
  calc (∫ ω, (∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) ∂gwoTreeMeasure μ)
      ≤ ∫ _ω, (1 : ℝ) ∂gwoTreeMeasure μ :=
        integral_mono (integrable_gwoMultiPGF_integrand μ tVec hz0 hz1)
          (integrable_const 1) (gwoMultiPGF_integrand_le_one tVec hz0 hz1)
    _ = 1 := by simp

/-- Nonnegativity $0 \le Q_k(\bar t, \bar z)$ when $z_i \in [0, 1]$. -/
theorem gwoMultiQ_nonneg (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    (k : ℕ) (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    0 ≤ gwoMultiQ μ k tVec zVec := by
  rw [gwoMultiQ_def]; linarith [gwoMultiPGF_le_one μ k tVec hz0 hz1]

/-- Upper bound $Q_k(\bar t, \bar z) \le 1$ when $z_i \ge 0$. -/
theorem gwoMultiQ_le_one (μ : Measure (ℕ × List ℕ)) (k : ℕ) (tVec : Fin k → ℝ)
    {zVec : Fin k → ℝ} (hz0 : ∀ i, 0 ≤ zVec i) :
    gwoMultiQ μ k tVec zVec ≤ 1 := by
  rw [gwoMultiQ_def]; linarith [gwoMultiPGF_nonneg μ k tVec hz0]

/-- Complementary identity $P_k(t) + Q_k(t) = 1$ for the shifted multi-time generating functions. -/
theorem gwoShiftedMultiPGF_add_gwoShiftedMultiQ (μ : Measure (ℕ × List ℕ)) (k : ℕ)
    (tShift zVec : Fin k → ℝ) (t : ℝ) :
    gwoShiftedMultiPGF μ k tShift zVec t + gwoShiftedMultiQ μ k tShift zVec t = 1 := by
  rw [gwoShiftedMultiPGF_def, gwoShiftedMultiQ_def, gwoMultiQ_def]; ring

/-- Lower comparison bound (line 817):
$(1 - z_1) Q(t) \le \mathrm{E}(1 - z_1^{Z(t)}) = Q_1(t; z_1)$. -/
theorem mul_gwoSurvivalProb_le_gwoMultiQ_one (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    (1 - zVec ⟨0, hk⟩) * gwoSurvivalProb μ t ≤
      gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ zVec ⟨0, hk⟩) := by
  let z₀ : ℝ := zVec ⟨0, hk⟩
  have hz₀0 : 0 ≤ z₀ := hz0 ⟨0, hk⟩
  have hz₀1 : z₀ ≤ 1 := hz1 ⟨0, hk⟩
  have hmeas_pos : MeasurableSet {ω : List ℕ → ℕ × List ℕ | 0 < gwoPop ω t} :=
    (measurable_gwoPop t) measurableSet_Ioi
  have hQ : (1 - z₀) * gwoSurvivalProb μ t =
      ∫ ω, ({ω : List ℕ → ℕ × List ℕ | 0 < gwoPop ω t}.indicator (fun _ ↦ 1 - z₀) ω)
        ∂gwoTreeMeasure μ := by
    rw [integral_indicator hmeas_pos, setIntegral_const,
      smul_eq_mul, mul_comm, ← gwoSurvivalProb_def]
  have hM : gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ z₀) =
      ∫ ω, (1 - z₀ ^ gwoPop ω t) ∂gwoTreeMeasure μ := by
    rw [gwoMultiQ_def, gwoMultiPGF_def]
    have h1 : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂gwoTreeMeasure μ := by simp
    have hint : Integrable (fun ω : List ℕ → ℕ × List ℕ ↦ ∏ _i : Fin 1, z₀ ^ gwoPopReal ω (t : ℝ))
        (gwoTreeMeasure μ) :=
      integrable_gwoMultiPGF_integrand μ (fun _ : Fin 1 ↦ (t : ℝ)) (fun _ ↦ hz₀0) (fun _ ↦ hz₀1)
    rw [h1, ← integral_sub (integrable_const 1) hint]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  rw [hQ, hM]
  have hint_rhs : Integrable (fun ω : List ℕ → ℕ × List ℕ ↦ 1 - z₀ ^ gwoPop ω t)
      (gwoTreeMeasure μ) := by
    have hEq : (fun ω : List ℕ → ℕ × List ℕ ↦ 1 - z₀ ^ gwoPop ω t) =
        fun ω ↦ 1 - ∏ _i : Fin 1, z₀ ^ gwoPopReal ω (t : ℝ) := by
      ext ω; simp
    rw [hEq]
    exact (integrable_const 1).sub
      (integrable_gwoMultiPGF_integrand μ (fun _ : Fin 1 ↦ (t : ℝ)) (fun _ ↦ hz₀0) (fun _ ↦ hz₀1))
  refine integral_mono
    ((integrable_const (1 - z₀)).indicator hmeas_pos)
    hint_rhs fun ω ↦ ?_
  by_cases hpos : 0 < gwoPop ω t
  · rw [Set.indicator_of_mem hpos]
    have hpow : z₀ ^ gwoPop ω t ≤ z₀ ^ 1 :=
      pow_le_pow_of_le_one hz₀0 hz₀1 hpos
    rw [pow_one] at hpow; linarith
  · rw [Set.indicator_of_notMem hpos]
    have hpow : z₀ ^ gwoPop ω t ≤ 1 := pow_le_one₀ hz₀0 hz₀1
    linarith

/-- Monotonicity comparison bound (line 815):
$Q_1(t; z_1) = \mathrm{E}(1 - z_1^{Z(t)}) \le Q_k(t)$ when $t_1 = 0$ and $z_i \in [0, 1]$. -/
theorem gwoMultiQ_one_le_gwoShiftedMultiQ (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (tShift : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ zVec ⟨0, hk⟩) ≤
      gwoShiftedMultiQ μ k tShift zVec (t : ℝ) := by
  rw [gwoShiftedMultiQ_def, gwoMultiQ_def, gwoMultiQ_def]
  suffices hle : gwoMultiPGF μ k (fun i ↦ (t : ℝ) + tShift i) zVec ≤
      gwoMultiPGF μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ zVec ⟨0, hk⟩) by linarith
  rw [gwoMultiPGF_def, gwoMultiPGF_def]
  refine integral_mono
    (integrable_gwoMultiPGF_integrand μ (fun i ↦ (t : ℝ) + tShift i) hz0 hz1)
    (integrable_gwoMultiPGF_integrand μ (fun _ : Fin 1 ↦ (t : ℝ))
      (fun _ ↦ hz0 ⟨0, hk⟩) (fun _ ↦ hz1 ⟨0, hk⟩)) fun ω ↦ ?_
  rw [Fin.prod_univ_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hk⟩),
    ht0, add_zero]
  have h1 : ∏ i ∈ Finset.univ.erase ⟨0, hk⟩, zVec i ^ gwoPopReal ω ((t : ℝ) + tShift i) ≤ 1 :=
    prod_le_one_of_le (Finset.univ.erase ⟨0, hk⟩) _ (fun i _ ↦ pow_nonneg (hz0 i) _)
      (fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i))
  exact mul_le_of_le_one_right (pow_nonneg (hz0 ⟨0, hk⟩) _) h1

private lemma ae_all_orderedBirthLife' (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    ∀ᵐ ω ∂gwoTreeMeasure μ, ∀ u : List ℕ, IsOrderedBirthLife (ω u) :=
  ae_all_iff.mpr fun u ↦ (measurePreserving_eval_gwoTreeMeasure μ u).quasiMeasurePreserving.ae
    IsGWOLifeLaw.ae_orderedBirthLife

/-- Upper comparison bound (line 813):
$Q_k(t) \le Q(t)$ when $t_i \ge 0$ and $z_i \in [0, 1]$. -/
theorem gwoShiftedMultiQ_le_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    (k : ℕ) (tShift : Fin k → ℝ) (htShift : ∀ i, 0 ≤ tShift i)
    {zVec : Fin k → ℝ} (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    gwoShiftedMultiQ μ k tShift zVec (t : ℝ) ≤ gwoSurvivalProb μ t := by
  have hsum := gwoExtinctionProb_add_gwoSurvivalProb μ t
  rw [gwoShiftedMultiQ_def, gwoMultiQ_def]
  suffices hP : gwoExtinctionProb μ t ≤ gwoMultiPGF μ k (fun i ↦ (t : ℝ) + tShift i) zVec by
    linarith
  have hmeas0 : MeasurableSet {ω : List ℕ → ℕ × List ℕ | gwoPop ω t = 0} :=
    (measurable_gwoPop t) (measurableSet_singleton 0)
  have hExt : gwoExtinctionProb μ t =
      ∫ ω, ({ω : List ℕ → ℕ × List ℕ | gwoPop ω t = 0}.indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂gwoTreeMeasure μ := by
    rw [integral_indicator hmeas0, setIntegral_const, smul_eq_mul, mul_one, gwoExtinctionProb_def]
  rw [hExt, gwoMultiPGF_def]
  refine integral_mono_ae
    ((integrable_const (1 : ℝ)).indicator hmeas0)
    (integrable_gwoMultiPGF_integrand μ (fun i ↦ (t : ℝ) + tShift i) hz0 hz1) ?_
  filter_upwards [ae_all_orderedBirthLife' μ] with ω hω
  by_cases h0 : gwoPop ω t = 0
  · rw [Set.indicator_of_mem h0]
    have hprod : (∏ i : Fin k, zVec i ^ gwoPopReal ω ((t : ℝ) + tShift i)) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hti : 0 ≤ (t : ℝ) + tShift i := add_nonneg (Nat.cast_nonneg t) (htShift i)
      rw [gwoPopReal_of_nonneg ω hti]
      have hle : t ≤ Nat.floor ((t : ℝ) + tShift i) :=
        Nat.le_floor (le_add_of_nonneg_right (htShift i))
      rw [gwoPop_eq_zero_of_le hω hle h0, pow_zero]
    linarith
  · rw [Set.indicator_of_notMem h0]
    exact gwoMultiPGF_integrand_nonneg (fun i ↦ (t : ℝ) + tShift i) hz0 ω

/-- Combined two-sided comparison $(1 - z_1) Q(t) \le Q_k(t) \le Q(t)$ (lines 811–817). -/
theorem mul_gwoSurvivalProb_le_gwoShiftedMultiQ (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (tShift : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    (1 - zVec ⟨0, hk⟩) * gwoSurvivalProb μ t ≤
      gwoShiftedMultiQ μ k tShift zVec (t : ℝ) :=
  (mul_gwoSurvivalProb_le_gwoMultiQ_one μ hk hz0 hz1 t).trans
    (gwoMultiQ_one_le_gwoShiftedMultiQ μ hk tShift ht0 hz0 hz1 t)

/-! ### 3. Multi-Time Branching Equation (4.5) and Lemma 5 -/

private lemma gwoPopReal_eq_of_nonneg {ω : List ℕ → ℕ × List ℕ}
    (hω : IsOrderedBirthLife (ω [])) {s : ℝ} (hs : 0 ≤ s) :
    gwoPopReal ω s =
      (if s < ((ω []).1 : ℝ) then 1 else 0) +
        ∑ j ∈ Finset.range (ω []).2.length,
          gwoPopReal (gwoSubtree [j] ω) (s - ((ω []).2.getD j 0 : ℝ)) := by
  rw [gwoPopReal_of_nonneg ω hs, gwoPop_def]
  have h1 : (if Nat.floor s < (ω []).1 then 1 else 0) =
      if s < ((ω []).1 : ℝ) then 1 else 0 := by
    by_cases hlt : s < ((ω []).1 : ℝ)
    · have hfl : Nat.floor s < (ω []).1 := (Nat.floor_lt hs).mpr hlt
      simp [hlt, hfl]
    · have hfl : ¬ (Nat.floor s < (ω []).1) := fun h ↦ hlt ((Nat.floor_lt hs).mp h)
      simp [hlt, hfl]
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmem : (ω []).2.getD j 0 ∈ (ω []).2 := by
    have hj' : j < (ω []).2.length := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact List.getElem_mem hj'
  have hτ1 : 1 ≤ (ω []).2.getD j 0 := (((isOrderedBirthLife_iff (ω [])).mp hω).2.2 _ hmem).1
  set τ : ℕ := (ω []).2.getD j 0
  by_cases hle : (τ : ℝ) ≤ s
  · have hfl : τ ≤ Nat.floor s := Nat.le_floor hle
    have hcond : 1 ≤ τ ∧ τ ≤ Nat.floor s := ⟨hτ1, hfl⟩
    simp only [hcond, and_self, ↓reduceIte, gwoPopReal_of_nonneg _ (sub_nonneg.mpr hle)]
    have hsub : Nat.floor (s - (τ : ℝ)) = Nat.floor s - τ := by
      have hadd := Nat.floor_add_natCast (sub_nonneg.mpr hle) τ
      rw [sub_add_cancel] at hadd; omega
    rw [hsub]
  · have hlt : s < (τ : ℝ) := not_le.mp hle
    have hnot : ¬ (1 ≤ τ ∧ τ ≤ Nat.floor s) := fun h ↦
      hlt.not_ge ((Nat.cast_le.mpr h.2).trans (Nat.floor_le hs))
    simp only [hnot, ↓reduceIte, gwoPopReal_of_lt_zero _ (sub_lt_zero.mpr hlt)]

private lemma prod_pow_gwoPopReal_eq {ω : List ℕ → ℕ × List ℕ}
    (hω : IsOrderedBirthLife (ω [])) {k : ℕ} (tVec zVec : Fin k → ℝ)
    (ht0 : ∀ i, 0 ≤ tVec i) :
    (∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) =
      (∏ i : Fin k, zVec i ^ (if tVec i < ((ω []).1 : ℝ) then 1 else 0)) *
        ∏ j ∈ Finset.range (ω []).2.length,
          ∏ i : Fin k,
            zVec i ^ gwoPopReal (gwoSubtree [j] ω) (tVec i - ((ω []).2.getD j 0 : ℝ)) := by
  have hfactor : ∀ i : Fin k,
      zVec i ^ gwoPopReal ω (tVec i) =
        zVec i ^ (if tVec i < ((ω []).1 : ℝ) then 1 else 0) *
          ∏ j ∈ Finset.range (ω []).2.length,
            zVec i ^ gwoPopReal (gwoSubtree [j] ω) (tVec i - ((ω []).2.getD j 0 : ℝ)) := fun i ↦ by
    rw [gwoPopReal_eq_of_nonneg hω (ht0 i), pow_add, Finset.prod_pow_eq_pow_sum]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

private lemma mem_gwoLifespanInterval_iff_eq_max {k : ℕ} (tVec : Fin k → ℝ)
    (ht_mono : Monotone tVec) (r : ℕ × List ℕ)
    (hS : (Finset.univ.filter (fun m : Fin k ↦ tVec m < (r.1 : ℝ))).Nonempty) (i : Fin k) :
    r ∈ gwoLifespanInterval k tVec i ↔
      i = (Finset.univ.filter (fun m : Fin k ↦ tVec m < (r.1 : ℝ))).max' hS := by
  set S := Finset.univ.filter (fun m : Fin k ↦ tVec m < (r.1 : ℝ))
  set i₀ := S.max' hS
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS
  have hi₀_lt : tVec i₀ < (r.1 : ℝ) := (Finset.mem_filter.mp hi₀_mem).2
  have hle_i₀_iff : ∀ m : Fin k, tVec m < (r.1 : ℝ) ↔ m ≤ i₀ := fun m ↦
    ⟨fun hm ↦ Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩),
     fun hm ↦ lt_of_le_of_lt (ht_mono hm) hi₀_lt⟩
  rw [gwoLifespanInterval_def]
  split_ifs with h
  · simp only [Set.mem_ofPred_eq, not_lt.symm, hle_i₀_iff, Fin.lt_def, Fin.ext_iff]
    omega
  · simp only [Set.mem_ofPred_eq, hle_i₀_iff, Fin.le_def, Fin.ext_iff]
    have hi_top : i.val = k - 1 := by omega
    have hi₀_bound : i₀.val < k := i₀.isLt
    omega

private lemma root_prod_pow_eq_indicator_sum {k : ℕ} (hk : 0 < k) (tVec zVec : Fin k → ℝ)
    (ht_mono : Monotone tVec) (r : ℕ × List ℕ) :
    (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) =
      ({r : ℕ × List ℕ | (r.1 : ℝ) ≤ tVec ⟨0, hk⟩}.indicator (fun _ ↦ (1 : ℝ)) r) +
        ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          (gwoLifespanInterval k tVec i).indicator (fun _ ↦ (1 : ℝ)) r := by
  by_cases hr0 : (r.1 : ℝ) ≤ tVec ⟨0, hk⟩
  · have hnot : ∀ i : Fin k, ¬ (tVec i < (r.1 : ℝ)) := fun i ↦
      not_lt.mpr (hr0.trans (ht_mono (Fin.le_def.mpr (Nat.zero_le i.val))))
    have hlhs : (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [hnot i]
    have hsum : (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        (gwoLifespanInterval k tVec i).indicator (fun _ ↦ (1 : ℝ)) r) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hni : r ∉ gwoLifespanInterval k tVec i := by
        rw [gwoLifespanInterval_def]; split_ifs <;> simp [hnot i]
      simp [hni]
    have hmem : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ tVec ⟨0, hk⟩} := hr0
    rw [hlhs, Set.indicator_of_mem hmem, hsum, add_zero]
  · have hlt0 : tVec ⟨0, hk⟩ < (r.1 : ℝ) := not_le.mp hr0
    have hS : (Finset.univ.filter (fun m : Fin k ↦ tVec m < (r.1 : ℝ))).Nonempty :=
      ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
    set S := Finset.univ.filter (fun m : Fin k ↦ tVec m < (r.1 : ℝ))
    set i₀ := S.max' hS
    have hi₀_lt : tVec i₀ < (r.1 : ℝ) := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hle_i₀_iff : ∀ m : Fin k, tVec m < (r.1 : ℝ) ↔ m ≤ i₀ := fun m ↦
      ⟨fun hm ↦ Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩),
       fun hm ↦ lt_of_le_of_lt (ht_mono hm) hi₀_lt⟩
    have hlhs : (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) =
        ∏ m ∈ Finset.filter (· ≤ i₀) Finset.univ, zVec m := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ≤ i₀)]
      have h1 : (∏ i ∈ Finset.filter (· ≤ i₀) Finset.univ,
          zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) =
          ∏ m ∈ Finset.filter (· ≤ i₀) Finset.univ, zVec m := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hm' : tVec m < (r.1 : ℝ) := (hle_i₀_iff m).mpr (Finset.mem_filter.mp hm).2
        simp [hm']
      have h2 : (∏ i ∈ Finset.filter (fun i ↦ ¬ (i ≤ i₀)) Finset.univ,
          zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) = 1 := by
        refine Finset.prod_eq_one fun m hm ↦ ?_
        have hm' : ¬ (tVec m < (r.1 : ℝ)) :=
          fun h ↦ (Finset.mem_filter.mp hm).2 ((hle_i₀_iff m).mp h)
        simp [hm']
      rw [h1, h2, mul_one]
    have hnot0 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ tVec ⟨0, hk⟩} := hr0
    rw [hlhs, Set.indicator_of_notMem hnot0, zero_add]
    rw [Finset.sum_eq_single i₀]
    · have hi₀_in : r ∈ gwoLifespanInterval k tVec i₀ :=
        (mem_gwoLifespanInterval_iff_eq_max tVec ht_mono r hS i₀).mpr rfl
      rw [Set.indicator_of_mem hi₀_in, mul_one]
    · intro i _ hi_ne
      have hi_not : r ∉ gwoLifespanInterval k tVec i :=
        fun h ↦ hi_ne ((mem_gwoLifespanInterval_iff_eq_max tVec ht_mono r hS i).mp h)
      rw [Set.indicator_of_notMem hi_not, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim

private lemma integral_infinitePi_daughter_prod (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (k : ℕ) (tVec zVec : Fin k → ℝ) (r : ℕ × List ℕ) :
    (∫ η, (∏ j ∈ Finset.range r.2.length,
        ∏ i : Fin k, zVec i ^ gwoPopReal (η j) (tVec i - (r.2.getD j 0 : ℝ)))
      ∂Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ)) =
      ∏ j ∈ Finset.range r.2.length,
        gwoMultiPGF μ k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec := by
  let ν : Measure (ℕ → List ℕ → ℕ × List ℕ) := Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ)
  let s : Finset ℕ := Finset.range r.2.length
  let F : ℕ → (List ℕ → ℕ × List ℕ) → ℝ := fun j ω' ↦
    ∏ i : Fin k, zVec i ^ gwoPopReal ω' (tVec i - (r.2.getD j 0 : ℝ))
  have hF_meas : ∀ j : ℕ, Measurable (F j) := fun j ↦
    measurable_gwoMultiPGF_integrand k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec
  have hind : iIndepFun (fun (j : ℕ) (η : ℕ → List ℕ → ℕ × List ℕ) ↦ F j (η j)) ν :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gwoTreeMeasure μ) hF_meas
  have hind_s : iIndepFun (fun (j : s) (η : ℕ → List ℕ → ℕ × List ℕ) ↦ F j.1 (η j.1)) ν :=
    hind.precomp Subtype.val_injective
  have hprod : (∫ η, (∏ j ∈ s, F j (η j)) ∂ν) = ∏ j ∈ s, ∫ η, F j (η j) ∂ν := by
    simp_rw [← s.prod_coe_sort]
    exact hind_s.integral_fun_prod_eq_prod_integral fun j ↦
      ((hF_meas j.1).comp (measurable_pi_apply j.1)).aestronglyMeasurable
  rw [hprod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmp : MeasurePreserving (fun η : ℕ → List ℕ → ℕ × List ℕ ↦ η j) ν (gwoTreeMeasure μ) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ) j
  rw [← integral_map (measurable_pi_apply j).aemeasurable (hF_meas j).aestronglyMeasurable,
    hmp.map_eq, gwoMultiPGF_def]

private lemma gwoMultiPGF_eq_root_integral (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {k : ℕ} (tVec zVec : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ tVec i)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    gwoMultiPGF μ k tVec zVec =
      ∫ r : ℕ × List ℕ,
        ((∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) *
          ∏ j ∈ Finset.range r.2.length,
            gwoMultiPGF μ k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec) ∂μ := by
  let Φ : (List ℕ → ℕ × List ℕ) → (ℕ × List ℕ) × (ℕ → List ℕ → ℕ × List ℕ) :=
    fun ω ↦ (ω [], fun j : ℕ ↦ gwoSubtree [j] ω)
  let ν : Measure (ℕ → List ℕ → ℕ × List ℕ) := Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ)
  let H : (ℕ × List ℕ) × (ℕ → List ℕ → ℕ × List ℕ) → ℝ := fun p ↦
    (∏ i : Fin k, zVec i ^ (if tVec i < (p.1.1 : ℝ) then 1 else 0)) *
      ∏ j ∈ Finset.range p.1.2.length,
        ∏ i : Fin k, zVec i ^ gwoPopReal (p.2 j) (tVec i - (p.1.2.getD j 0 : ℝ))
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_gwoSubtree [j])
  have hH_meas : Measurable H := by
    refine measurable_from_prod_countable_right fun r ↦ ?_
    change Measurable fun y : ℕ → List ℕ → ℕ × List ℕ ↦
      (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) *
        ∏ j ∈ Finset.range r.2.length,
          ∏ i : Fin k, zVec i ^ gwoPopReal (y j) (tVec i - (r.2.getD j 0 : ℝ))
    refine Measurable.mul measurable_const
      (Finset.measurable_prod (Finset.range r.2.length) fun j _ ↦ ?_)
    exact (measurable_gwoMultiPGF_integrand k
      (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec).comp (measurable_pi_apply j)
  have hH_bounds : ∀ p, 0 ≤ H p ∧ H p ≤ 1 := fun p ↦ by
    have hA0 : 0 ≤ ∏ i : Fin k, zVec i ^ (if tVec i < (p.1.1 : ℝ) then 1 else 0) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz0 i) _
    have hA1 : (∏ i : Fin k, zVec i ^ (if tVec i < (p.1.1 : ℝ) then 1 else 0)) ≤ 1 :=
      prod_le_one_of_le Finset.univ _ (fun i _ ↦ pow_nonneg (hz0 i) _)
        (fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i))
    have hB0 : 0 ≤ ∏ j ∈ Finset.range p.1.2.length,
        ∏ i : Fin k, zVec i ^ gwoPopReal (p.2 j) (tVec i - (p.1.2.getD j 0 : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ gwoMultiPGF_integrand_nonneg _ hz0 (p.2 j)
    have hB1 : (∏ j ∈ Finset.range p.1.2.length,
        ∏ i : Fin k, zVec i ^ gwoPopReal (p.2 j) (tVec i - (p.1.2.getD j 0 : ℝ))) ≤ 1 :=
      prod_le_one_of_le (Finset.range p.1.2.length) _
        (fun j _ ↦ gwoMultiPGF_integrand_nonneg _ hz0 (p.2 j))
        (fun j _ ↦ gwoMultiPGF_integrand_le_one _ hz0 hz1 (p.2 j))
    exact ⟨mul_nonneg hA0 hB0, by nlinarith⟩
  have hH_int : Integrable H (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hH_bounds p).1]; exact (hH_bounds p).2)
  have hae : (fun ω : List ℕ → ℕ × List ℕ ↦ ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i))
      =ᵐ[gwoTreeMeasure μ] (fun ω ↦ H (Φ ω)) := by
    filter_upwards [(measurePreserving_eval_gwoTreeMeasure μ []).quasiMeasurePreserving.ae
      IsGWOLifeLaw.ae_orderedBirthLife] with ω hω
    exact prod_pow_gwoPopReal_eq hω tVec zVec ht0
  rw [gwoMultiPGF_def, integral_congr_ae hae]
  have hmap : (∫ ω, H (Φ ω) ∂gwoTreeMeasure μ) = ∫ p, H p ∂(μ.prod ν) := by
    rw [← gwoTreeMeasure_map_root_subtree μ,
      integral_map hΦ_meas.aemeasurable hH_meas.aestronglyMeasurable]
  rw [hmap, integral_prod H hH_int]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  change ∫ y, (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) *
      (∏ j ∈ Finset.range r.2.length,
        ∏ i : Fin k, zVec i ^ gwoPopReal (y j) (tVec i - (r.2.getD j 0 : ℝ))) ∂ν = _
  rw [integral_const_mul, integral_infinitePi_daughter_prod]

/-- Multi-time non-linear branching equation (4.5) (`\label{apes}`, lines 834–837):
$P_k(\bar t, \bar z) = \mathrm{E}_{t_1}(\prod_{j=1}^N P_k(\bar t - \tau_j, \bar z)) +
\sum_{i=1}^k z_1 \cdots z_i \mathrm{P}(t_i < L \le t_{i+1}) -
\sum_{i=1}^k z_1 \cdots z_i \mathrm{E}(1 - \prod_{j=1}^N P_k(\bar t - \tau_j, \bar z);
t_i < L \le t_{i+1})$. -/
theorem gwoMultiPGF_eq_apes (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {k : ℕ} (hk : 0 < k) (tVec zVec : Fin k → ℝ)
    (ht0 : ∀ i, 0 ≤ tVec i) (ht_mono : Monotone tVec)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    gwoMultiPGF μ k tVec zVec =
      gwoTruncExpect μ (tVec ⟨0, hk⟩)
        (fun r ↦ ∏ j ∈ Finset.range r.2.length,
          gwoMultiPGF μ k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec) +
      (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        μ.real (gwoLifespanInterval k tVec i)) -
      (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k tVec i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoMultiPGF μ k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec) ∂μ) := by
  let Pprod : ℕ × List ℕ → ℝ := fun r ↦
    ∏ j ∈ Finset.range r.2.length,
      gwoMultiPGF μ k (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec
  have hP_bounds : ∀ r, 0 ≤ Pprod r ∧ Pprod r ≤ 1 := fun r ↦
    ⟨Finset.prod_nonneg fun j _ ↦ gwoMultiPGF_nonneg μ k _ hz0,
     prod_le_one_of_le (Finset.range r.2.length) _
       (fun j _ ↦ gwoMultiPGF_nonneg μ k _ hz0)
       (fun j _ ↦ gwoMultiPGF_le_one μ k _ hz0 hz1)⟩
  have hP_int : Integrable Pprod μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hP_bounds r).1]; exact (hP_bounds r).2)
  rw [gwoMultiPGF_eq_root_integral μ tVec zVec ht0 hz0 hz1]
  have hpt : (fun r : ℕ × List ℕ ↦
      (∏ i : Fin k, zVec i ^ (if tVec i < (r.1 : ℝ) then 1 else 0)) * Pprod r) =
      fun r ↦ ({r : ℕ × List ℕ | (r.1 : ℝ) ≤ tVec ⟨0, hk⟩}.indicator Pprod r) +
        ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          (gwoLifespanInterval k tVec i).indicator Pprod r := by
    ext r
    rw [root_prod_pow_eq_indicator_sum hk tVec zVec ht_mono r, add_mul, Finset.sum_mul]
    congr 1
    · by_cases hr : (r.1 : ℝ) ≤ tVec ⟨0, hk⟩ <;> simp [hr]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hr : r ∈ gwoLifespanInterval k tVec i <;> simp [hr]
  rw [hpt, integral_add (hP_int.indicator MeasurableSet.of_discrete)
    (integrable_finsetSum _ fun i _ ↦
      (hP_int.indicator MeasurableSet.of_discrete).const_mul _)]
  rw [integral_indicator MeasurableSet.of_discrete, ← gwoTruncExpect_def,
    integral_finsetSum _ fun i _ ↦
      (hP_int.indicator MeasurableSet.of_discrete).const_mul _]
  have hsum_eq : (∑ i : Fin k,
      ∫ r, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        (gwoLifespanInterval k tVec i).indicator Pprod r ∂μ) =
      (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        μ.real (gwoLifespanInterval k tVec i)) -
      (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k tVec i, (1 - Pprod r) ∂μ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_indicator MeasurableSet.of_discrete, ← mul_sub]
    congr 1
    have hsub : (∫ r in gwoLifespanInterval k tVec i, (1 - Pprod r) ∂μ) =
        μ.real (gwoLifespanInterval k tVec i) -
          ∫ r in gwoLifespanInterval k tVec i, Pprod r ∂μ := by
      rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hP_int.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one]
    linarith
  rw [hsum_eq, add_sub_assoc]

/-- Lemma 5 (`\label{fad}`, lines 842–860, proof at lines 862–882):
for $0 < u \le t$ and $0 \le h_k \le t$,
$\Phi(h_k t^{-1}) = \mathrm{P}(L > t) -
\sum_{i=1}^k z_1 \cdots z_i \mathrm{P}(t + t_i < L \le t + t_{i+1}) +
\mathrm{E}_u(\sum_{j=1}^N Q_k(t - \tau_j)) - Q_k(t) + \mathrm{E}_u(W_k(t)) + D_k(u, t)$. -/
theorem gwoPhi_gwoHk_eq_lemma5 (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ]
    {k : ℕ} (hk : 0 < k) (tShift yVec zVec : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) (ht_mono : Monotone tShift)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1)
    {u t : ℝ} (hu0 : 0 < u) (hut : u ≤ t)
    (hHk0 : 0 ≤ gwoHk μ d k yVec zVec) (hHkt : gwoHk μ d k yVec zVec ≤ t) :
    gwoPhi μ (gwoHk μ d k yVec zVec * t⁻¹) =
      μ.real {r : ℕ × List ℕ | t < (r.1 : ℝ)} -
        (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          μ.real (gwoLifespanInterval k (fun m ↦ t + tShift m) i)) +
        gwoTruncExpect μ u
          (fun r ↦ ∑ j ∈ Finset.range r.2.length,
            gwoShiftedMultiQ μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) -
        gwoShiftedMultiQ μ k tShift zVec t +
        gwoTruncExpect μ u (gwoWk μ k tShift zVec (gwoHk μ d k yVec zVec) t) +
        gwoDk μ k tShift zVec (gwoHk μ d k yVec zVec) u t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hu0 hut
  let z : ℝ := gwoHk μ d k yVec zVec * t⁻¹
  have hz_nn : 0 ≤ z := mul_nonneg hHk0 (inv_nonneg.mpr ht_pos.le)
  have hz_le1 : z ≤ 1 := by
    dsimp only [z]; rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hHkt
  let f₁ : ℕ × List ℕ → ℝ := fun r ↦ (1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z
  let f₂ : ℕ × List ℕ → ℝ := fun r ↦
    ∏ j ∈ Finset.range r.2.length,
      gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))
  let f₃ : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      gwoShiftedMultiQ μ k tShift zVec (t - (r.2.getD j 0 : ℝ))
  let f₄ : ℕ × List ℕ → ℝ := gwoWk μ k tShift zVec (gwoHk μ d k yVec zVec) t
  have h1z_nn : 0 ≤ 1 - z := sub_nonneg.mpr hz_le1
  have h1z_le1 : 1 - z ≤ 1 := sub_le_self 1 hz_nn
  have hf₁ : Integrable f₁ μ := by
    have hbound : ∀ r : ℕ × List ℕ, 0 ≤ f₁ r ∧ f₁ r ≤ (r.2.length : ℝ) ^ 2 := fun r ↦ by
      have h1 : f₁ r = z * ∑ m ∈ Finset.range r.2.length, (1 - (1 - z) ^ m) := by
        dsimp only [f₁]
        induction r.2.length with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ, Nat.cast_succ]; ring
      rw [h1]
      have hterm : ∀ m : ℕ, 0 ≤ 1 - (1 - z) ^ m ∧ 1 - (1 - z) ^ m ≤ 1 := fun m ↦ by
        have hp0 : 0 ≤ (1 - z) ^ m := pow_nonneg h1z_nn m
        have hp1 : (1 - z) ^ m ≤ 1 := pow_le_one₀ h1z_nn h1z_le1
        exact ⟨by linarith, by linarith⟩
      refine ⟨mul_nonneg hz_nn (Finset.sum_nonneg fun m _ ↦ (hterm m).1), ?_⟩
      calc z * ∑ m ∈ Finset.range r.2.length, (1 - (1 - z) ^ m)
          ≤ 1 * ∑ _m ∈ Finset.range r.2.length, (1 : ℝ) :=
            mul_le_mul hz_le1 (Finset.sum_le_sum fun m _ ↦ (hterm m).2)
              (Finset.sum_nonneg fun m _ ↦ (hterm m).1) zero_le_one
        _ ≤ (r.2.length : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
            exact_mod_cast Nat.le_self_pow two_ne_zero r.2.length
    exact IsCriticalGWOLaw.integrable_offspringSq.mono'
      (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hbound r).1]; exact (hbound r).2)
  have hf₂_bounds : ∀ r, 0 ≤ f₂ r ∧ f₂ r ≤ 1 := fun r ↦
    ⟨Finset.prod_nonneg fun j _ ↦ by
       rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_nonneg μ k _ hz0,
     prod_le_one_of_le (Finset.range r.2.length) _
       (fun j _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_nonneg μ k _ hz0)
       (fun j _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_le_one μ k _ hz0 hz1)⟩
  have hf₂ : Integrable f₂ μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hf₂_bounds r).1]; exact (hf₂_bounds r).2)
  have hf₃ : Integrable f₃ μ :=
    (integrable_offspring μ).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        have hnn : 0 ≤ f₃ r := Finset.sum_nonneg fun j _ ↦ by
          rw [gwoShiftedMultiQ_def]; exact gwoMultiQ_nonneg μ k _ hz0 hz1
        rw [Real.norm_of_nonneg hnn]
        calc f₃ r ≤ ∑ _j ∈ Finset.range r.2.length, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [gwoShiftedMultiQ_def]; exact gwoMultiQ_le_one μ k _ hz0
          _ = (r.2.length : ℝ) := by simp)
  have hf₄_eq : f₄ = fun r ↦ f₁ r + 1 - f₃ r - f₂ r := by
    ext r; dsimp only [f₁, f₂, f₃, f₄, z]; rw [gwoWk_def]; ring
  have hf₄ : Integrable f₄ μ := by
    rw [hf₄_eq]; exact ((hf₁.add (integrable_const 1)).sub hf₃).sub hf₂
  let g₁ : ℕ × List ℕ → ℝ :=
    {r : ℕ × List ℕ | t < (r.1 : ℝ)}.indicator (fun _ ↦ (1 : ℝ))
  let g₂ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}.indicator f₃
  let g₃ : ℕ × List ℕ → ℝ :=
    fun r ↦ (1 : ℝ) - {r : ℕ × List ℕ | (r.1 : ℝ) ≤ t}.indicator f₂ r
  let g₄ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}.indicator f₄
  let g₅ : ℕ × List ℕ → ℝ :=
    {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t}.indicator (fun r ↦ 1 - f₂ r)
  let g₆ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | u < (r.1 : ℝ)}.indicator f₁
  have hg₁ : Integrable g₁ μ := (integrable_const 1).indicator MeasurableSet.of_discrete
  have hg₂ : Integrable g₂ μ := hf₃.indicator MeasurableSet.of_discrete
  have hg₃ : Integrable g₃ μ := (integrable_const 1).sub (hf₂.indicator MeasurableSet.of_discrete)
  have hg₄ : Integrable g₄ μ := hf₄.indicator MeasurableSet.of_discrete
  have hg₅ : Integrable g₅ μ :=
    ((integrable_const 1).sub hf₂).indicator MeasurableSet.of_discrete
  have hg₆ : Integrable g₆ μ := hf₁.indicator MeasurableSet.of_discrete
  have htVec0 : ∀ i : Fin k, 0 ≤ t + tShift i := fun i ↦ by
    have h0le : 0 ≤ tShift i := by
      have := ht_mono (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, hk⟩ : Fin k) ≤ i)
      linarith
    linarith
  have htVec_mono : Monotone (fun i : Fin k ↦ t + tShift i) :=
    fun i j hij ↦ by dsimp only; linarith [ht_mono hij]
  have hapes := gwoMultiPGF_eq_apes μ hk (fun i ↦ t + tShift i) zVec htVec0 htVec_mono hz0 hz1
  have hsub_eq : ∀ (r : ℕ × List ℕ) (j : ℕ),
      gwoMultiPGF μ k (fun i ↦ (t + tShift i) - (r.2.getD j 0 : ℝ)) zVec =
        gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ)) := fun r j ↦ by
    rw [gwoShiftedMultiPGF_def]; congr 1; ext i; ring
  simp_rw [ht0, add_zero, hsub_eq] at hapes
  have hTrunc_f₂ : gwoTruncExpect μ t f₂ =
      ∫ r, {r : ℕ × List ℕ | (r.1 : ℝ) ≤ t}.indicator f₂ r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  have hInt_g₃ : (∫ r, g₃ r ∂μ) = 1 - gwoTruncExpect μ t f₂ := by
    dsimp only [g₃]
    rw [integral_sub (integrable_const 1) (hf₂.indicator MeasurableSet.of_discrete),
      integral_const, probReal_univ, one_smul, hTrunc_f₂]
  have hQk : gwoShiftedMultiQ μ k tShift zVec t =
      (∫ r, g₃ r ∂μ) -
        (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          μ.real (gwoLifespanInterval k (fun m ↦ t + tShift m) i)) +
        (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          ∫ r in gwoLifespanInterval k (fun m ↦ t + tShift m) i, (1 - f₂ r) ∂μ) := by
    rw [gwoShiftedMultiQ_def, gwoMultiQ_def, hapes, hInt_g₃]; ring
  have htail : μ.real {r : ℕ × List ℕ | t < (r.1 : ℝ)} = ∫ r, g₁ r ∂μ := by
    dsimp only [g₁]
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have hDk : gwoDk μ k tShift zVec (gwoHk μ d k yVec zVec) u t =
      (∫ r, g₅ r ∂μ) + (∫ r, g₆ r ∂μ) +
        (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          ∫ r in gwoLifespanInterval k (fun m ↦ t + tShift m) i, (1 - f₂ r) ∂μ) := by
    rw [gwoDk_def, ← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete]
    congr 2; refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only [g₆, f₁, z]
    by_cases hr : u < (r.1 : ℝ)
    · simp only [Set.mem_ofPred_eq, hr, Set.indicator_of_mem]; ring
    · simp [hr]
  have hpt : ∀ r, f₁ r = ((g₁ r + g₂ r - g₃ r + g₄ r) + (g₅ r + g₆ r)) := fun r ↦ by
    have hf₄_r : f₄ r = f₁ r + 1 - f₃ r - f₂ r := congrFun hf₄_eq r
    dsimp only [g₁, g₂, g₃, g₄, g₅, g₆]
    by_cases hru : (r.1 : ℝ) ≤ u
    · have hrt : (r.1 : ℝ) ≤ t := hru.trans hut
      have h1 : r ∉ {r : ℕ × List ℕ | t < (r.1 : ℝ)} := not_lt.mpr hrt
      have h2 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ t} := hrt
      have h5 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t} :=
        fun h ↦ (not_lt.mpr hru) h.1
      have h6 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := not_lt.mpr hru
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
        Set.indicator_of_mem h2, Set.indicator_of_notMem h5, Set.indicator_of_notMem h6, hf₄_r]
      ring
    · have hru' : u < (r.1 : ℝ) := not_le.mp hru
      have h2 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h6 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := hru'
      by_cases hrt : (r.1 : ℝ) ≤ t
      · have h1 : r ∉ {r : ℕ × List ℕ | t < (r.1 : ℝ)} := not_lt.mpr hrt
        have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ t} := hrt
        have h5 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t} := ⟨hru', hrt⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
          Set.indicator_of_notMem h2, Set.indicator_of_mem h5, Set.indicator_of_mem h6]
        ring
      · have h1 : r ∈ {r : ℕ × List ℕ | t < (r.1 : ℝ)} := not_le.mp hrt
        have h3 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ t} := hrt
        have h5 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t} := fun h ↦ hrt h.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h2, Set.indicator_of_notMem h5, Set.indicator_of_mem h6]
        ring
  have hphi : gwoPhi μ (gwoHk μ d k yVec zVec * t⁻¹) =
      ∫ r, ((g₁ r + g₂ r - g₃ r + g₄ r) + (g₅ r + g₆ r)) ∂μ := by
    rw [gwoPhi_def]; exact integral_congr_ae (Eventually.of_forall hpt)
  have h12 := integral_add hg₁ hg₂
  have h123 := integral_sub (hg₁.add hg₂) hg₃
  have h1234 := integral_add ((hg₁.add hg₂).sub hg₃) hg₄
  have h56 := integral_add hg₅ hg₆
  have h123456 := integral_add (((hg₁.add hg₂).sub hg₃).add hg₄) (hg₅.add hg₆)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234 h56 h123456
  have hT2 : gwoTruncExpect μ u f₃ = ∫ r, g₂ r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  have hT4 : gwoTruncExpect μ u f₄ = ∫ r, g₄ r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  linarith

/-! ### 4. Positivity of $g_k$ and Quadratic Equation for $h_k$ (Lines 894–901) -/

/-- Nonnegativity $g_k(\bar y, \bar z) \ge 0$ when $z_i \in [0, 1]$. -/
theorem gwoGk_nonneg (k : ℕ) (yVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    0 ≤ gwoGk k yVec zVec := by
  rw [gwoGk_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact div_nonneg
    (mul_nonneg (Finset.prod_nonneg fun m _ ↦ hz0 m) (sub_nonneg.mpr (hz1 i)))
    (sq_nonneg (yVec i))

/-- Strict positivity $g_k(\bar y, \bar z) > 0$ when $k \ge 1$, $y_1 > 0$, and
$0 \le z_1, \dots, z_k < 1$ (line 894). -/
theorem gwoGk_pos {k : ℕ} (hk : 0 < k) {yVec zVec : Fin k → ℝ}
    (hy : ∀ i, 0 < yVec i) (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i < 1) :
    0 < gwoGk k yVec zVec := by
  rw [gwoGk_def]
  refine Finset.sum_pos' (fun i _ ↦ div_nonneg
    (mul_nonneg (Finset.prod_nonneg fun m _ ↦ hz0 m) (sub_nonneg.mpr (hz1 i).le))
    (sq_nonneg (yVec i))) ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩
  have hemp : Finset.filter (· < (⟨0, hk⟩ : Fin k)) Finset.univ = ∅ := by
    ext m; simp [Fin.lt_def]
  rw [hemp, Finset.prod_empty, one_mul]
  exact div_pos (sub_pos.mpr (hz1 ⟨0, hk⟩)) (sq_pos_of_pos (hy ⟨0, hk⟩))

/-- Quadratic root representation of $h_k$ (line 900):
$h_k = \frac{a + \sqrt{a^2 + 4 b d g_k}}{2b} = \mathrm{asymptoticSurvivalConst}\;\mu\;(d g_k)$. -/
theorem gwoHk_eq_quad_root (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hfin : HasFiniteGenerationLength μ) (d : ℝ)
    (k : ℕ) (yVec zVec : Fin k → ℝ) :
    gwoHk μ d k yVec zVec =
      (meanGenerationLength μ +
        Real.sqrt (meanGenerationLength μ ^ 2 +
          4 * offspringHalfVar μ * d * gwoGk k yVec zVec)) /
        (2 * offspringHalfVar μ) := by
  rw [gwoHk_def, asymptoticSurvivalConst_eq_of_gwoCompoundParam μ hfin d]
  set a := meanGenerationLength μ
  set b := offspringHalfVar μ
  set c := gwoCompoundParam μ d
  set gk := gwoGk k yVec zVec
  have ha : 0 < a := meanGenerationLength_pos μ hfin
  have hane : a ≠ 0 := ha.ne'
  have hbne : 2 * b ≠ 0 := by
    have hb : 0 < b := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
    linarith
  have hc_pos : 1 + Real.sqrt (1 + c) ≠ 0 := by
    have : 0 ≤ Real.sqrt (1 + c) := Real.sqrt_nonneg _
    linarith
  have hcancel : a * (1 + Real.sqrt (1 + c)) / (2 * b) *
      (1 + Real.sqrt (1 + c * gk)) / (1 + Real.sqrt (1 + c)) =
      (a + a * Real.sqrt (1 + c * gk)) / (2 * b) := by
    field_simp
  rw [hcancel]
  have hrad : a * Real.sqrt (1 + c * gk) = Real.sqrt (a ^ 2 + 4 * b * d * gk) := by
    have ha_sq : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
    conv_lhs => rw [ha_sq, ← Real.sqrt_mul (sq_nonneg a)]
    congr 1; dsimp only [c]; rw [gwoCompoundParam_def]
    change a ^ 2 * (1 + 4 * b * d / a ^ 2 * gk) = a ^ 2 + 4 * b * d * gk
    field_simp
  rw [hrad]

/-- Identification $h_k = \mathrm{asymptoticSurvivalConst}\;\mu\;(d \cdot g_k)$. -/
theorem gwoHk_eq_asymptoticSurvivalConst_mul (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hfin : HasFiniteGenerationLength μ) (d : ℝ)
    (k : ℕ) (yVec zVec : Fin k → ℝ) :
    gwoHk μ d k yVec zVec = asymptoticSurvivalConst μ (d * gwoGk k yVec zVec) := by
  rw [gwoHk_eq_quad_root μ hfin d, asymptoticSurvivalConst_def, mul_assoc]

/-- Strict positivity $h_k > 0$ when $d \ge 0$ and $z_i \in [0, 1]$. -/
theorem gwoHk_pos (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hfin : HasFiniteGenerationLength μ) {d : ℝ} (hd : 0 ≤ d)
    (k : ℕ) (yVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    0 < gwoHk μ d k yVec zVec := by
  rw [gwoHk_eq_asymptoticSurvivalConst_mul μ hfin d]
  exact asymptoticSurvivalConst_pos μ hfin (mul_nonneg hd (gwoGk_nonneg k yVec hz0 hz1))

/-- Quadratic equation for $h_k$ (line 896): $b h_k^2 = a h_k + d g_k$. -/
theorem gwoHk_quad_eq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hfin : HasFiniteGenerationLength μ) {d : ℝ} (hd : 0 ≤ d)
    (k : ℕ) (yVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    offspringHalfVar μ * (gwoHk μ d k yVec zVec) ^ 2 =
      meanGenerationLength μ * gwoHk μ d k yVec zVec + d * gwoGk k yVec zVec := by
  rw [gwoHk_eq_asymptoticSurvivalConst_mul μ hfin d]
  exact asymptoticSurvivalConst_quad_eq μ hfin (mul_nonneg hd (gwoGk_nonneg k yVec hz0 hz1))

/-! ### 5. Conditioned Generating Function Decompositions (Section 4.2, Lines 786 & 910–935) -/

/-- Representation of $P_k^*(t, \bar y, \bar z)$ as a $(k+1)$-dimensional PGF with final coordinate
$z_{k+1} = 0$ at time $t_{k+1} = t$ (line 786):
$P_k^*(t, \bar y, \bar z) = P_{k+1}(ty_1, \dots, ty_k, t; z_1, \dots, z_k, 0)$. -/
theorem gwoMultiStarPGF_eq_gwoMultiPGF_snoc (μ : Measure (ℕ × List ℕ))
    (k : ℕ) (t : ℝ) (yVec zVec : Fin k → ℝ) :
    gwoMultiStarPGF μ k t yVec zVec =
      gwoMultiPGF μ (k + 1) (Fin.snoc (fun i ↦ t * yVec i) t) (Fin.snoc zVec 0) := by
  have hmeas0 : MeasurableSet {ω : List ℕ → ℕ × List ℕ | gwoPopReal ω t = 0} :=
    (measurable_gwoPopReal t) (measurableSet_singleton 0)
  rw [gwoMultiStarPGF_def, gwoMultiPGF_def, ← integral_indicator hmeas0]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h0 : gwoPopReal ω t = 0
  · rw [Set.indicator_of_mem h0, h0, pow_zero, mul_one]
  · rw [Set.indicator_of_notMem h0, zero_pow h0, mul_zero]

/-- Representation of $Q_j^*(t, \bar y, \bar z)$ as a $(j+1)$-dimensional complementary PGF with
final coordinate $z_{j+1} = 0$ at time $t_{j+1} = t$ (line 930):
$Q_j^*(t, \bar y, \bar z) = Q_{j+1}(ty_1, \dots, ty_j, t; z_1, \dots, z_j, 0)$. -/
theorem gwoMultiStarQ_eq_gwoMultiQ_snoc (μ : Measure (ℕ × List ℕ))
    (k : ℕ) (t : ℝ) (yVec zVec : Fin k → ℝ) :
    gwoMultiStarQ μ k t yVec zVec =
      gwoMultiQ μ (k + 1) (Fin.snoc (fun i ↦ t * yVec i) t) (Fin.snoc zVec 0) := by
  rw [gwoMultiStarQ_def, gwoMultiQ_def, gwoMultiStarPGF_eq_gwoMultiPGF_snoc]

private lemma gwoMultiStarPGF_eq_restrict_of_pivotal (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : 0 ≤ t)
    (yVec zVec : Fin k → ℝ) (hy_ge : ∀ i : Fin k, j ≤ i.val → 1 ≤ yVec i) :
    gwoMultiStarPGF μ k t yVec zVec =
      gwoMultiStarPGF μ j t (fun i : Fin j ↦ yVec (Fin.castLE hjk i))
        (fun i : Fin j ↦ zVec (Fin.castLE hjk i)) := by
  rw [gwoMultiStarPGF_def, gwoMultiStarPGF_def]
  refine setIntegral_congr_ae ((measurable_gwoPopReal t) (measurableSet_singleton 0)) ?_
  filter_upwards [ae_all_orderedBirthLife' μ] with ω hω h0
  change gwoPopReal ω t = 0 at h0
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i.val < j)]
  have h2 : (∏ i ∈ Finset.filter (fun i : Fin k ↦ ¬ (i.val < j)) Finset.univ,
      zVec i ^ gwoPopReal ω (t * yVec i)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hij : j ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
    have hy1 : 1 ≤ yVec i := hy_ge i hij
    have htle : t ≤ t * yVec i := le_mul_of_one_le_right ht hy1
    have hty_nn : 0 ≤ t * yVec i := ht.trans htle
    rw [gwoPopReal_of_nonneg ω ht] at h0
    rw [gwoPopReal_of_nonneg ω hty_nn,
      gwoPop_eq_zero_of_le hω (Nat.floor_mono htle) h0, pow_zero]
  rw [h2, mul_one]
  refine Finset.prod_bij' (fun (i : Fin k) (hi : i ∈ Finset.filter (fun i : Fin k ↦ i.val < j)
      Finset.univ) ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j))
    (fun (m : Fin j) _ ↦ Fin.castLE hjk m)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
    (fun i _ ↦ Fin.ext rfl) (fun m _ ↦ Fin.ext rfl) (fun i _ ↦ rfl)

/-- Conditioned multi-time generating function decomposition in the pivotal case (line 918):
when $y_i \ge 1$ for all $i \ge j$ ($0 \le j \le k$),
$\mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)} \mid Z(t) > 0) =
\frac{Q_j^*(t, \bar y, \bar z)}{Q(t)} - \frac{Q_k(t\bar y, \bar z)}{Q(t)}$. -/
theorem gwoCondMultiPGF_eq_of_pivotal (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : 0 ≤ t)
    (yVec zVec : Fin k → ℝ) (hy_ge : ∀ i : Fin k, j ≤ i.val → 1 ≤ yVec i)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    gwoCondMultiPGF μ k t yVec zVec =
      gwoMultiStarQ μ j t (fun i : Fin j ↦ yVec (Fin.castLE hjk i))
        (fun i : Fin j ↦ zVec (Fin.castLE hjk i)) / gwoSurvivalProbReal μ t -
      gwoMultiQ μ k (fun i ↦ t * yVec i) zVec / gwoSurvivalProbReal μ t := by
  let F : (List ℕ → ℕ × List ℕ) → ℝ :=
    fun ω ↦ ∏ i : Fin k, zVec i ^ gwoPopReal ω (t * yVec i)
  have hF_int : Integrable F (gwoTreeMeasure μ) :=
    integrable_gwoMultiPGF_integrand μ (fun i ↦ t * yVec i) hz0 hz1
  have hA : MeasurableSet {ω : List ℕ → ℕ × List ℕ | gwoPopReal ω t = 0} :=
    (measurable_gwoPopReal t) (measurableSet_singleton 0)
  have hcompl : {ω : List ℕ → ℕ × List ℕ | 0 < gwoPopReal ω t} =
      {ω : List ℕ → ℕ × List ℕ | gwoPopReal ω t = 0}ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  have hsplit : gwoMultiPGF μ k (fun i ↦ t * yVec i) zVec =
      gwoMultiStarPGF μ k t yVec zVec +
        ∫ ω in {ω | 0 < gwoPopReal ω t}, F ω ∂gwoTreeMeasure μ := by
    rw [gwoMultiPGF_def, gwoMultiStarPGF_def, hcompl,
      integral_add_compl hA hF_int]
  rw [gwoCondMultiPGF_def, ← sub_div]
  congr 1
  rw [gwoMultiStarQ_def, ← gwoMultiStarPGF_eq_restrict_of_pivotal μ hjk ht yVec zVec hy_ge,
    gwoMultiQ_def]
  linarith

/-- Conditioned multi-time generating function decomposition for $j = 0$ ($y_i \ge 1$ for all $i$,
line 920):
$\mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)} \mid Z(t) > 0) =
1 - \frac{Q_k(t\bar y, \bar z)}{Q(t)}$. -/
theorem gwoCondMultiPGF_eq_of_ge_one (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hQ : gwoSurvivalProbReal μ t ≠ 0)
    (yVec zVec : Fin k → ℝ) (hy : ∀ i, 1 ≤ yVec i)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    gwoCondMultiPGF μ k t yVec zVec =
      1 - gwoMultiQ μ k (fun i ↦ t * yVec i) zVec / gwoSurvivalProbReal μ t := by
  rw [gwoCondMultiPGF_eq_of_pivotal μ (Nat.zero_le k) ht yVec zVec (fun i _ ↦ hy i) hz0 hz1]
  have hStar0 : gwoMultiStarQ μ 0 t
      (fun i : Fin 0 ↦ yVec (Fin.castLE (Nat.zero_le k) i))
      (fun i : Fin 0 ↦ zVec (Fin.castLE (Nat.zero_le k) i)) =
      gwoSurvivalProbReal μ t := by
    rw [gwoMultiStarQ_def, gwoMultiStarPGF_def]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, setIntegral_const, smul_eq_mul, mul_one,
      ← gwoExtinctionProbReal_def]
    linarith [gwoExtinctionProbReal_add_gwoSurvivalProbReal μ t]
  rw [hStar0, div_self hQ]

end Papers.arxiv_2111_04274
