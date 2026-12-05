module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# MINE Variational Lower Bound and SMILE Clipping

This module formalizes the MINE (Donsker–Varadhan) variational mutual information estimator and the
SMILE clipped estimator from Section III (``, ``) of
`arXiv:2111.07606v1` under standard Lean axioms:

1. **MINE (Donsker–Varadhan) Variational Lower Bound**: `mineObj`, shift invariance
   `mineObj_add_const`, joint objective `mineJointObj` and supremum estimator `mineEstimator`,
   variational lower bounds `ofReal_mineObj_le_klDiv`, `mineEstimator_le_toReal_mutualInfo`,
   supremum representations `klDiv_eq_iSup_ofReal_mineObj` and
   `mutualInfo_eq_iSup_ofReal_mineJointObj`,
   and attainment at the log-likelihood ratio `mineObj_llr_eq_toReal_klDiv`.
2. **SMILE Clipping Regularization and Limit Equivalence**: `smileClip` clipping log-density
   ratios to $[-\tau, \tau]$ (so exponentiated density ratios lie in $[e^{-\tau}, e^\tau]$,
   see `README.md#formalization-notes` for the sign typo in `Theory.tex:16`), `smileObj`, the
   unconditional KL lower
   bound `ofReal_smileObj_le_klDiv`, exact recovery `smileObj_eq_mineObj_of_abs_le` for bounded
   test functions, and the consistency limit `tendsto_smileObj_atTop_mineObj` showing that
   SMILE converges to MINE as $\tau \to +\infty$.

## Main declarations

* `Papers.arxiv_2111_07606.mineObj`, `Papers.arxiv_2111_07606.mineJointObj`,
  `Papers.arxiv_2111_07606.mineEstimator`
* `Papers.arxiv_2111_07606.ofReal_mineObj_le_klDiv`,
  `Papers.arxiv_2111_07606.mineEstimator_le_toReal_mutualInfo`,
  `Papers.arxiv_2111_07606.klDiv_eq_iSup_ofReal_mineObj`,
  `Papers.arxiv_2111_07606.mineObj_llr_eq_toReal_klDiv`
* `Papers.arxiv_2111_07606.smileClip`, `Papers.arxiv_2111_07606.smileObj`,
  `Papers.arxiv_2111_07606.ofReal_smileObj_le_klDiv`,
  `Papers.arxiv_2111_07606.smileObj_eq_mineObj_of_abs_le`,
  `Papers.arxiv_2111_07606.tendsto_smileObj_atTop_mineObj`

## Source correspondence

* `Theory.tex` Section III (``, Eq. (6)
  ``, and line 16): all MINE and SMILE declarations.

## Formalization Notes

* `Theory.tex:16` writes $-e^{-\tau}$ instead of $e^{-\tau}$ for the lower density-ratio clipping
  bound; repaired here via log-space clipping `[-\tau, \tau]` (`exp_smileClip_mem_Icc`) and logged
  with counterexamples in `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_07606

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section MINE

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **MINE (Donsker–Varadhan) variational objective** for relative entropy between measures
$\mu$ and $\nu$ evaluated at a test function $T : \alpha \to \mathbb{R}$:
$\int T(x)\,\mathrm{d}\mu(x) - \log\bigl(\int e^{T(x)}\,\mathrm{d}\nu(x)\bigr)$. -/
noncomputable def mineObj (μ ν : Measure α) (T : α → ℝ) : ℝ :=
  ∫ x, T x ∂μ - Real.log (∫ x, Real.exp (T x) ∂ν)

/-- Definitional unfolding of `mineObj`. -/
theorem mineObj_def (μ ν : Measure α) (T : α → ℝ) :
    mineObj μ ν T = ∫ x, T x ∂μ - Real.log (∫ x, Real.exp (T x) ∂ν) := by rfl

/-- At the zero test function $T = 0$, the MINE objective vanishes whenever $\nu$ is a probability
measure. -/
@[simp, grind =]
theorem mineObj_zero (μ ν : Measure α) [IsProbabilityMeasure ν] :
    mineObj μ ν (fun _ ↦ 0) = 0 := by simp [mineObj_def]

/-- **Shift invariance of the MINE objective**: adding an arbitrary real constant $c$ to the test
function $T$ leaves `mineObj μ ν` invariant for probability measures $\mu$ and $\nu$. -/
theorem mineObj_add_const {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : α → ℝ} (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x)) ν) (c : ℝ) :
    mineObj μ ν (fun x ↦ T x + c) = mineObj μ ν T := by
  have hint_add : ∫ x, (T x + c) ∂μ = (∫ x, T x ∂μ) + c := by
    rw [integral_add hT (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hexp_add : (fun x ↦ Real.exp (T x + c)) = fun x ↦ Real.exp c * Real.exp (T x) := by
    ext x; rw [Real.exp_add, mul_comm]
  have hZ : 0 < ∫ x, Real.exp (T x) ∂ν := integral_exp_pos heT
  rw [mineObj_def, mineObj_def, hint_add, hexp_add, integral_const_mul,
    Real.log_mul (Real.exp_pos c).ne' hZ.ne', Real.log_exp]
  ring

/-- The **MINE joint variational objective** for a joint measure $\rho$ on $\alpha \times \beta$,
defined as `mineObj` between $\rho$ and the product of its marginals $\rho_1 \otimes \rho_2$. -/
noncomputable def mineJointObj (ρ : Measure (α × β)) (T : α × β → ℝ) : ℝ :=
  mineObj ρ (ρ.fst.prod ρ.snd) T

/-- Definitional unfolding of `mineJointObj`. -/
theorem mineJointObj_def (ρ : Measure (α × β)) (T : α × β → ℝ) :
    mineJointObj ρ T = mineObj ρ (ρ.fst.prod ρ.snd) T := by rfl

/-- At the zero test function $T = 0$, the joint MINE objective vanishes for any probability
measure $\rho$. -/
@[simp, grind =]
theorem mineJointObj_zero (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mineJointObj ρ (fun _ ↦ 0) = 0 := by rw [mineJointObj_def, mineObj_zero]

/-- The **MINE mutual information estimator** $I_{\mathrm{MINE}}(X; Y)$ over a family
$\Theta \subseteq (\alpha \times \beta \to \mathbb{R})$ of test functions:
$\sup_{T \in \Theta} \bigl(\mathbb{E}_\rho[T] - \log \mathbb{E}_{\rho_1 \otimes \rho_2}[e^T]\bigr)$.
-/
noncomputable def mineEstimator (ρ : Measure (α × β)) (Θ : Set (α × β → ℝ)) : ℝ :=
  sSup (mineJointObj ρ '' Θ)

/-- Definitional unfolding of `mineEstimator`. -/
theorem mineEstimator_def (ρ : Measure (α × β)) (Θ : Set (α × β → ℝ)) :
    mineEstimator ρ Θ = sSup (mineJointObj ρ '' Θ) := by rfl

/-- **Donsker–Varadhan / MINE variational lower bound** in `ℝ≥0∞`: for probability measures $\mu$
and $\nu$, $\mathrm{ofReal}(\mathrm{mineObj}(\mu, \nu, T)) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem ofReal_mineObj_le_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x)) ν) :
    ENNReal.ofReal (mineObj μ ν T) ≤ klDiv μ ν := by
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hT heT

/-- **Donsker–Varadhan / MINE variational lower bound** in `ℝ`: when
$D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$,
$\mathrm{mineObj}(\mu, \nu, T) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem mineObj_le_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x)) ν) (hkl : klDiv μ ν ≠ ∞) :
    mineObj μ ν T ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).1 (ofReal_mineObj_le_klDiv hT heT)

/-- **MINE mutual information lower bound** in `ℝ≥0∞`: for a joint probability measure $\rho$ on
$\alpha \times \beta$, $\mathrm{ofReal}(\mathrm{mineJointObj}(\rho, T)) \le I(\rho)$. -/
theorem ofReal_mineJointObj_le_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (hT : Integrable T ρ)
    (heT : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) :
    ENNReal.ofReal (mineJointObj ρ T) ≤ mutualInfo ρ := by
  rw [mineJointObj_def, mutualInfo_def]
  exact ofReal_mineObj_le_klDiv hT heT

/-- **MINE mutual information lower bound** in `ℝ`: when $I(\rho) < \infty$,
$\mathrm{mineJointObj}(\rho, T) \le I(\rho)$. -/
theorem mineJointObj_le_toReal_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (hT : Integrable T ρ)
    (heT : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) (hmi : mutualInfo ρ ≠ ∞) :
    mineJointObj ρ T ≤ (mutualInfo ρ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hmi).1 (ofReal_mineJointObj_le_mutualInfo hT heT)

/-- **MINE estimator lower bound** ($I(X; Y) \ge I_{\mathrm{MINE}}(X; Y)$): for any joint
probability measure $\rho$ with finite mutual information and any nonempty family $\Theta$ of
admissible test functions, `mineEstimator ρ Θ ≤ (mutualInfo ρ).toReal`. -/
theorem mineEstimator_le_toReal_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {Θ : Set (α × β → ℝ)} (hΘ_ne : Θ.Nonempty)
    (hΘ : ∀ T ∈ Θ, Integrable T ρ ∧ Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd))
    (hmi : mutualInfo ρ ≠ ∞) :
    mineEstimator ρ Θ ≤ (mutualInfo ρ).toReal := by
  rw [mineEstimator_def]
  refine csSup_le (hΘ_ne.image _) ?_
  rintro _ ⟨T, hTΘ, rfl⟩
  exact mineJointObj_le_toReal_mutualInfo (hΘ T hTΘ).1 (hΘ T hTΘ).2 hmi

/-- **Donsker–Varadhan / MINE variational supremum representation of relative entropy**:
$D_{\mathrm{KL}}(\mu \Vert \nu)$ equals the supremum of `ENNReal.ofReal (mineObj μ ν T)` over all
bounded measurable test functions $T$. -/
theorem klDiv_eq_iSup_ofReal_mineObj (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (T : α → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ x, |T x| ≤ C),
      ENNReal.ofReal (mineObj μ ν T) := by
  exact TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp

/-- **Donsker–Varadhan / MINE variational supremum representation of mutual information**:
$I(\rho)$ equals the supremum of `ENNReal.ofReal (mineJointObj ρ T)` over all bounded measurable
test functions $T : \alpha \times \beta \to \mathbb{R}$. -/
theorem mutualInfo_eq_iSup_ofReal_mineJointObj (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ⨆ (T : α × β → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ z, |T z| ≤ C),
      ENNReal.ofReal (mineJointObj ρ T) := by
  rw [mutualInfo_def, klDiv_eq_iSup_ofReal_mineObj]; rfl

/-- **Attainment of the MINE bound at the log-likelihood ratio**: when $\mu \ll \nu$,
$D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$, and $\frac{\mathrm{d}\mu}{\mathrm{d}\nu} > 0$
$\nu$-almost everywhere, evaluating `mineObj μ ν` at the log-likelihood ratio `llr μ ν` recovers
$(D_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal}$. -/
theorem mineObj_llr_eq_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ∞) (hpos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal) :
    mineObj μ ν (llr μ ν) = (klDiv μ ν).toReal := by
  have h_int : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.1 hkl).2
  have hexp_ae : (fun x ↦ Real.exp (llr μ ν x)) =ᵐ[ν] fun x ↦ (μ.rnDeriv ν x).toReal := by
    filter_upwards [hpos] with x hx; rw [llr_def, Real.exp_log hx]
  have hexp_int : ∫ x, Real.exp (llr μ ν x) ∂ν = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hμν, probReal_univ]
  rw [mineObj_def, hexp_int, Real.log_one, sub_zero, toReal_klDiv hμν h_int,
    probReal_univ, probReal_univ, add_sub_cancel_right]

/-- The **SMILE clipping function** $\mathrm{clip}(t, -\tau, \tau) = \max(-\tau, \min(\tau, t))$,
which clips the log-density-ratio estimate $T(x)$ to $[-\tau, \tau]$ so that the exponentiated
density ratio $e^{\mathrm{clip}(T(x), -\tau, \tau)}$ lies in $[e^{-\tau}, e^\tau]$. -/
noncomputable def smileClip (τ t : ℝ) : ℝ :=
  max (-τ) (min τ t)

/-- Definitional unfolding of `smileClip`. -/
theorem smileClip_def (τ t : ℝ) :
    smileClip τ t = max (-τ) (min τ t) := by rfl

/-- `smileClip τ` is continuous for every clipping threshold $\tau$. -/
@[fun_prop]
theorem continuous_smileClip (τ : ℝ) : Continuous (smileClip τ) := by
  unfold smileClip; fun_prop

/-- `smileClip τ` is measurable for every clipping threshold $\tau$. -/
@[fun_prop]
theorem measurable_smileClip (τ : ℝ) : Measurable (smileClip τ) :=
  (continuous_smileClip τ).measurable

/-- For $\tau \ge 0$, the SMILE clipped value has absolute value at most $\tau$. -/
theorem abs_smileClip_le {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    |smileClip τ t| ≤ τ := by
  rw [smileClip_def]
  exact abs_le.2 ⟨le_max_left (-τ) (min τ t), max_le (by linarith) (min_le_left τ t)⟩

/-- For $\tau \ge 0$, the absolute value of `smileClip τ t` never exceeds $|t|$. -/
theorem abs_smileClip_le_abs {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    |smileClip τ t| ≤ |t| := by
  rw [abs_le]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, smileClip_def]
    exact ⟨le_trans (by linarith) (le_trans (le_min (by linarith) ht) (le_max_right _ _)),
      max_le (by linarith) (min_le_right τ t)⟩
  · rw [abs_of_nonpos ht, smileClip_def]
    have h1 : -(-t) ≤ max (-τ) (min τ t) := by
      rw [neg_neg]
      exact (le_min (by linarith) le_rfl).trans (le_max_right _ _)
    exact ⟨h1, max_le (by linarith) ((min_le_right τ t).trans (by linarith))⟩

/-- For $\tau \ge 0$, the exponentiated SMILE clipped value lies in $[e^{-\tau}, e^\tau]$. -/
theorem exp_smileClip_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    Real.exp (smileClip τ t) ∈ Set.Icc (Real.exp (-τ)) (Real.exp τ) := by
  have h := abs_le.1 (abs_smileClip_le hτ t)
  exact ⟨Real.exp_le_exp.2 h.1, Real.exp_le_exp.2 h.2⟩

/-- For $\tau \ge 0$, SMILE clipping leaves $t$ unchanged if and only if $|t| \le \tau$. -/
theorem smileClip_eq_self_iff {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    smileClip τ t = t ↔ |t| ≤ τ := by
  refine ⟨fun h ↦ h ▸ abs_smileClip_le hτ t, fun ht ↦ ?_⟩
  have h := abs_le.1 ht
  rw [smileClip_def, min_eq_right h.2, max_eq_right h.1]

/-- The **SMILE clipped variational objective** with threshold $\tau$, defined as the MINE
objective evaluated at the clipped test function $x \mapsto \mathrm{smileClip}(\tau, T(x))$. -/
noncomputable def smileObj (τ : ℝ) (μ ν : Measure α) (T : α → ℝ) : ℝ :=
  mineObj μ ν (fun x ↦ smileClip τ (T x))

/-- Definitional unfolding of `smileObj`. -/
theorem smileObj_def (τ : ℝ) (μ ν : Measure α) (T : α → ℝ) :
    smileObj τ μ ν T = mineObj μ ν (fun x ↦ smileClip τ (T x)) := by rfl

private lemma integrable_smileClip_comp {μ : Measure α} [IsFiniteMeasure μ]
    {τ : ℝ} (hτ : 0 ≤ τ) {T : α → ℝ} (hT : Measurable T) :
    Integrable (fun x ↦ smileClip τ (T x)) μ :=
  .of_bound ((measurable_smileClip τ).comp hT).aestronglyMeasurable τ
    (ae_of_all _ fun x ↦ abs_smileClip_le hτ (T x))

private lemma integrable_exp_smileClip_comp {ν : Measure α} [IsFiniteMeasure ν]
    {τ : ℝ} (hτ : 0 ≤ τ) {T : α → ℝ} (hT : Measurable T) :
    Integrable (fun x ↦ Real.exp (smileClip τ (T x))) ν :=
  .of_bound (((measurable_smileClip τ).comp hT).exp).aestronglyMeasurable (Real.exp τ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (exp_smileClip_mem_Icc hτ (T x)).2)

/-- **Unconditional KL lower bound for the SMILE objective**: for any measurable test function
$T : \alpha \to \mathbb{R}$ and threshold $\tau \ge 0$, boundedness of `smileClip τ` guarantees
$\mathrm{ofReal}(\mathrm{smileObj}(\tau, \mu, \nu, T)) \le D_{\mathrm{KL}}(\mu \Vert \nu)$ without
requiring prior integrability assumptions on $T$ or $e^T$. -/
theorem ofReal_smileObj_le_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ : 0 ≤ τ) {T : α → ℝ} (hT : Measurable T) :
    ENNReal.ofReal (smileObj τ μ ν T) ≤ klDiv μ ν := by
  rw [smileObj_def]
  exact ofReal_mineObj_le_klDiv
    (integrable_smileClip_comp hτ hT) (integrable_exp_smileClip_comp hτ hT)

/-- **Real KL lower bound for the SMILE objective** when $D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$.
-/
theorem smileObj_le_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ : 0 ≤ τ) {T : α → ℝ} (hT : Measurable T) (hkl : klDiv μ ν ≠ ∞) :
    smileObj τ μ ν T ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).1 (ofReal_smileObj_le_klDiv hτ hT)

/-- **Equivalence of SMILE and MINE for large clipping thresholds**: whenever the clipping threshold
$\tau \ge 0$ dominates $|T(x)|$ pointwise, `smileObj τ μ ν T = mineObj μ ν T`. -/
theorem smileObj_eq_mineObj_of_abs_le {τ : ℝ} (hτ : 0 ≤ τ) (μ ν : Measure α) {T : α → ℝ}
    (hT : ∀ x, |T x| ≤ τ) :
    smileObj τ μ ν T = mineObj μ ν T := by
  rw [smileObj_def]; congr 1; ext x; exact (smileClip_eq_self_iff hτ (T x)).2 (hT x)

/-- **Limit consistency of SMILE to MINE as $\tau \to +\infty$** (`Theory.tex:16`): for any
measure $\mu$, probability measure $\nu$, and test function $T$ with $T \in L^1(\mu)$ and
$e^T \in L^1(\nu)$, $\lim_{\tau \to +\infty} \mathrm{smileObj}(\tau, \mu, \nu, T) =
\mathrm{mineObj}(\mu, \nu, T)$. -/
theorem tendsto_smileObj_atTop_mineObj {μ ν : Measure α}
    [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x)) ν) :
    Tendsto (fun τ ↦ smileObj τ μ ν T) atTop (𝓝 (mineObj μ ν T)) := by
  have h_clip : Tendsto (fun τ ↦ ∫ x, smileClip τ (T x) ∂μ) atTop (𝓝 (∫ x, T x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖T x‖) ?_ ?_ hT.norm ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
      exact (continuous_smileClip τ).comp_aestronglyMeasurable hT.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      filter_upwards with x
      simpa only [Real.norm_eq_abs] using abs_smileClip_le_abs hτ (T x)
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max 0 |T x|)] with τ hτ
      exact ((smileClip_eq_self_iff (le_trans (le_max_left _ _) hτ) (T x)).2
        (le_trans (le_max_right _ _) hτ)).symm
  have h_exp : Tendsto (fun τ ↦ ∫ x, Real.exp (smileClip τ (T x)) ∂ν) atTop
      (𝓝 (∫ x, Real.exp (T x) ∂ν)) := by
    have hae_T : AEStronglyMeasurable T ν := by
      have hlog : AEStronglyMeasurable (fun x ↦ Real.log (Real.exp (T x))) ν :=
        (Real.measurable_log.comp_aemeasurable heT.aemeasurable).aestronglyMeasurable
      simpa only [Real.log_exp] using hlog
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.exp (T x) + 1) ?_ ?_ (heT.add (integrable_const 1)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
      exact ((Real.continuous_exp.comp (continuous_smileClip τ)).comp_aestronglyMeasurable hae_T)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      by_cases hx : 0 ≤ T x
      · have hle : smileClip τ (T x) ≤ T x := by
          rw [smileClip_def]; exact max_le (by linarith) (min_le_right τ (T x))
        exact (Real.exp_le_exp.2 hle).trans (by linarith)
      · have hx_lt : T x ≤ 0 := le_of_not_ge hx
        have hle : smileClip τ (T x) ≤ 0 := by
          rw [smileClip_def]
          exact max_le (by linarith) ((min_le_right τ (T x)).trans hx_lt)
        have hexp_le : Real.exp (smileClip τ (T x)) ≤ 1 := by simpa using Real.exp_le_exp.2 hle
        linarith [Real.exp_pos (T x)]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max 0 |T x|)] with τ hτ
      rw [(smileClip_eq_self_iff (le_trans (le_max_left _ _) hτ) (T x)).2
        (le_trans (le_max_right _ _) hτ)]
  have hZ : 0 < ∫ x, Real.exp (T x) ∂ν := integral_exp_pos heT
  exact h_clip.sub ((Real.continuousAt_log hZ.ne').tendsto.comp h_exp)

/-- **Limit consistency of joint SMILE to joint MINE as $\tau \to +\infty$**. -/
theorem tendsto_smileJointObj_atTop_mineJointObj {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (hT : Integrable T ρ)
    (heT : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) :
    Tendsto (fun τ ↦ smileObj τ ρ (ρ.fst.prod ρ.snd) T) atTop (𝓝 (mineJointObj ρ T)) :=
  tendsto_smileObj_atTop_mineObj hT heT

end MINE

end Papers.arxiv_2111_07606
