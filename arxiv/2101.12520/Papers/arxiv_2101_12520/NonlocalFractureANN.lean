module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Non-Local Fracture Energy as an Artificial Neural Network

Formalization of Section 2.4 of Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`,
`eigenphase.tex`, lines 246--299, together with Fig. `\ref{PtUzXK}` / `ANN.eps`), proved under
standard Lean axioms:

1. **Spherical ball mollifier and Heaviside step activation (lines 257, 268)**:
   `ballMollifier3D`, unit mass `integral_ballMollifier3D`, and `heavisideActivation`.
2. **Integral ANN energy and $\epsilon$-thickening support (`\ref{LvwhYa}`, lines 278--294)**:
   `annInelasticEnergy`, `support_ballMollifier3D_convolution_eq_thickening`,
   `heavisideActivation_convolution_eq_indicator_thickening`,
   `heavisideActivation_convolution_one_sub_eq_thickening`,
   `annInelasticEnergy_one_sub_eq_thickening`, and `annConvolution_intact_vs_damage_counterexample`.
3. **Discrete two-layer ANN realization (`\ref{LvwhYa}`, Fig. `\ref{PtUzXK}`)**:
   `discreteNonlocalFractureANN`, `discreteNonlocalFractureANN_dims`,
   `discreteNonlocalFractureANN_hiddenLength`, `realizeEuclidScalar_discreteNonlocalFractureANN`,
   and `discreteNonlocalFractureANN_twoCell_witness`.

## Source correspondence

- `eigenphase.tex`, Section 2.4 (lines 246--299), and
  `ANN.eps` (`\label{PtUzXK}`):
  - Mollifier & activation (lines 257, 268): `ballMollifier3D`, `ballMollifier3D_eq_indicator`,
    `ballMollifier3D_nonneg`, `integrable_ballMollifier3D`, `integral_ballMollifier3D`,
    `heavisideActivation`, `heavisideActivation_nonneg`, `heavisideActivation_le_one`,
    `heavisideActivation_eq_one_iff`, `heavisideActivation_eq_zero_iff`.
  - Integral ANN functional (`\ref{LvwhYa}`, lines 278--294): `annInelasticEnergy`,
    `support_ballMollifier3D_convolution_subset_thickening`,
    `thickening_subset_support_ballMollifier3D_convolution`,
    `support_ballMollifier3D_convolution_eq_thickening`,
    `heavisideActivation_convolution_eq_indicator_thickening`,
    `heavisideActivation_convolution_one_sub_eq_thickening`,
    `annInelasticEnergy_one_sub_eq_thickening`,
    `annConvolution_intact_vs_damage_counterexample`.
  - Discrete ANN realization (Fig. `\ref{PtUzXK}`): `discreteNonlocalFractureANN`,
    `discreteNonlocalFractureANN_dims`, `discreteNonlocalFractureANN_hiddenLength`,
    `realizeEuclidScalar_discreteNonlocalFractureANN`,
    `discreteNonlocalFractureANN_twoCell_witness`.

## Formalization notes

- **Crack indicator sign convention and null-set support (`eigenphase.tex`, Section 2.4,
  `\ref{LvwhYa}` and line 285)**: Section 2.3 (`\ref{d86dG6}`, line 227) uses intact indicator
  $w \in \{0, 1\}$ ($w = 1$ intact, $w = 0$ eroded) with crack neighborhood $\{w = 0\}_\epsilon$,
  whereas Section 2.4 (line 285) writes $\{w \neq 0\}_\epsilon$ for $\varphi_\epsilon * w > 0$.
  For binary intact $w$, convolving $w$ picks out the intact neighborhood $\{w = 1\}_\epsilon$
  rather than $\{w = 0\}_\epsilon$ (`annConvolution_intact_vs_damage_counterexample`), while
  convolving $1 - w$ recovers $\{w = 0\}_\epsilon$ when $\{y \in \Omega \mid w(y) = 0\}$ is open
  (`heavisideActivation_convolution_one_sub_eq_thickening`,
  `annInelasticEnergy_one_sub_eq_thickening`). For general measurable $w \ge 0$,
  $(\varphi_\epsilon * w)(x)$ vanishes whenever $B_\epsilon(x) \cap \{w > 0\}$ is Lebesgue null;
  openness of $\{y \in \Omega \mid 0 < w(y)\}$ yields exact equality with `Metric.thickening`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open MeasureTheory Metric NeuralNetwork Set
open scoped Convolution ENNReal Topology

/-! ### 1. Three-Dimensional Spherical Ball Mollifier and Activation -/

section MollifierAndActivation

/-- Three-dimensional spherical ball mollifier (`eigenphase.tex`, line 257):
$\varphi_\epsilon(x) = \frac{1}{\frac{4}{3}\pi \epsilon^3}$ for $\|x\| < \epsilon$ and $0$
otherwise. -/
def ballMollifier3D (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x‖ < ε then 1 / (4 * Real.pi * ε ^ 3 / 3) else 0

/-- Definitional unfolding of `ballMollifier3D`. -/
theorem ballMollifier3D_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ballMollifier3D ε x = if ‖x‖ < ε then 1 / (4 * Real.pi * ε ^ 3 / 3) else 0 := by rfl

/-- Indicator-function representation of `ballMollifier3D` on `Metric.ball 0 ε`. -/
theorem ballMollifier3D_eq_indicator (ε : ℝ) :
    ballMollifier3D ε =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ε).indicator
        (fun _ ↦ 1 / (4 * Real.pi * ε ^ 3 / 3)) := by
  ext x
  rw [ballMollifier3D_def]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ε
  · have hx' : ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx' h), indicator_of_mem hx]
  · have hx' : ¬ ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx'), indicator_of_notMem hx]

/-- Nonnegativity of `ballMollifier3D` for $\epsilon \ge 0$. -/
theorem ballMollifier3D_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ballMollifier3D ε x := by
  rw [ballMollifier3D_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Integrability of `ballMollifier3D ε` with respect to three-dimensional Lebesgue measure. -/
theorem integrable_ballMollifier3D (ε : ℝ) : Integrable (ballMollifier3D ε) volume := by
  rw [ballMollifier3D_eq_indicator]
  exact (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const (hs := measure_ball_lt_top.ne))

/-- Unit total mass $\int_{\mathbb{R}^3} \varphi_\epsilon(x)\,dx = 1$ for every $\epsilon > 0$. -/
theorem integral_ballMollifier3D {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ballMollifier3D ε x = 1 := by
  rw [ballMollifier3D_eq_indicator, integral_indicator_const _ measurableSet_ball,
    Measure.real, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (pow_nonneg hε.le 3),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp [hpi, hε0]

/-- Binary Heaviside step activation function (`eigenphase.tex`, line 268):
$f(t) = 0$ for $t \le 0$ and $f(t) = 1$ for $t > 0$. -/
def heavisideActivation (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1

/-- Definitional unfolding of `heavisideActivation`. -/
theorem heavisideActivation_def (t : ℝ) :
    heavisideActivation t = if t ≤ 0 then 0 else 1 := by rfl

/-- Nonnegativity of `heavisideActivation`. -/
theorem heavisideActivation_nonneg (t : ℝ) : 0 ≤ heavisideActivation t := by
  rw [heavisideActivation_def]; split_ifs <;> norm_num

/-- Upper bound `heavisideActivation t ≤ 1`. -/
theorem heavisideActivation_le_one (t : ℝ) : heavisideActivation t ≤ 1 := by
  rw [heavisideActivation_def]; split_ifs <;> norm_num

/-- `heavisideActivation t = 1` if and only if `0 < t`. -/
@[simp]
theorem heavisideActivation_eq_one_iff (t : ℝ) : heavisideActivation t = 1 ↔ 0 < t := by
  rw [heavisideActivation_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ by norm_num at h1, fun hpos ↦ by linarith⟩
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `heavisideActivation t = 0` if and only if `t ≤ 0`. -/
@[simp]
theorem heavisideActivation_eq_zero_iff (t : ℝ) : heavisideActivation t = 0 ↔ t ≤ 0 := by
  rw [heavisideActivation_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · push Not at h
    exact ⟨fun h0 ↦ by norm_num at h0, fun hle ↦ by linarith⟩

end MollifierAndActivation

/-! ### 2. Integral Convolution Representation and Thickening Support -/

section IntegralConvolution

/-- Integral artificial neural network fracture energy (`\ref{LvwhYa}`):
$E_\epsilon^i(w) = \frac{G_c}{2\epsilon} \int_\Omega f\big((\varphi_\epsilon * w)(x)\big)\,dx$. -/
def annInelasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (Gc / (2 * ε)) *
    ∫ x in Ω, heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x)

/-- Definitional unfolding of `annInelasticEnergy`. -/
theorem annInelasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    annInelasticEnergy Ω Gc ε w =
      (Gc / (2 * ε)) *
        ∫ x in Ω, heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x) := by rfl

private lemma integrable_ballMollifier3D_mul_indicator
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ : MeasurableSet Ω) (hw : IntegrableOn w Ω volume) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ ballMollifier3D ε y * Ω.indicator w (x - y)) volume := by
  have hind : Integrable (Ω.indicator w) volume := hw.integrable_indicator hΩ
  have hshift : Integrable (fun y ↦ Ω.indicator w (x - y)) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding).2 hind
  have hmeas : AEStronglyMeasurable (ballMollifier3D ε) volume :=
    (integrable_ballMollifier3D ε).aestronglyMeasurable
  have hbdd : ∀ᵐ y ∂volume, ‖ballMollifier3D ε y‖ ≤ |1 / (4 * Real.pi * ε ^ 3 / 3)| := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [ballMollifier3D_def]
    split_ifs
    · exact le_rfl
    · simp
  exact hshift.bdd_mul hmeas hbdd

/-- Upper support inclusion for the mollified damage field: for any $\epsilon > 0$ and nonnegative
$w$ on $\Omega$, every point where $(\varphi_\epsilon * (1_\Omega w))(x) > 0$ lies inside the open
$\epsilon$-thickening of $\{y \in \Omega \mid 0 < w(y)\}$ (and hence inside its closed
$\epsilon$-thickening). -/
theorem support_ballMollifier3D_convolution_subset_thickening
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hw : ∀ x ∈ Ω, 0 ≤ w x) :
    {x | 0 < (ballMollifier3D ε ⋆ (Ω.indicator w)) x} ⊆
      thickening ε {y ∈ Ω | 0 < w y} := by
  intro x hx
  simp only [mem_ofPred_eq, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hx
  have hex : ∃ y, 0 < ballMollifier3D ε y * Ω.indicator w (x - y) := by
    by_contra hall
    push Not at hall
    have hle : ∫ y, ballMollifier3D ε y * Ω.indicator w (x - y) ≤ 0 := integral_nonpos hall
    linarith
  obtain ⟨y, hy⟩ := hex
  have hφ_nonneg : 0 ≤ ballMollifier3D ε y := ballMollifier3D_nonneg hε.le y
  have hw_nonneg : 0 ≤ Ω.indicator w (x - y) := indicator_nonneg hw (x - y)
  have hφ_pos : 0 < ballMollifier3D ε y := by
    by_contra h0
    have heq : ballMollifier3D ε y = 0 := le_antisymm (not_lt.1 h0) hφ_nonneg
    simp [heq] at hy
  have hw_pos : 0 < Ω.indicator w (x - y) := by
    by_contra h0
    have heq : Ω.indicator w (x - y) = 0 := le_antisymm (not_lt.1 h0) hw_nonneg
    simp [heq] at hy
  have hy_norm : ‖y‖ < ε := by
    rw [ballMollifier3D_def] at hφ_pos
    split_ifs at hφ_pos with hlt
    · exact hlt
    · simp at hφ_pos
  have hxy_mem : x - y ∈ {z ∈ Ω | 0 < w z} := by
    by_cases hmem : x - y ∈ Ω
    · rw [indicator_of_mem hmem] at hw_pos; exact ⟨hmem, hw_pos⟩
    · rw [indicator_of_notMem hmem] at hw_pos; simp at hw_pos
  rw [mem_thickening_iff]
  refine ⟨x - y, hxy_mem, ?_⟩
  rw [dist_eq_norm, sub_sub_cancel]
  exact hy_norm

/-- Lower support inclusion when the active crack region $S = \{y \in \Omega \mid 0 < w(y)\}$ is
open: every point in `Metric.thickening ε S` satisfies
$(\varphi_\epsilon * (1_\Omega w))(x) > 0$. -/
theorem thickening_subset_support_ballMollifier3D_convolution
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hΩ : MeasurableSet Ω) (hw_int : IntegrableOn w Ω volume)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hopen : IsOpen {y ∈ Ω | 0 < w y}) :
    thickening ε {y ∈ Ω | 0 < w y} ⊆
      {x | 0 < (ballMollifier3D ε ⋆ (Ω.indicator w)) x} := by
  intro x hx
  rw [mem_thickening_iff] at hx
  obtain ⟨z, hzS, hdist⟩ := hx
  simp only [mem_ofPred_eq, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ballMollifier3D ε y * Ω.indicator w (x - y)
  have hg_int : Integrable g volume := integrable_ballMollifier3D_mul_indicator hΩ hw_int ε x
  have hg_nonneg : 0 ≤ g :=
    fun y ↦ mul_nonneg (ballMollifier3D_nonneg hε.le y) (indicator_nonneg hw (x - y))
  have hg_not_le : ¬ ∫ y, g y ≤ 0 := by
    intro hle
    have hae : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).1
        (le_antisymm hle (integral_nonneg hg_nonneg))
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball 0 ε ∩ (fun y ↦ x - y) ⁻¹' {y ∈ Ω | 0 < w y}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (hopen.preimage (continuous_const.sub continuous_id))
    have hy₀ : x - z ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        rwa [dist_eq_norm] at hdist
      · simpa using hzS
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x - z, hy₀⟩
    have hsub_ne : U ⊆ {y | g y ≠ 0} := by
      rintro y ⟨hy_ball, hyS⟩
      simp only [mem_preimage, mem_ofPred_eq] at hyS
      have hφ_pos : 0 < ballMollifier3D ε y := by
        rw [ballMollifier3D_def]
        have hlt : ‖y‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        positivity
      have hw_pos : 0 < Ω.indicator w (x - y) := by
        rw [indicator_of_mem hyS.1]; exact hyS.2
      exact (mul_pos hφ_pos hw_pos).ne'
    exact (measure_mono_null hsub_ne hae).not_gt hU_pos
  exact lt_of_not_ge hg_not_le

/-- Exact support identity (`eigenphase.tex`, line 285): when $S = \{y \in \Omega \mid 0 < w(y)\}$
is open and $w \ge 0$ is integrable on $\Omega$, the positivity set of $\varphi_\epsilon * w$
coincides with the open $\epsilon$-thickening `Metric.thickening ε S` (which is contained in
`Metric.cthickening ε S`). -/
theorem support_ballMollifier3D_convolution_eq_thickening
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hΩ : MeasurableSet Ω) (hw_int : IntegrableOn w Ω volume)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hopen : IsOpen {y ∈ Ω | 0 < w y}) :
    {x | 0 < (ballMollifier3D ε ⋆ (Ω.indicator w)) x} =
      thickening ε {y ∈ Ω | 0 < w y} :=
  Subset.antisymm
    (support_ballMollifier3D_convolution_subset_thickening hε hw)
    (thickening_subset_support_ballMollifier3D_convolution hε hΩ hw_int hw hopen)

/-- Filtered mollifier indicator identity (`eigenphase.tex`, lines 285--294):
$f\big((\varphi_\epsilon * (1_\Omega w))(x)\big)$ equals the indicator function of the open
$\epsilon$-thickening of $\{y \in \Omega \mid 0 < w(y)\}$ whenever that active set is open. -/
theorem heavisideActivation_convolution_eq_indicator_thickening
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hΩ : MeasurableSet Ω) (hw_int : IntegrableOn w Ω volume)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hopen : IsOpen {y ∈ Ω | 0 < w y})
    (x : EuclideanSpace ℝ (Fin 3)) :
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x) =
      (thickening ε {y ∈ Ω | 0 < w y}).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hsupp := support_ballMollifier3D_convolution_eq_thickening hε hΩ hw_int hw hopen
  by_cases hx : x ∈ thickening ε {y ∈ Ω | 0 < w y}
  · rw [indicator_of_mem hx, heavisideActivation_eq_one_iff]
    have hx' : x ∈ {z | 0 < (ballMollifier3D ε ⋆ (Ω.indicator w)) z} := hsupp.symm ▸ hx
    exact hx'
  · rw [indicator_of_notMem hx, heavisideActivation_eq_zero_iff]
    have hx' : x ∉ {z | 0 < (ballMollifier3D ε ⋆ (Ω.indicator w)) z} := by rwa [hsupp]
    exact not_lt.1 hx'

/-- Complementary binary-field formulation reconciling Section 2.3 (`\{w = 0\}_\epsilon`,
line 227) and Section 2.4 (`\{w \neq 0\}_\epsilon`, line 285): for a binary intact field
$w : \Omega \to \{0, 1\}$, convolving the damage indicator $1 - w$ yields the open
$\epsilon$-thickening of the eroded set $\{y \in \Omega \mid w(y) = 0\}$. -/
theorem heavisideActivation_convolution_one_sub_eq_thickening
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hΩ : MeasurableSet Ω)
    (hw_int : IntegrableOn (fun y ↦ 1 - w y) Ω volume)
    (hw : ∀ x ∈ Ω, w x = 0 ∨ w x = 1) (hopen : IsOpen {y ∈ Ω | w y = 0})
    (x : EuclideanSpace ℝ (Fin 3)) :
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x) =
      (thickening ε {y ∈ Ω | w y = 0}).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hset : {y ∈ Ω | 0 < (1 - w y)} = {y ∈ Ω | w y = 0} := by
    ext y
    simp only [mem_ofPred_eq, sub_pos]
    refine ⟨fun ⟨hyΩ, hlt⟩ ↦ ⟨hyΩ, ?_⟩, fun ⟨hyΩ, h0⟩ ↦ ⟨hyΩ, by linarith⟩⟩
    rcases hw y hyΩ with h0 | h1
    · exact h0
    · linarith
  have hnonneg : ∀ y ∈ Ω, 0 ≤ 1 - w y := fun y hyΩ ↦ by
    rcases hw y hyΩ with h0 | h1 <;> linarith
  have hopen' : IsOpen {y ∈ Ω | 0 < (1 - w y)} := hset ▸ hopen
  rw [heavisideActivation_convolution_eq_indicator_thickening hε hΩ hw_int hnonneg hopen' x, hset]

/-- Integral fracture energy identity for the complementary damage field $1 - w$
(`eigenphase.tex`, Eq. `(\ref{LvwhYa})`): for a binary intact field $w : \Omega \to \{0, 1\}$ whose
eroded set $\{y \in \Omega \mid w(y) = 0\}$ is open and whose damage indicator $1 - w$ is
integrable on $\Omega$, `annInelasticEnergy Ω Gc ε (fun y ↦ 1 - w y)` equals
$\frac{G_c}{2\epsilon} |\Omega \cap \{w = 0\}_\epsilon|$. -/
theorem annInelasticEnergy_one_sub_eq_thickening
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Gc ε : ℝ} (hε : 0 < ε) (hΩ : MeasurableSet Ω)
    (hw_int : IntegrableOn (fun y ↦ 1 - w y) Ω volume)
    (hw : ∀ x ∈ Ω, w x = 0 ∨ w x = 1) (hopen : IsOpen {y ∈ Ω | w y = 0}) :
    annInelasticEnergy Ω Gc ε (fun y ↦ 1 - w y) =
      (Gc / (2 * ε)) * volume.real (Ω ∩ thickening ε {y ∈ Ω | w y = 0}) := by
  rw [annInelasticEnergy_def]
  congr 1
  calc
    ∫ x in Ω, heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x)
      = ∫ x in Ω, (thickening ε {y ∈ Ω | w y = 0}).indicator (fun _ ↦ (1 : ℝ)) x := by
          refine setIntegral_congr_ae hΩ (Filter.Eventually.of_forall fun x _ ↦ ?_)
          exact heavisideActivation_convolution_one_sub_eq_thickening
            hε hΩ hw_int hw hopen x
    _ = volume.real (Ω ∩ thickening ε {y ∈ Ω | w y = 0}) := by
          rw [setIntegral_indicator (isOpen_thickening.measurableSet), setIntegral_const,
            smul_eq_mul, mul_one]

/-- Concrete counterexample for the intact-vs-damage sign convention between Section 2.3 and
Section 2.4 (`eigenphase.tex`, `\ref{d86dG6}` line 227 vs `\ref{LvwhYa}` line 285): on
$\Omega = B(0, 3) \subset \mathbb{R}^3$ with $\epsilon = 1/2$ and binary intact indicator
$w(x) = \mathbf{1}_{\|x\| \ge 1}$ (eroded set $\{x \in \Omega \mid w(x) = 0\} = B(0, 1)$),
convolving $w$ directly gives $f((\varphi_\epsilon * w)(0)) = 0$ at $x_0 = 0 \in \{w = 0\}_\epsilon$
and $f((\varphi_\epsilon * w)(x_1)) = 1$ at $x_1 = (2, 0, 0) \notin \overline{\{w = 0\}}_\epsilon$,
whereas convolving $1 - w$ produces $1$ at $x_0$ and $0$ at $x_1$. -/
theorem annConvolution_intact_vs_damage_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 3
    let ε : ℝ := 1 / 2
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ if ‖x‖ < 1 then 0 else 1
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    (∀ x ∈ Ω, w x = 0 ∨ w x = 1) ∧ x₀ ∈ Ω ∧ x₁ ∈ Ω ∧
    x₀ ∈ thickening ε {x ∈ Ω | w x = 0} ∧
    x₁ ∉ cthickening ε {x ∈ Ω | w x = 0} ∧
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x₀) = 0 ∧
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x₁) = 1 ∧
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x₀) = 1 ∧
    heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x₁) = 0 := by
  intro Ω ε w x₀ x₁
  have hε : 0 < ε := by norm_num [ε]
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have hx₁_norm : ‖x₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    simp [x₁, Fin.sum_univ_three]
  have hw_bin : ∀ x ∈ Ω, w x = 0 ∨ w x = 1 := fun x _ ↦ by dsimp [w]; split_ifs <;> simp
  have hx₀_mem : x₀ ∈ Ω := by simp [Ω, x₀]
  have hx₁_mem : x₁ ∈ Ω := by simp [Ω, hx₁_norm]; norm_num
  have hcrack_eq : {x ∈ Ω | w x = 0} = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, Ω, w]
    refine ⟨?_, fun hlt ↦ ⟨by linarith, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)⟩⟩
    rintro ⟨_, h0⟩
    split_ifs at h0 with hlt
    · exact hlt
    · norm_num at h0
  have hx₀_thick : x₀ ∈ thickening ε {x ∈ Ω | w x = 0} := by
    rw [hcrack_eq, mem_thickening_iff]
    exact ⟨0, by simp, by simp [x₀, hε]⟩
  have hx₁_not_cthick : x₁ ∉ cthickening ε {x ∈ Ω | w x = 0} := by
    rw [hcrack_eq, mem_cthickening_iff]
    have hinf :
        (1 : ℝ≥0∞) ≤ Metric.infEDist x₁ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      refine le_infEDist.mpr fun y hy ↦ ?_
      have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hdist : (1 : ℝ) ≤ dist x₁ y := by
        have hsub : ‖x₁‖ - ‖y‖ ≤ ‖x₁ - y‖ := norm_sub_norm_le x₁ y
        rw [dist_eq_norm]
        linarith
      rw [edist_dist]
      simpa using ENNReal.ofReal_le_ofReal hdist
    intro hle
    have h1 : (1 : ℝ) ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε.le).mp (by simpa using hinf.trans hle)
    norm_num [ε] at h1
  have hw_conv_x₀ : heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x₀) = 0 := by
    have hzero : (ballMollifier3D ε ⋆ (Ω.indicator w)) x₀ = 0 := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, x₀, zero_sub]
      have hint_zero : ∀ y, ballMollifier3D ε y * Ω.indicator w (-y) = 0 := by
        intro y
        rw [ballMollifier3D_def]
        split_ifs with hy
        · have hy_lt : ‖-y‖ < 1 := by rw [norm_neg]; norm_num [ε] at hy; linarith
          have hmem : -y ∈ Ω := by simp only [Ω, Metric.mem_ball, dist_zero_right]; linarith
          have hw0 : w (-y) = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd hy_lt h)
          rw [indicator_of_mem hmem, hw0, mul_zero]
        · simp
      simp [hint_zero]
    rw [hzero, heavisideActivation_eq_zero_iff]
  have hw_conv_x₁ : heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator w)) x₁) = 1 := by
    have hone : (ballMollifier3D ε ⋆ (Ω.indicator w)) x₁ = 1 := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hint_eq : ∀ y, ballMollifier3D ε y * Ω.indicator w (x₁ - y) = ballMollifier3D ε y := by
        intro y
        rw [ballMollifier3D_def]
        split_ifs with hy
        · have hnorm_upper : ‖x₁ - y‖ < 3 := by
            have := norm_sub_le x₁ y; norm_num [ε] at hy; linarith
          have hnorm_lower : 1 ≤ ‖x₁ - y‖ := by
            have := norm_sub_norm_le x₁ y; norm_num [ε] at hy; linarith
          have hmem : x₁ - y ∈ Ω := by
            simpa [Ω, Metric.mem_ball, dist_zero_right] using hnorm_upper
          have hw1 : w (x₁ - y) = 1 :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hnorm_lower))
          rw [indicator_of_mem hmem, hw1, mul_one]
        · simp
      simp_rw [hint_eq]
      exact integral_ballMollifier3D hε
    rw [hone, heavisideActivation_eq_one_iff]
    exact zero_lt_one
  have hopen_crack : IsOpen {y ∈ Ω | w y = 0} := hcrack_eq ▸ Metric.isOpen_ball
  have hw_int : IntegrableOn (fun y ↦ 1 - w y) Ω volume := by
    have hmeas_w : Measurable w :=
      Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        measurable_const measurable_const
    have hbound : ∀ᵐ y ∂(volume.restrict Ω), ‖1 - w y‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall fun y ↦ by dsimp [w]; split_ifs <;> norm_num
    exact IntegrableOn.of_bound measure_ball_lt_top
      (measurable_const.sub hmeas_w).aestronglyMeasurable 1 hbound
  have hdmg_x₀ :
      heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x₀) = 1 := by
    rw [heavisideActivation_convolution_one_sub_eq_thickening
      hε hΩ_meas hw_int hw_bin hopen_crack x₀, indicator_of_mem hx₀_thick]
  have hdmg_x₁ :
      heavisideActivation ((ballMollifier3D ε ⋆ (Ω.indicator (fun y ↦ 1 - w y))) x₁) = 0 := by
    have hx₁_not_thick : x₁ ∉ thickening ε {x ∈ Ω | w x = 0} :=
      fun h ↦ hx₁_not_cthick (thickening_subset_cthickening ε _ h)
    rw [heavisideActivation_convolution_one_sub_eq_thickening
      hε hΩ_meas hw_int hw_bin hopen_crack x₁, indicator_of_notMem hx₁_not_thick]
  exact ⟨hw_bin, hx₀_mem, hx₁_mem, hx₀_thick, hx₁_not_cthick,
    hw_conv_x₀, hw_conv_x₁, hdmg_x₀, hdmg_x₁⟩

end IntegralConvolution

/-! ### 3. Discrete Two-Layer Artificial Neural Network Realization -/

section DiscreteANN

/-- Discrete two-layer Artificial Neural Network realizing the non-local fracture energy
(`eigenphase.tex`, Eq. `(\ref{LvwhYa})` and Fig. `\ref{PtUzXK}` / `ANN.eps`) on an $n$-cell
discretization with interaction kernel matrix $K_{jk} = \int_{\Omega_j}\int_{\Omega_k}
\varphi_\epsilon(x - y)\,dy\,dx$ and cell volumes `cellVol`. -/
@[expose] def discreteNonlocalFractureANN (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (cellVol : Fin n → ℝ) (Gc ε : ℝ) : ANN where
  inDim := n
  outDim := 1
  chain := ANNChain.cons
    { weight := K, bias := 0 }
    (ANNChain.single
      { weight := Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ (Gc / (2 * ε)) * cellVol j
        bias := 0 })

/-- Definitional unfolding of `discreteNonlocalFractureANN`. -/
theorem discreteNonlocalFractureANN_def (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (cellVol : Fin n → ℝ) (Gc ε : ℝ) :
    discreteNonlocalFractureANN n K cellVol Gc ε =
      { inDim := n
        outDim := 1
        chain := ANNChain.cons
          { weight := K, bias := 0 }
          (ANNChain.single
            { weight := Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ (Gc / (2 * ε)) * cellVol j
              bias := 0 }) } := rfl

/-- Layer dimension profile `[n, n, 1]` of `discreteNonlocalFractureANN`. -/
theorem discreteNonlocalFractureANN_dims (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (cellVol : Fin n → ℝ) (Gc ε : ℝ) :
    (discreteNonlocalFractureANN n K cellVol Gc ε).dims = [n, n, 1] := rfl

/-- Hidden-layer depth `1` of `discreteNonlocalFractureANN` (matching Fig. `\ref{PtUzXK}`). -/
theorem discreteNonlocalFractureANN_hiddenLength (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (cellVol : Fin n → ℝ) (Gc ε : ℝ) :
    (discreteNonlocalFractureANN n K cellVol Gc ε).hiddenLength = 1 := rfl

/-- Exact scalar realization formula for `discreteNonlocalFractureANN` with Heaviside step
activation (`eigenphase.tex`, Eq. `(\ref{LvwhYa})` and Fig. `\ref{PtUzXK}`):
$\Phi_{\mathrm{ANN}}(w) = \frac{G_c}{2\epsilon} \sum_{j=0}^{n-1} V_j\, f\Big(\sum_{k=0}^{n-1}
K_{jk} w_k\Big)$. -/
theorem realizeEuclidScalar_discreteNonlocalFractureANN (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (cellVol : Fin n → ℝ) (Gc ε : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (discreteNonlocalFractureANN n K cellVol Gc ε).realizeEuclidScalar
        heavisideActivation rfl rfl w =
      (Gc / (2 * ε)) *
        ∑ j : Fin n, cellVol j * heavisideActivation (∑ k : Fin n, K j k * w k) := by
  simp only [ANN.realizeEuclidScalar_def, ANN.realizeAt_rfl, ANN.realize_mk,
    discreteNonlocalFractureANN_def, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_apply, multidimAct_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
    add_zero, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Discrete nonlocal interaction matrix $K_{jk} = \int_{\Omega_j}\int_{\Omega_k}
\varphi_\epsilon(x - y)\,dy\,dx$ induced by `ballMollifier3D` on an $n$-cell partition. -/
def mollifierCellMatrix (n : ℕ) (cell : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ x in cell j, ∫ y in cell k, ballMollifier3D ε (x - y)

/-- Definitional unfolding of `mollifierCellMatrix`. -/
theorem mollifierCellMatrix_def (n : ℕ) (cell : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (ε : ℝ) :
    mollifierCellMatrix n cell ε =
      Matrix.of fun j k ↦ ∫ x in cell j, ∫ y in cell k, ballMollifier3D ε (x - y) := by rfl

/-- Nonnegativity of every entry of `mollifierCellMatrix` for $\epsilon \ge 0$. -/
theorem mollifierCellMatrix_nonneg (n : ℕ) (cell : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    {ε : ℝ} (hε : 0 ≤ ε) (j k : Fin n) :
    0 ≤ mollifierCellMatrix n cell ε j k :=
  MeasureTheory.integral_nonneg fun _ ↦
    MeasureTheory.integral_nonneg fun _ ↦ ballMollifier3D_nonneg hε _

private lemma ann_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧
        (∫ x, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x, f i x ∂μ from (this s hf).2
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; exact ⟨by simp, by simp⟩
  | insert i t hi ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    have hi' := ht i (Finset.mem_insert_self _ _)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi'.add h1, (integral_add hi' h1).trans (by rw [h2])⟩

/-- **Continuous-to-discrete ANN bridge (`\ref{LvwhYa}`, Fig. `\ref{PtUzXK}`)**: on a disjoint
measurable finite-volume cell partition $\Omega = \bigsqcup_{k=0}^{n-1} \Omega_k$ and piecewise
constant damage vector `wVec`, the hidden-layer pre-activation of
`discreteNonlocalFractureANN n (mollifierCellMatrix n cell ε) cellVol Gc ε` coincides with
the cellwise integral of the continuous convolution `ballMollifier3D ε ⋆ (Ω.indicator w)`. -/
theorem realizeEuclidScalar_mollifierCellANN {n : ℕ}
    (cell : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (hmeas : ∀ k, MeasurableSet (cell k))
    (hdisj : Pairwise fun j k ↦ Disjoint (cell j) (cell k))
    (hfin : ∀ k, volume (cell k) ≠ ⊤)
    (cellVol : Fin n → ℝ) (Gc ε : ℝ) (wVec : Fin n → ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ k : Fin n, cell k
    let w : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y ↦ ∑ k : Fin n, wVec k * (cell k).indicator (fun _ ↦ (1 : ℝ)) y
    (discreteNonlocalFractureANN n (mollifierCellMatrix n cell ε) cellVol Gc ε).realizeEuclidScalar
        heavisideActivation rfl rfl (WithLp.toLp 2 wVec) =
      (Gc / (2 * ε)) * ∑ j : Fin n, cellVol j *
        heavisideActivation (∫ x in cell j, (ballMollifier3D ε ⋆ (Ω.indicator w)) x) := by
  intro Ω w
  refine (realizeEuclidScalar_discreteNonlocalFractureANN n (mollifierCellMatrix n cell ε)
    cellVol Gc ε (WithLp.toLp 2 wVec)).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hΩ_ind : Ω.indicator w = ∑ k : Fin n, (cell k).indicator (fun _ ↦ wVec k) := by
    ext y
    simp only [Finset.sum_apply, Ω, w, Set.indicator]
    split_ifs with hmem
    · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hmem
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkk : k = k₀
      · subst hkk; simp [hk₀]
      · have hnot : y ∉ cell k := Set.disjoint_left.mp (hdisj hkk).symm hk₀
        simp [hnot]
    · simp only [Set.mem_iUnion, not_exists] at hmem
      simp [hmem]
  have hconv (x : EuclideanSpace ℝ (Fin 3)) :
      (ballMollifier3D ε ⋆ (Ω.indicator w)) x =
        ∑ k : Fin n, wVec k * ∫ y in cell k, ballMollifier3D ε (x - y) := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hmp := (Measure.measurePreserving_sub_left volume x).integral_comp
      (Homeomorph.subLeft x).measurableEmbedding
      (fun z ↦ ballMollifier3D ε (x - z) * Ω.indicator w z)
    simp only [sub_sub_cancel] at hmp
    rw [hmp, hΩ_ind]
    simp only [Finset.sum_apply, Finset.mul_sum]
    have hterm : ∀ k : Fin n,
        Integrable (fun y ↦ ballMollifier3D ε (x - y) *
          (cell k).indicator (fun _ ↦ wVec k) y) volume := fun k ↦ by
      rw [show (fun y ↦ ballMollifier3D ε (x - y) * (cell k).indicator (fun _ ↦ wVec k) y) =
          (cell k).indicator (fun y ↦ ballMollifier3D ε (x - y) * wVec k) from funext fun y ↦ by
            by_cases hy : y ∈ cell k <;> simp [hy]]
      refine (integrable_indicator_iff (hmeas k)).mpr ?_
      have hm : AEStronglyMeasurable (fun y ↦ ballMollifier3D ε (x - y) * wVec k)
          (volume.restrict (cell k)) := by
        refine (Measurable.mul ?_ measurable_const).aestronglyMeasurable
        refine Measurable.ite ?_ measurable_const measurable_const
        exact measurableSet_lt
          (continuous_norm.comp (continuous_const.sub continuous_id)).measurable measurable_const
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (hfin k)) hm
        (|1 / (4 * Real.pi * ε ^ 3 / 3)| * |wVec k|) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [ballMollifier3D_def]
      split_ifs
      · exact le_rfl
      · simp
    rw [ann_integral_finset_sum Finset.univ fun k _ ↦ hterm k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun y ↦ ballMollifier3D ε (x - y) * (cell k).indicator (fun _ ↦ wVec k) y) =
        (cell k).indicator (fun y ↦ wVec k * ballMollifier3D ε (x - y)) from funext fun y ↦ by
          by_cases hy : y ∈ cell k <;> simp [hy, mul_comm]]
    rw [integral_indicator (hmeas k), integral_const_mul]
  simp_rw [hconv]
  have hint_k : ∀ k : Fin n,
      Integrable (fun x ↦ wVec k * ∫ y in cell k, ballMollifier3D ε (x - y))
        (volume.restrict (cell j)) := fun k ↦ by
    have hprod_meas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ballMollifier3D ε (p.1 - p.2))
        ((volume.restrict (cell j)).prod (volume.restrict (cell k))) := by
      refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
      exact measurableSet_lt
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable measurable_const
    have hfm_j : IsFiniteMeasure (volume.restrict (cell j)) :=
      ⟨by simpa using (hfin j).lt_top⟩
    have hfm_k : IsFiniteMeasure (volume.restrict (cell k)) :=
      ⟨by simpa using (hfin k).lt_top⟩
    have hprod_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ballMollifier3D ε (p.1 - p.2))
        ((volume.restrict (cell j)).prod (volume.restrict (cell k))) :=
      Integrable.of_bound hprod_meas |1 / (4 * Real.pi * ε ^ 3 / 3)|
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, ballMollifier3D_def]
          split_ifs <;> simp)
    exact (hprod_int.integral_prod_left).const_mul (wVec k)
  rw [ann_integral_finset_sum Finset.univ fun k _ ↦ hint_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mollifierCellMatrix_def, Matrix.of_apply]
  ring

/-- Concrete two-cell non-vacuity witness for `discreteNonlocalFractureANN`: with uniform
interaction kernel $K_{jk} = 1/2$, unit cell volumes $V = (1, 1)$, $G_c = 1$, and $\epsilon = 1/2$,
the two-layer network has layer profile `[2, 2, 1]`, hidden depth `1`, vanishes on `0`, and
evaluates to `2` on the single-cell indicator `WithLp.toLp 2 ![0, 1]`. -/
theorem discreteNonlocalFractureANN_twoCell_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
    let cellVol : Fin 2 → ℝ := ![1, 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2)).dims = [2, 2, 1] ∧
    (discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2)).hiddenLength = 1 ∧
    (discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2)).realizeEuclidScalar
        heavisideActivation rfl rfl 0 = 0 ∧
    (discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2)).realizeEuclidScalar
        heavisideActivation rfl rfl w = 2 := by
  intro K cellVol w
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine (realizeEuclidScalar_discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2) 0).trans ?_
    have hz : heavisideActivation 0 = 0 := (heavisideActivation_eq_zero_iff 0).2 le_rfl
    simp [hz]
  · refine (realizeEuclidScalar_discreteNonlocalFractureANN 2 K cellVol 1 (1 / 2) w).trans ?_
    have h0 : heavisideActivation (∑ k : Fin 2, K 0 k * w k) = 1 := by
      rw [heavisideActivation_eq_one_iff]; simp [K, w, Fin.sum_univ_two]
    have h1 : heavisideActivation (∑ k : Fin 2, K 1 k * w k) = 1 := by
      rw [heavisideActivation_eq_one_iff]; simp [K, w, Fin.sum_univ_two]
    rw [Fin.sum_univ_two, h0, h1]
    simp [cellVol]; norm_num

end DiscreteANN

end Papers.arxiv_2101_12520
