module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.Defs
public import Papers.arxiv_2103_03204.SparseBlockModels
public import Papers.arxiv_2103_03204.StieltjesEquation

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Sharpness and Statement-Discrepancy Witnesses for `arXiv:2103.03204v1`

Probabilistic and measure-theoretic counterexamples witnessing four statement discrepancies in
`arXiv:2103.03204v1`: (1) the finite-measure mass factor `N(ℝ)` in `\eqref{bound}`, (2) the
subcritical origin atom `(1 - c / 2)₊ δ₀` for the sparse block Laplacian, (3) distributional vs
`SignedMeasure ℝ` convergence for dilute Rademacher weights, and (4) joint pair independence vs
separate marginal independence in the symmetric rank-two model.

## Main declarations

* `Papers.«arxiv-2103.03204».not_norm_inv_one_add_mul_resolventTransform_le_max_of_isFiniteMeasure`
* `Papers.«arxiv-2103.03204».mpBulkDensityMeasure`,
  `Papers.«arxiv-2103.03204».blockLaplacian_subcritical_zero_atom_counterexample`
* `Papers.«arxiv-2103.03204».dilute_rademacher_not_exists_signedWeightLimit`
* `Papers.«arxiv-2103.03204».effectiveMediumMeasure_one_singleton_zero`,
  `Papers.«arxiv-2103.03204».exists_pair_swap_symmetricRankTwo_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `\label{bound}`,
  `\label{ex1}`, Example 3, `\label{t:2}`, `\label{t:Ag}` (Clause (iii)).

## Formalization notes

* Statement discrepancy / formalization notes:
  1. In `\eqref{bound}` (`main.tex` line 447), Cauchy–Schwarz on a finite Borel measure `N`
     introduces a factor `N(ℝ)`, witnessed at `N = 10 • δ₁`, `ξ = -1 / 9`, `z = i / 3`.
  2. In `\eqref{ex1}` (`main.tex` lines 324–333) and Theorem `\ref{t:2}` (`main.tex` lines
     370–374), for `0 < c < 2` (`0 < c₁ < b`) the limiting probability law carries the origin atom
     `(1 - c / 2) δ₀` (`(1 - c₁ / b) δ₀`) alongside the continuous bulk density.
  3. In Example 3 (`main.tex` line 351), the rescaled Rademacher tilted measures `w̃_n` converge to
     `δ₀'` as distributions of order `1`, not weakly in `SignedMeasure ℝ`.
  4. In Theorem `\ref{t:Ag}` Clause (iii) (`main.tex` lines 770–775), mutual independence of the
     combined pairs `((x_α, y_α))_α` is needed rather than separate mutual independence.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-- For `N = 10 • δ₁`, `ξ = -1 / 9`, and `z = i / 3`, `N` is finite and `z.im ≠ 0`, yet
`‖(1 + ξ * resolventTransform N z)⁻¹‖ = 3` exceeds `max 2 (4 * |ξ| / |z.im|) = 2`. -/
theorem not_norm_inv_one_add_mul_resolventTransform_le_max_of_isFiniteMeasure :
    let N : Measure ℝ := (10 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let ξ : ℝ := -1 / 9
    let z : ℂ := Complex.I / 3
    IsFiniteMeasure N ∧ z.im ≠ 0 ∧
      max 2 (4 * |ξ| / |z.im|) < ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ := by
  dsimp only; refine ⟨⟨by simp⟩, by simp, ?_⟩
  rw [resolventTransform_apply, integral_smul_measure, integral_dirac]
  have hval : (1 + ((-1 / 9 : ℝ) : ℂ) *
      ((10 : ℝ≥0∞).toReal • resolvent (R := ℝ) (Complex.I / 3) (1 : ℝ)))⁻¹ = 3 * Complex.I := by
    simp only [ENNReal.toReal_ofNat, Complex.real_smul, resolvent, Ring.inverse_eq_inv',
      Complex.coe_algebraMap]
    apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> norm_num
  have hlhs : max (2 : ℝ) (4 * |-1 / 9| / |(Complex.I / 3 : ℂ).im|) = 2 := by
    simp only [Complex.div_ofNat_im, Complex.I_im]; norm_num
  rw [hval, hlhs, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; norm_num

/-- Purely continuous Marchenko–Pastur bulk density measure at `b = 2, c₁ = 1` (`c = 1`), omitting
the subcritical origin atom `(1 / 2) δ₀`. -/
def mpBulkDensityMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal
    (Real.sqrt (((Real.sqrt 2 + Real.sqrt 1) ^ 2 - x) *
      (x - (Real.sqrt 2 - Real.sqrt 1) ^ 2)) / (4 * Real.pi * x)))

theorem mpBulkDensityMeasure_def : mpBulkDensityMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal
    (Real.sqrt (((Real.sqrt 2 + Real.sqrt 1) ^ 2 - x) *
      (x - (Real.sqrt 2 - Real.sqrt 1) ^ 2)) / (4 * Real.pi * x))) := by rfl

@[simp, grind =]
theorem mpBulkDensityMeasure_singleton_zero : mpBulkDensityMeasure {0} = 0 := by
  rw [mpBulkDensityMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]

@[simp, grind =]
theorem mpBulkDensityMeasure_univ : mpBulkDensityMeasure Set.univ = ENNReal.ofReal (1 / 2) := by
  have hdecomp := scaledMarchenkoPasturMeasure_eq_withDensity
    (b := 2) (c₁ := 1) (by norm_num) (by norm_num)
  have hbulk_eq : volume.withDensity (fun x ↦ ENNReal.ofReal
      (Real.sqrt (((Real.sqrt 2 + Real.sqrt 1) ^ 2 - x) *
        (x - (Real.sqrt 2 - Real.sqrt 1) ^ 2)) / (2 * Real.pi * 2 * x))) =
      mpBulkDensityMeasure := by
    rw [mpBulkDensityMeasure_def]
    exact withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal (by ring))
  rw [hbulk_eq] at hdecomp
  have huniv : scaledMarchenkoPasturMeasure 2 1 Set.univ = 1 := measure_univ
  rw [hdecomp, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    show max (0 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num,
    show (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at huniv
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (by rwa [add_comm] at huniv)

private lemma integral_pi_eval {I α : Type*} [Fintype I] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (q : I) (g : α → ℝ) :
    ∫ ω : I → α, g (ω q) ∂(Measure.pi fun _ : I ↦ ν) = ∫ x, g x ∂ν := by
  have hev := measurePreserving_eval (fun _ : I ↦ ν) q; conv_rhs => rw [← hev.map_eq]
  exact (integral_map (measurable_pi_apply q).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm

private lemma secondMomentMatrix_pi_eval {I α ι : Type*} [Fintype I] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (q : I) (f : α → ι → ℝ) :
    secondMomentMatrix (Measure.pi fun _ : I ↦ ν) (fun ω ↦ f (ω q)) = secondMomentMatrix ν f := by
  ext i j; rw [secondMomentMatrix_apply, secondMomentMatrix_apply]
  exact integral_pi_eval ν q (fun x ↦ f x i * f x j)

private lemma variance_pi_eval {I α : Type*} [Fintype I] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (q : I) (g : α → ℝ) :
    variance (fun ω : I → α ↦ g (ω q)) (Measure.pi fun _ : I ↦ ν) = variance g ν :=
  (measurePreserving_eval (fun _ : I ↦ ν) q).variance_fun_comp
    (Measurable.of_discrete (f := g)).aemeasurable

private lemma rank_weightedRankOneSum_le {α ι : Type*} [Fintype α] [Fintype ι]
    (ξ : α → ℝ) (y : α → ι → ℝ) : (weightedRankOneSum ξ y).rank ≤ Fintype.card α := by
  let L : Matrix ι α ℝ := Matrix.of fun i a ↦ ξ a * y a i
  let R : Matrix α ι ℝ := Matrix.of fun a j ↦ y a j
  have hprod : weightedRankOneSum ξ y = L * R := by
    ext i j; simp [weightedRankOneSum_apply, Matrix.mul_apply, L, R, mul_assoc]
  rw [hprod]; exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private lemma spectralMeasure_singleton_zero_ge_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hrank : 2 * A.rank ≤ Fintype.card ι) :
    ENNReal.ofReal (1 / 2) ≤ (A.spectralMeasure hA : Measure ℝ) {0} ∧
      1 / 2 ≤ (A.spectralMeasure hA : Measure ℝ).real {0} := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : (Fintype.card ι : ℝ) ≤ 2 * ((Fintype.card ι - A.rank : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card ι ≤ 2 * (Fintype.card ι - A.rank) by omega)
  have hreal : 1 / 2 ≤ (A.spectralMeasure hA : Measure ℝ).real {0} := by
    rw [measureReal_def, Matrix.spectralMeasure_apply_singleton_zero, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div,
      le_div_iff₀ hpos]; linarith
  refine ⟨?_, hreal⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (A.spectralMeasure hA : Measure ℝ) {0})]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma not_tendsto_probabilityMeasure_of_singleton_zero_ge_half
    {μs : ℕ → ProbabilityMeasure ℝ} (hge : ∀ n, ENNReal.ofReal (1 / 2) ≤ (μs n : Measure ℝ) {0})
    {μ : ProbabilityMeasure ℝ} (hμ0 : (μ : Measure ℝ) {0} = 0) : ¬ Tendsto μs atTop (𝓝 μ) := by
  intro hlim
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
    (isClosed_singleton (x := (0 : ℝ)))
  rw [hμ0] at hport
  have hconst : ENNReal.ofReal (1 / 2) ≤ atTop.limsup (fun n ↦ (μs n : Measure ℝ) {0}) :=
    (limsup_const (ENNReal.ofReal (1 / 2))).symm.trans_le
      (limsup_le_limsup (Eventually.of_forall hge))
  exact not_lt_of_ge (hconst.trans hport) (ENNReal.ofReal_pos.mpr (by norm_num))

/-- Subcritical (`c = 1 ∈ (0, 2)`) block-Laplacian counterexample: with `r + 2` blocks of dimension
`d r = r + 2`, deterministic edge weights `ξ = 1`, and mutually independent normalized isotropic
Rademacher vectors satisfying quadratic-form concentration, every realization of
`blockLaplacianMatrix` assigns spectral mass at least `1 / 2` to `{0}`, while
`mpBulkDensityMeasure` has zero mass at `{0}` and total mass `1 / 2`. -/
theorem blockLaplacian_subcritical_zero_atom_counterexample :
    let d : ℕ → ℕ := fun r ↦ r + 2
    let p : ℕ → ℝ := fun _ ↦ 1
    let Ω_L : ℕ → Type := fun r ↦ UpperPair (r + 2) → (Fin (r + 2) → Bool)
    let P_L : ∀ r, Measure (Ω_L r) := fun r ↦ Measure.pi (fun _ ↦ rademacherCubeMeasure (r + 2))
    let ξ_L : ∀ r, UpperPair (r + 2) → Ω_L r → ℝ := fun _ _ _ ↦ 1
    let v_L : ∀ r, UpperPair (r + 2) → Ω_L r → Fin (r + 2) → ℝ :=
      fun r q ω ↦ rademacherIsotropicVec (r + 2) (ω q)
    (∀ r, IsProbabilityMeasure (P_L r)) ∧ Tendsto d atTop atTop ∧
      Tendsto (fun r ↦ ((r + 2 : ℕ) : ℝ) * p r / (d r : ℝ)) atTop (𝓝 1) ∧
      (∀ r, iIndepFun (v_L r) (P_L r)) ∧
      (∀ r q, secondMomentMatrix (P_L r) (v_L r q) = ((r + 2 : ℕ) : ℝ)⁻¹ • 1) ∧
      (∀ r q ω, ‖WithLp.toLp 2 (v_L r q ω)‖ ^ 2 = 1) ∧
      (∀ ε > 0, ∀ᶠ r in atTop, ∀ (q : UpperPair (r + 2))
          (D : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ),
          ‖D‖ = 1 → variance (fun ω ↦ v_L r q ω ⬝ᵥ (D *ᵥ v_L r q ω)) (P_L r) < ε) ∧
      (∀ r (ω : Ω_L r), 1 / 2 ≤
        ((blockLaplacianMatrix (fun q ↦ ξ_L r q ω) (fun q ↦ v_L r q ω)).spectralMeasure
          (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ).real {0}) ∧
      mpBulkDensityMeasure {0} = 0 ∧ mpBulkDensityMeasure Set.univ = ENNReal.ofReal (1 / 2) ∧
      ¬ IsProbabilityMeasure mpBulkDensityMeasure ∧
      (∀ (ω : ∀ r, Ω_L r) (μ : ProbabilityMeasure ℝ), (μ : Measure ℝ) {0} = 0 →
        ¬ Tendsto (fun r ↦ (blockLaplacianMatrix (fun q ↦ ξ_L r q (ω r))
          (fun q ↦ v_L r q (ω r))).spectralMeasure
          (isHermitian_blockLaplacianMatrix _ _)) atTop (𝓝 μ)) := by
  dsimp only
  have hd_top : Tendsto (fun r : ℕ ↦ r + 2) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ Nat.le_add_right r 2) tendsto_id
  let matL (r : ℕ) (ω : UpperPair (r + 2) → Fin (r + 2) → Bool) :=
    blockLaplacianMatrix (fun _ : UpperPair (r + 2) ↦ (1 : ℝ))
      (fun q ↦ rademacherIsotropicVec (r + 2) (ω q))
  have hspec (r : ℕ) (ω : UpperPair (r + 2) → Fin (r + 2) → Bool) :
      ENNReal.ofReal (1 / 2) ≤
        ((matL r ω).spectralMeasure (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ)
          {0} ∧
      1 / 2 ≤
        ((matL r ω).spectralMeasure (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ).real
          {0} := by
    apply spectralMeasure_singleton_zero_ge_half; rw [Fintype.card_prod, Fintype.card_fin]
    have hrk : (matL r ω).rank ≤ Fintype.card (UpperPair (r + 2)) := by
      dsimp only [matL]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
      exact rank_weightedRankOneSum_le _ _
    rw [card_upperPair] at hrk
    have h1 := Nat.mul_div_le ((r + 2) * (r + 1)) 2
    have h2 : (r + 2) * (r + 1) ≤ (r + 2) * (r + 2) := Nat.mul_le_mul_left (r + 2) (by omega)
    exact (Nat.mul_le_mul_left 2 hrk).trans (by simpa using h1.trans h2)
  refine ⟨fun _ ↦ inferInstance, hd_top,
    tendsto_const_nhds.congr fun r ↦ by rw [mul_one, div_self (Nat.cast_ne_zero.mpr (by omega))],
    fun r ↦ (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ rademacherIsotropicVec (r + 2)) (fun _ ↦ .of_discrete),
    fun r q ↦ by rw [secondMomentMatrix_pi_eval, secondMomentMatrix_rademacherIsotropicVec],
    fun r q ω ↦ norm_toLp_rademacherIsotropicVec_sq (by omega) (ω q), ?_,
    fun r ω ↦ (hspec r ω).2, mpBulkDensityMeasure_singleton_zero, mpBulkDensityMeasure_univ, ?_,
    fun ω μ hμ0 ↦ not_tendsto_probabilityMeasure_of_singleton_zero_ge_half
      (fun r ↦ (hspec r (ω r)).1) hμ0⟩
  · intro ε hε
    have hlim : Tendsto (fun r : ℕ ↦ (2 : ℝ) / ((r + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd_top))
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with r hr q D hD
    rw [variance_pi_eval (rademacherCubeMeasure (r + 2)) q
      (fun x ↦ rademacherIsotropicVec (r + 2) x ⬝ᵥ (D *ᵥ rademacherIsotropicVec (r + 2) x))]
    have hb := variance_rademacherIsotropicVec_quadraticForm (r + 2) D
    rw [hD, one_pow, mul_one] at hb; exact hb.trans_lt hr
  · intro hP
    have hto := congrArg ENNReal.toReal (@measure_univ _ _ mpBulkDensityMeasure hP)
    rw [mpBulkDensityMeasure_univ, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hto
    norm_num at hto

private abbrev unifBool : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure unifBool := by
  refine ⟨?_⟩; have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [unifBool, Measure.uniformOfFinset, huniv, Finset.sum_pair (by decide), add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]; norm_num [ENNReal.inv_two_add_inv_two]

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ b, f b ∂unifBool = (f true + f false) / 2 := by
  have _ := isProbabilityMeasure_uniformBool
  rw [integral_fintype (μ := unifBool) .of_finite, Fintype.sum_bool]
  have h1 (b : Bool) : unifBool.real {b} = 1 / 2 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    norm_num
  rw [h1 true, h1 false, smul_eq_mul, smul_eq_mul]; ring

private def oddSqrtCutoffFun (x : ℝ) : ℝ :=
  if 0 ≤ x then min 1 (Real.sqrt x) else -min 1 (Real.sqrt (-x))

private def oddSqrtCutoffBCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup oddSqrtCutoffFun
    (continuous_if_le continuous_const continuous_id
      (continuous_const.min Real.continuous_sqrt).continuousOn
      (continuous_const.min (Real.continuous_sqrt.comp continuous_neg)).neg.continuousOn
      fun x hx ↦ by subst hx; simp) 1
    fun x ↦ by
      simp only [oddSqrtCutoffFun, Real.norm_eq_abs]; split_ifs with hx
      · rw [abs_of_nonneg (le_min zero_le_one (Real.sqrt_nonneg x))]; exact min_le_left 1 _
      · rw [abs_neg, abs_of_nonneg (le_min zero_le_one (Real.sqrt_nonneg (-x)))]
        exact min_le_left 1 _

/-- For `m_rad n = (n + 1)³` and symmetric Rademacher weights `ξ_rad n = ±(n + 1)⁻¹` on `Bool`,
the moment bounds (`p ∈ {1, 2, 3}`) and weak second-moment convergence to `δ₀` hold, yet the
tilted signed measures `tiltedWeightSignedMeasure ((m_rad n) / (n + 1)) (P_rad n) (ξ_rad n)` admit
no weak limit in `SignedMeasure ℝ`. -/
theorem dilute_rademacher_not_exists_signedWeightLimit :
    let m_rad : ℕ → ℕ := fun n ↦ (n + 1) ^ 3
    let P_rad : ℕ → Measure Bool := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
    let ξ_rad : ℕ → Bool → ℝ := fun n b ↦ if b then ((n + 1 : ℝ))⁻¹ else -((n + 1 : ℝ))⁻¹
    (∀ n, ∀ p ∈ ({1, 2, 3} : Finset ℕ),
        ((m_rad n : ℝ) / (n + 1 : ℝ)) * ∫ b, |ξ_rad n b| ^ (p + 1) ∂(P_rad n) ≤ 1) ∧
      Tendsto (fun n ↦ ((m_rad n : ℝ) / (n + 1 : ℝ)) * ∫ b, ξ_rad n b ∂(P_rad n)) atTop (𝓝 0) ∧
      (∀ φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n ↦ ∫ x, φ x ∂tiltedSecondMomentMeasure
            ((m_rad n : ℝ) / (n + 1 : ℝ)) (P_rad n) (ξ_rad n))
          atTop (𝓝 (∫ x, φ x ∂Measure.dirac 0))) ∧
      ¬ ∃ ws : SignedMeasure ℝ, TendstoSignedMeasureWeakly
        (fun n ↦ tiltedWeightSignedMeasure ((m_rad n : ℝ) / (n + 1 : ℝ)) (P_rad n) (ξ_rad n))
        ws := by
  intro m_rad P_rad ξ_rad
  have hprob : ∀ n, IsProbabilityMeasure (P_rad n) := fun _ ↦ isProbabilityMeasure_uniformBool
  have hrat (n : ℕ) : (m_rad n : ℝ) / (n + 1 : ℝ) = (n + 1 : ℝ) ^ 2 := by
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    dsimp only [m_rad]; push_cast; field_simp [hne]
  have habs (n : ℕ) (b : Bool) : |ξ_rad n b| = ((n + 1 : ℝ))⁻¹ := by
    cases b <;> simp [ξ_rad, abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℝ))⁻¹)]
  have hcast_top : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨?_, tendsto_const_nhds.congr fun n ↦ by rw [integral_uniformBool]; simp [ξ_rad], ?_, ?_⟩
  · intro n p hp
    have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by norm_cast; omega
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hrat, integral_uniformBool, habs, habs, add_self_div_two]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hne)]
    · rw [show (n + 1 : ℝ) ^ 2 * ((n + 1 : ℝ))⁻¹ ^ 3 = ((n + 1 : ℝ))⁻¹ by field_simp [hne]]
      exact inv_le_one_of_one_le₀ hge1
    · rw [show (n + 1 : ℝ) ^ 2 * ((n + 1 : ℝ))⁻¹ ^ 4 = ((n + 1 : ℝ))⁻¹ ^ 2 by field_simp [hne]]
      have hinv := inv_le_one_of_one_le₀ hge1; nlinarith [(by positivity : 0 ≤ ((n + 1 : ℝ))⁻¹)]
  · intro φ; rw [integral_dirac]
    have heval (n : ℕ) :
        ∫ x, φ x ∂tiltedSecondMomentMeasure ((m_rad n : ℝ) / (n + 1 : ℝ)) (P_rad n) (ξ_rad n) =
          (φ (((n + 1 : ℝ))⁻¹) + φ (-((n + 1 : ℝ))⁻¹)) / 2 := by
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [tiltedSecondMomentMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hrat]
      have htoReal : (fun x : ℝ ↦ (ENNReal.ofReal ((n + 1 : ℝ) ^ 2 * x ^ 2)).toReal • φ x) =
          fun x ↦ ((n + 1 : ℝ) ^ 2 * x ^ 2) * φ x := by
        ext x; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      rw [htoReal, integral_map (Measurable.of_discrete (f := ξ_rad n)).aemeasurable
        (by fun_prop), integral_uniformBool]
      have hsq_t : (n + 1 : ℝ) ^ 2 * (ξ_rad n true) ^ 2 = 1 := by
        simp only [ξ_rad, ↓reduceIte]; field_simp [hne]
      have hsq_f : (n + 1 : ℝ) ^ 2 * (ξ_rad n false) ^ 2 = 1 := by
        simp only [ξ_rad, Bool.false_eq_true, ↓reduceIte]; field_simp [hne]
      rw [hsq_t, hsq_f, one_mul, one_mul]; rfl
    simp_rw [heval]
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast_top
    simpa [add_halves] using (((φ.continuous.tendsto 0).comp hinv0).add
      ((φ.continuous.tendsto 0).comp (by simpa using hinv0.neg))).div_const 2
  · rintro ⟨ws, hws⟩
    have htest := (tendstoSignedMeasureWeakly_def _ _).mp hws oddSqrtCutoffBCF
    have hval (n : ℕ) :
        SignedMeasure.realIntegral
            (tiltedWeightSignedMeasure ((m_rad n : ℝ) / (n + 1 : ℝ)) (P_rad n) (ξ_rad n))
            oddSqrtCutoffBCF = Real.sqrt (n + 1 : ℝ) := by
      have _ := hprob n
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hge1 : (1 : ℝ) ≤ n + 1 := by norm_cast; omega
      have hmem2 : MemLp (ξ_rad n) 2 (P_rad n) :=
        memLp_of_bounded (a := -1) (b := 1) (ae_of_all _ fun b ↦ by
          rw [Set.mem_Icc, ← abs_le, habs]; exact inv_le_one_of_one_le₀ hge1) .of_discrete 2
      rw [realIntegral_tiltedWeightSignedMeasure (by positivity) hmem2, hrat, integral_uniformBool]
      set t : ℝ := ((n + 1 : ℝ))⁻¹
      have hsqrt_le1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hge1)
      have htrue : oddSqrtCutoffBCF (ξ_rad n true) * ξ_rad n true = Real.sqrt t * t := by
        change oddSqrtCutoffFun t * t = Real.sqrt t * t
        rw [oddSqrtCutoffFun, ite_eq_left (inv_pos.mpr hpos).le, min_eq_right hsqrt_le1]
      have hfalse : oddSqrtCutoffBCF (ξ_rad n false) * ξ_rad n false = Real.sqrt t * t := by
        change oddSqrtCutoffFun (-t) * (-t) = Real.sqrt t * t
        rw [oddSqrtCutoffFun, ite_eq_right (by linarith [inv_pos.mpr hpos]), neg_neg,
          min_eq_right hsqrt_le1, neg_mul_neg]
      rw [htrue, hfalse, add_self_div_two]; dsimp only [t]; rw [Real.sqrt_inv]
      have hsqrt_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc (n + 1 : ℝ) ^ 2 * ((Real.sqrt (n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ))⁻¹)
          = Real.sqrt (n + 1 : ℝ) ^ 2 * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
              rw [Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
        _ = Real.sqrt (n + 1 : ℝ) := by field_simp [hsqrt_ne]
    simp_rw [hval] at htest
    exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_sqrt_atTop.comp hcast_top) _ htest

/-- At parameter `c = 1`, `effectiveMediumMeasure 1` assigns zero mass to the origin `{0}`. -/
@[simp, grind =]
theorem effectiveMediumMeasure_one_singleton_zero : effectiveMediumMeasure 1 {0} = 0 := by
  let μ := effectiveMediumMeasure 1
  have hbound : ∀ η : ℝ, 0 < η → (μ.real {0}) ^ 3 ≤ 2 * η ^ 2 := by
    intro η hη; let z : ℂ := (η : ℂ) * Complex.I
    have hz_re : z.re = 0 := by simp [z]
    have hz_im : z.im = η := by simp [z]
    have hz_ne : z.im ≠ 0 := by rw [hz_im]; exact hη.ne'
    have hz_norm : ‖z‖ = η := by simp [z, abs_of_pos hη]
    set f := resolventTransform μ z
    have hker_int : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) μ := by
      simpa only [RCLike.im_eq_complex_im, Complex.im_resolvent_real] using
        (integrable_resolvent_of_im_ne_zero (μ := μ) hz_ne).im
    have hset_le : ∫ x in ({0} : Set ℝ), z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ ≤ f.im := by
      rw [im_resolventTransform]; exact setIntegral_le_integral hker_int
        (ae_of_all _ fun x ↦ div_nonneg (by rw [hz_im]; exact hη.le) (by positivity))
    have hset_eq : ∫ x in ({0} : Set ℝ), z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ =
        μ.real {0} * η⁻¹ := by
      have hcongr : EqOn (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2))
          (fun _ ↦ η⁻¹) ({0} : Set ℝ) := fun x hx ↦ by
        dsimp only; rw [mem_singleton_iff.mp hx, hz_re, hz_im, sub_zero, sq, zero_mul, zero_add]
        field_simp [hη.ne']
      rw [setIntegral_congr_fun (measurableSet_singleton 0) hcongr, setIntegral_const, smul_eq_mul]
    rw [hset_eq] at hset_le
    have ha_le : μ.real {0} ≤ ‖z * f‖ := by
      rw [norm_mul, hz_norm]
      have hmul := mul_le_mul_of_nonneg_left
        (hset_le.trans ((le_abs_self f.im).trans (Complex.abs_im_le_norm f))) hη.le
      rwa [mul_comm η (μ.real {0} * η⁻¹), mul_assoc, inv_mul_cancel₀ hη.ne', mul_one] at hmul
    have hzf_le1 : ‖z * f‖ ≤ 1 := by
      have hn := norm_resolventTransform_le (μ := μ) hz_ne
      rw [hz_im, abs_of_pos hη, probReal_univ, mul_one] at hn; rw [norm_mul, hz_norm]
      exact (mul_le_mul_of_nonneg_left hn hη.le).trans_eq (mul_inv_cancel₀ hη.ne')
    have hcub := resolventTransform_effectiveMediumMeasure_cubic_eq_zero (c := 1) zero_le_one hz_ne
    have hzf_cub : (z * f) ^ 3 = z ^ 2 * (z * f) + z ^ 2 := by
      dsimp only [f, μ] at hcub ⊢; push_cast at hcub; linear_combination z ^ 2 * hcub
    have hcub_norm : ‖z * f‖ ^ 3 ≤ 2 * η ^ 2 := by
      calc ‖z * f‖ ^ 3 = ‖z ^ 2 * (z * f) + z ^ 2‖ := by rw [← norm_pow, hzf_cub]
        _ ≤ ‖z ^ 2 * (z * f)‖ + ‖z ^ 2‖ := norm_add_le _ _
        _ = η ^ 2 * ‖z * f‖ + η ^ 2 := by rw [norm_mul, norm_pow, hz_norm]
        _ ≤ η ^ 2 * 1 + η ^ 2 := by gcongr
        _ = 2 * η ^ 2 := by ring
    exact (pow_le_pow_left₀ measureReal_nonneg ha_le 3).trans hcub_norm
  have ha0 : μ.real {0} = 0 := by
    by_contra hne
    have ha_pos : 0 < μ.real {0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have ha_le1 : μ.real {0} ≤ 1 := by simp [μ]
    nlinarith [hbound ((μ.real {0}) ^ 2 / 2) (by positivity), pow_pos ha_pos 3]
  exact (measureReal_eq_zero_iff (measure_ne_top μ {0})).mp ha0

private def flipSignCube (d : ℕ) (p : Bool × (Fin d → Bool)) : Fin d → Bool :=
  fun i ↦ if p.1 then p.2 i else !p.2 i

private lemma rademacherIsotropicVec_flipSignCube (d : ℕ) (p : Bool × (Fin d → Bool))
    (i : Fin d) : rademacherIsotropicVec d (flipSignCube d p) i =
      (if p.1 then (1 : ℝ) else -1) * rademacherIsotropicVec d p.2 i := by
  rw [rademacherIsotropicVec_apply, rademacherIsotropicVec_apply, flipSignCube]
  cases p.1 <;> cases p.2 i <;> simp <;> ring

private def centeredRademacherMeasure (d : ℕ) : Measure (Fin d → Bool) :=
  (unifBool.prod (rademacherCubeMeasure d)).map (flipSignCube d)

private instance instIsProbabilityMeasure_centeredRademacherMeasure (d : ℕ) :
    IsProbabilityMeasure (centeredRademacherMeasure d) := by
  have _ := isProbabilityMeasure_uniformBool
  exact ⟨by rw [centeredRademacherMeasure,
    Measure.map_apply (Measurable.of_discrete (f := flipSignCube d)) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma integral_centeredRademacherMeasure_vec (d : ℕ) (i : Fin d) :
    ∫ ω, rademacherIsotropicVec d ω i ∂centeredRademacherMeasure d = 0 := by
  have _ := isProbabilityMeasure_uniformBool
  rw [centeredRademacherMeasure,
    integral_map (Measurable.of_discrete (f := flipSignCube d)).aemeasurable .of_discrete]
  simp_rw [rademacherIsotropicVec_flipSignCube]; rw [integral_prod _ .of_finite]
  have hin (b : Bool) :
      ∫ y, (if b then (1 : ℝ) else -1) * rademacherIsotropicVec d y i ∂rademacherCubeMeasure d =
        (if b then (1 : ℝ) else -1) * ∫ y, rademacherIsotropicVec d y i ∂rademacherCubeMeasure d :=
    integral_const_mul _ _
  simp_rw [hin]; rw [integral_mul_const, integral_uniformBool]; norm_num

private lemma secondMomentMatrix_centeredRademacherMeasure (d : ℕ) :
    secondMomentMatrix (centeredRademacherMeasure d) (rademacherIsotropicVec d) =
      (d : ℝ)⁻¹ • 1 := by
  have _ := isProbabilityMeasure_uniformBool
  rw [← secondMomentMatrix_rademacherIsotropicVec d]; ext i j
  rw [secondMomentMatrix_apply, secondMomentMatrix_apply, centeredRademacherMeasure,
    integral_map (Measurable.of_discrete (f := flipSignCube d)).aemeasurable .of_discrete]
  have hpt (p : Bool × (Fin d → Bool)) :
      rademacherIsotropicVec d (flipSignCube d p) i *
          rademacherIsotropicVec d (flipSignCube d p) j =
        rademacherIsotropicVec d p.2 i * rademacherIsotropicVec d p.2 j := by
    rw [rademacherIsotropicVec_flipSignCube, rademacherIsotropicVec_flipSignCube]
    cases p.1 <;> simp
  simp_rw [hpt]
  have hsnd : MeasurePreserving Prod.snd (unifBool.prod (rademacherCubeMeasure d))
      (rademacherCubeMeasure d) := measurePreserving_snd
  conv_rhs => rw [← hsnd.map_eq]
  exact (integral_map
    (Measurable.of_discrete (f := (Prod.snd : Bool × (Fin d → Bool) → Fin d → Bool))).aemeasurable
    (Measurable.of_discrete (f := fun ω : Fin d → Bool ↦
      rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j)).aestronglyMeasurable).symm

private lemma variance_centeredRademacherMeasure_quadraticForm (d : ℕ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    variance (fun ω ↦ rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω))
      (centeredRademacherMeasure d) ≤ 2 * ‖D‖ ^ 2 / d := by
  have _ := isProbabilityMeasure_uniformBool
  let qf : (Fin d → Bool) → ℝ :=
    fun ω ↦ rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω)
  have hmp1 : MeasurePreserving (flipSignCube d) (unifBool.prod (rademacherCubeMeasure d))
      (centeredRademacherMeasure d) := ⟨.of_discrete, rfl⟩
  have hsnd : MeasurePreserving Prod.snd (unifBool.prod (rademacherCubeMeasure d))
      (rademacherCubeMeasure d) := measurePreserving_snd
  rw [← hmp1.variance_fun_comp (f := qf) (Measurable.of_discrete (f := qf)).aemeasurable]
  have hpt : (fun p : Bool × (Fin d → Bool) ↦ qf (flipSignCube d p)) =
      fun p ↦ qf (Prod.snd p) := by
    ext p; simp only [qf, dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rademacherIsotropicVec_flipSignCube]
    have hmul : (∑ j : Fin d, D i j * rademacherIsotropicVec d (flipSignCube d p) j) =
        (if p.1 then (1 : ℝ) else -1) * ∑ j : Fin d, D i j * rademacherIsotropicVec d p.2 j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rademacherIsotropicVec_flipSignCube]; ring
    rw [hmul]; cases p.1 <;> simp
  rw [hpt, hsnd.variance_fun_comp (f := qf) (Measurable.of_discrete (f := qf)).aemeasurable]
  exact variance_rademacherIsotropicVec_quadraticForm d D

private def pairSwapEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun | ⟨a, _⟩ => ⟨if a % 2 = 0 then a + 1 else a - 1, by split_ifs <;> omega⟩
  invFun | ⟨a, _⟩ => ⟨if a % 2 = 0 then a + 1 else a - 1, by split_ifs <;> omega⟩
  left_inv | ⟨a, _⟩ => by ext; dsimp; split_ifs <;> omega
  right_inv | ⟨a, _⟩ => by ext; dsimp; split_ifs <;> omega

private lemma pairSwapEquiv_ne_self {m : ℕ} : ∀ α : Fin (2 * m), pairSwapEquiv m α ≠ α
  | ⟨a, _⟩, h => by
    have hv := congrArg Fin.val h; dsimp [pairSwapEquiv] at hv; split_ifs at hv <;> omega

private lemma rank_symmetricRankTwoSum_swap_le {α ι : Type*} [Fintype α] [Fintype ι]
    (σ : α ≃ α) (ξ : α → ℝ) (u : α → ι → ℝ) :
    (symmetricRankTwoSum ξ u (fun a ↦ u (σ a))).rank ≤ Fintype.card α := by
  let U : Matrix ι α ℝ := Matrix.of fun i a ↦ u a i
  let W : Matrix α ι ℝ := Matrix.of fun a j ↦ ξ (σ.symm a) * u (σ.symm a) j + ξ a * u (σ a) j
  have hprod : symmetricRankTwoSum ξ u (fun a ↦ u (σ a)) = U * W := by
    ext i j; rw [symmetricRankTwoSum_apply, Matrix.mul_apply]
    simp only [U, W, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ b : α, u b i * (ξ (σ.symm b) * u (σ.symm b) j)) =
        ∑ a : α, ξ a * (u (σ a) i * u a j) :=
      Fintype.sum_equiv σ.symm _ _ fun b ↦ by simp only [Equiv.apply_symm_apply]; ring
    have h2 : (∑ a : α, u a i * (ξ a * u (σ a) j)) = ∑ a : α, ξ a * (u a i * u (σ a) j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
  rw [hprod]; exact (Matrix.rank_mul_le_left U W).trans (Matrix.rank_le_card_width U)

private lemma variance_centered_pi_bilinear {m d : ℕ} (hd : d ≠ 0) (α β : Fin m)
    (D : Matrix (Fin d) (Fin d) ℝ) (hD : ‖D‖ = 1) :
    variance (fun ω : Fin m → Fin d → Bool ↦
        rademacherIsotropicVec d (ω α) ⬝ᵥ (D *ᵥ rademacherIsotropicVec d (ω β)))
      (Measure.pi fun _ : Fin m ↦ centeredRademacherMeasure d) ≤ 2 / (d : ℝ) := by
  let P := Measure.pi fun _ : Fin m ↦ centeredRademacherMeasure d
  let u (γ : Fin m) (ω : Fin m → Fin d → Bool) : Fin d → ℝ := rademacherIsotropicVec d (ω γ)
  have hu_indep : iIndepFun u P := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
    (fun _ ↦ rademacherIsotropicVec d) (fun _ ↦ .of_discrete)
  by_cases hαβ : α = β
  · subst hαβ; rw [variance_pi_eval (centeredRademacherMeasure d) α
      (fun x ↦ rademacherIsotropicVec d x ⬝ᵥ (D *ᵥ rademacherIsotropicVec d x))]
    have hb := variance_centeredRademacherMeasure_quadraticForm d D
    rwa [hD, one_pow, mul_one] at hb
  · refine (variance_le_expectation_sq .of_discrete).trans ?_
    have hexp (ω : Fin m → Fin d → Bool) : (u α ω ⬝ᵥ (D *ᵥ u β ω)) ^ 2 =
        ∑ i₁ : Fin d, ∑ i₂ : Fin d,
          (u α ω i₁ * u α ω i₂) * ((D *ᵥ u β ω) i₁ * (D *ᵥ u β ω) i₂) := by
      simp only [dotProduct, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    change ∫ ω, (u α ω ⬝ᵥ (D *ᵥ u β ω)) ^ 2 ∂P ≤ 2 / (d : ℝ)
    simp_rw [hexp]; rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    have hiso : secondMomentMatrix P (u α) = (d : ℝ)⁻¹ • 1 := by
      rw [secondMomentMatrix_pi_eval, secondMomentMatrix_centeredRademacherMeasure]
    have hrow (i₁ : Fin d) :
        ∫ ω, ∑ i₂ : Fin d, (u α ω i₁ * u α ω i₂) * ((D *ᵥ u β ω) i₁ * (D *ᵥ u β ω) i₂) ∂P =
          (d : ℝ)⁻¹ * ∫ ω, ((D *ᵥ u β ω) i₁) ^ 2 ∂P := by
      rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
      have hterm (i₂ : Fin d) :
          ∫ ω, (u α ω i₁ * u α ω i₂) * ((D *ᵥ u β ω) i₁ * (D *ᵥ u β ω) i₂) ∂P =
            secondMomentMatrix P (u α) i₁ i₂ * ∫ ω, (D *ᵥ u β ω) i₁ * (D *ᵥ u β ω) i₂ ∂P := by
        have hm1 : Measurable (fun v : Fin d → ℝ ↦ v i₁ * v i₂) := by fun_prop
        have hm2 : Measurable (fun v : Fin d → ℝ ↦ (D *ᵥ v) i₁ * (D *ᵥ v) i₂) := by
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        simpa [secondMomentMatrix_apply] using
          ((hu_indep.indepFun hαβ).comp hm1 hm2).integral_mul_eq_mul_integral
            .of_discrete .of_discrete
      simp_rw [hterm, hiso, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₁]
      · simp [sq]
      · intro i₂ _ hi₂; simp [Ne.symm hi₂]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    simp_rw [hrow, ← Finset.mul_sum, ← integral_finsetSum _ fun _ _ ↦ .of_finite]
    have hpt_le (ω : Fin m → Fin d → Bool) : ∑ i : Fin d, ((D *ᵥ u β ω) i) ^ 2 ≤ 1 := by
      rw [← norm_toLp_two_sq]
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (D.l2_opNorm_mulVec (WithLp.toLp 2 (u β ω)))
      rwa [mul_pow, hD, one_pow, one_mul, norm_toLp_rademacherIsotropicVec_sq hd (ω β)] at hsq
    have hint_le : ∫ ω, ∑ i : Fin d, ((D *ᵥ u β ω) i) ^ 2 ∂P ≤ 1 :=
      (integral_mono .of_finite (integrable_const 1) hpt_le).trans_eq (by simp [P])
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    calc (d : ℝ)⁻¹ * ∫ ω, ∑ i : Fin d, ((D *ᵥ u β ω) i) ^ 2 ∂P
        ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 / (d : ℝ) := by ring
      _ ≤ 2 / (d : ℝ) := by gcongr; norm_num

private lemma crossMomentMatrix_centered_pi_of_ne {m d : ℕ} {α β : Fin m} (hαβ : α ≠ β) :
    crossMomentMatrix (Measure.pi fun _ : Fin m ↦ centeredRademacherMeasure d)
      (fun ω ↦ rademacherIsotropicVec d (ω α)) (fun ω ↦ rademacherIsotropicVec d (ω β)) = 0 := by
  let P := Measure.pi fun _ : Fin m ↦ centeredRademacherMeasure d
  let u (γ : Fin m) (ω : Fin m → Fin d → Bool) : Fin d → ℝ := rademacherIsotropicVec d (ω γ)
  have hu_indep : iIndepFun u P := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
    (fun _ ↦ rademacherIsotropicVec d) (fun _ ↦ .of_discrete)
  ext i j; rw [crossMomentMatrix_apply, Matrix.zero_apply]
  have hind := (hu_indep.indepFun hαβ).comp
    (by fun_prop : Measurable fun v : Fin d → ℝ ↦ v i)
    (by fun_prop : Measurable fun v : Fin d → ℝ ↦ v j)
  have hmul := hind.integral_mul_eq_mul_integral .of_discrete .of_discrete
  change ∫ ω, u α ω i * u β ω j ∂P = (∫ ω, u α ω i ∂P) * ∫ ω, u β ω j ∂P at hmul
  rw [hmul, integral_pi_eval (centeredRademacherMeasure d) α
    (fun x ↦ rademacherIsotropicVec d x i), integral_centeredRademacherMeasure_vec d i, zero_mul]

/-- Pair-swap involution counterexample for symmetric rank-two random matrices: at dimension
`N_sw k = 4 * (k + 1)` and sample count `m_sw k = 2 * (k + 1)`, coupling `x_sw k α = u_sw k α` and
`y_sw k α = u_sw k (swapFin k α)` via a fixed-point-free involution satisfies separate mutual
independence, unit Euclidean norms, uniform bilinear-form variance `≤ 2 / N_sw k`, isotropic
second-moment matrices `(N_sw k)⁻¹ • 1`, and `crossMomentMatrix = 0`, yet every realization of
`symmetricRankTwoSum` has rank `≤ 2 * (k + 1)` and spectral mass at `{0}` at least `1 / 2`,
preventing weak convergence to `effectiveMediumMeasure 1`. -/
theorem exists_pair_swap_symmetricRankTwo_counterexample :
    let N_sw : ℕ → ℕ := fun k ↦ 4 * (k + 1)
    let m_sw : ℕ → ℕ := fun k ↦ 2 * (k + 1)
    let p_sw : ℕ → ℝ := fun _ ↦ 1
    let Ω_sw : ℕ → Type := fun k ↦ Fin (m_sw k) → (Fin (N_sw k) → Bool)
    let u_sw : ∀ k, Fin (m_sw k) → Ω_sw k → Fin (N_sw k) → ℝ :=
      fun k α ω ↦ rademacherIsotropicVec (N_sw k) (ω α)
    let ξ_sw : ∀ k, Fin (m_sw k) → Ω_sw k → ℝ := fun _ _ _ ↦ 1
    ∃ (P_sw : ∀ k, Measure (Ω_sw k)) (swapFin : ∀ k, Fin (m_sw k) ≃ Fin (m_sw k)),
      let x_sw : ∀ k, Fin (m_sw k) → Ω_sw k → Fin (N_sw k) → ℝ := u_sw
      let y_sw : ∀ k, Fin (m_sw k) → Ω_sw k → Fin (N_sw k) → ℝ := fun k α ↦ u_sw k (swapFin k α)
      (∀ k, IsProbabilityMeasure (P_sw k)) ∧
        (∀ k, (m_sw k : ℝ) / (N_sw k : ℝ) * p_sw k = 1 / 2) ∧
        (∀ k α, swapFin k α ≠ α ∧ swapFin k (swapFin k α) = α) ∧
        (∀ k, iIndepFun (x_sw k) (P_sw k) ∧ iIndepFun (y_sw k) (P_sw k)) ∧
        (∀ k α ω, ‖WithLp.toLp 2 (x_sw k α ω)‖ ^ 2 = 1 ∧ ‖WithLp.toLp 2 (y_sw k α ω)‖ ^ 2 = 1) ∧
        (∀ k (α β : Fin (m_sw k)) (D : Matrix (Fin (N_sw k)) (Fin (N_sw k)) ℝ), ‖D‖ = 1 →
          variance (fun ω ↦ u_sw k α ω ⬝ᵥ (D *ᵥ u_sw k β ω)) (P_sw k) ≤ 2 / (N_sw k : ℝ)) ∧
        (∀ k α, secondMomentMatrix (P_sw k) (x_sw k α) = (N_sw k : ℝ)⁻¹ • 1 ∧
          secondMomentMatrix (P_sw k) (y_sw k α) = (N_sw k : ℝ)⁻¹ • 1 ∧
          crossMomentMatrix (P_sw k) (x_sw k α) (y_sw k α) = 0) ∧
        (∀ k (ω : Ω_sw k),
          (symmetricRankTwoSum (fun α ↦ ξ_sw k α ω) (fun α ↦ x_sw k α ω)
            (fun α ↦ y_sw k α ω)).rank ≤ 2 * (k + 1) ∧
          1 / 2 ≤ ((symmetricRankTwoSum (fun α ↦ ξ_sw k α ω) (fun α ↦ x_sw k α ω)
            (fun α ↦ y_sw k α ω)).spectralMeasure
            (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ).real {0}) ∧
        (∀ ω : ∀ k, Ω_sw k, ¬ Tendsto (fun k ↦
          (symmetricRankTwoSum (fun α ↦ ξ_sw k α (ω k)) (fun α ↦ x_sw k α (ω k))
            (fun α ↦ y_sw k α (ω k))).spectralMeasure
            (isHermitian_symmetricRankTwoSum _ _ _))
          atTop (𝓝 ⟨effectiveMediumMeasure 1, inferInstance⟩)) := by
  dsimp only; refine ⟨fun k ↦ Measure.pi (fun _ ↦ centeredRademacherMeasure (4 * (k + 1))),
    fun k ↦ pairSwapEquiv (k + 1), ?_⟩; dsimp only
  have hu_indep (k : ℕ) :
      iIndepFun (fun (α : Fin (2 * (k + 1))) (ω : Fin (2 * (k + 1)) → Fin (4 * (k + 1)) → Bool) ↦
        rademacherIsotropicVec (4 * (k + 1)) (ω α))
        (Measure.pi fun _ ↦ centeredRademacherMeasure (4 * (k + 1))) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ rademacherIsotropicVec (4 * (k + 1))) (fun _ ↦ .of_discrete)
  let matA (k : ℕ) (ω : Fin (2 * (k + 1)) → Fin (4 * (k + 1)) → Bool) :=
    symmetricRankTwoSum (fun _ : Fin (2 * (k + 1)) ↦ (1 : ℝ))
      (fun α ↦ rademacherIsotropicVec (4 * (k + 1)) (ω α))
      (fun α ↦ rademacherIsotropicVec (4 * (k + 1)) (ω (pairSwapEquiv (k + 1) α)))
  have hspec (k : ℕ) (ω : Fin (2 * (k + 1)) → Fin (4 * (k + 1)) → Bool) :
      (matA k ω).rank ≤ 2 * (k + 1) ∧
      ENNReal.ofReal (1 / 2) ≤
        ((matA k ω).spectralMeasure
          (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ) {0} ∧
      1 / 2 ≤
        ((matA k ω).spectralMeasure
          (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ).real {0} := by
    have hrk : (matA k ω).rank ≤ 2 * (k + 1) := by
      simpa [matA] using rank_symmetricRankTwoSum_swap_le (pairSwapEquiv (k + 1))
        (fun _ : Fin (2 * (k + 1)) ↦ (1 : ℝ))
        (fun α ↦ rademacherIsotropicVec (4 * (k + 1)) (ω α))
    have h2rk : 2 * (matA k ω).rank ≤ Fintype.card (Fin (4 * (k + 1))) := by
      rw [Fintype.card_fin]; omega
    have hatom := spectralMeasure_singleton_zero_ge_half
      (isHermitian_symmetricRankTwoSum _ _ _) h2rk
    exact ⟨hrk, hatom.1, hatom.2⟩
  refine ⟨fun _ ↦ inferInstance, fun k ↦ ?_,
    fun k α ↦ ⟨pairSwapEquiv_ne_self α, (pairSwapEquiv (k + 1)).left_inv α⟩,
    fun k ↦ ⟨hu_indep k, (hu_indep k).precomp (pairSwapEquiv (k + 1)).injective⟩,
    fun k α ω ↦ ⟨norm_toLp_rademacherIsotropicVec_sq (by omega) (ω α),
      norm_toLp_rademacherIsotropicVec_sq (by omega) (ω (pairSwapEquiv (k + 1) α))⟩,
    fun k α β D hD ↦ variance_centered_pi_bilinear (by omega) α β D hD,
    fun k α ↦ ⟨by rw [secondMomentMatrix_pi_eval, secondMomentMatrix_centeredRademacherMeasure],
      by rw [secondMomentMatrix_pi_eval, secondMomentMatrix_centeredRademacherMeasure],
      crossMomentMatrix_centered_pi_of_ne (pairSwapEquiv_ne_self α).symm⟩,
    fun k ω ↦ ⟨(hspec k ω).1, (hspec k ω).2.2⟩,
    fun ω ↦ not_tendsto_probabilityMeasure_of_singleton_zero_ge_half
      (fun k ↦ (hspec k (ω k)).2.1) effectiveMediumMeasure_one_singleton_zero⟩
  have hne : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hne]; ring


end Papers.arxiv_2103_03204
