module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Random Orthogonal Basis Subspace Dimension Bounds

Formalization of Section 2.4.1 (Random Orthogonal Basis under ``) of
Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`arXiv:2102.12016`): uniform sphere coordinate-norm concentration via chi-squared
tails of independent standard Gaussians, invariance transfer to any random orthonormal-column
matrix with left-$O(n)$-invariant law, concrete instantiation on the compact orthogonal group Haar
probability space (`haarOrthogonalCols`), and the subspace dimension bound
`eq_orthogonal_Q_sketch_dimension`.

## Main declarations

* `measureReal_uniformSphereMeasure_sqrt_sum_sq_gt`, `orthogonalHaarProbMeasure_map_smul_sphere`
* `norm_toEuclideanLin_eq_of_isUnitaryCols`, `opNorm_toEuclideanCLM_le_one_of_isUnitaryCols`,
  `l2_opNorm_le_one_of_isUnitaryCols`
* `measureReal_transpose_toEuclideanLin_gt_of_orthInvariant`,
  `measureReal_transpose_toEuclideanLin_ge_of_orthInvariant`
* `haarOrthogonalCols`, `haarOrthogonalCols_def`, `haarOrthogonalCols_apply`,
  `isUnitaryCols_haarOrthogonalCols`, `l2_opNorm_haarOrthogonalCols_le_one`,
  `continuous_haarOrthogonalCols`, `measurable_haarOrthogonalCols`,
  `map_mul_haarOrthogonalCols_orthogonalHaarProbMeasure`,
  `normalized_haar_eq_orthogonalHaarProbMeasure`, `measureReal_haarOrthogonalCols_gt`,
  `measureReal_haarOrthogonalCols_ge`
* `eq_orthogonal_Q_sketch_dimension`, `eq_orthogonal_Q_sketch_dimension_aligned`,
  `haarOrthogonalCols_sketch_achieved`, `haarOrthogonalCols_strict_lt_zero_counterexample`,
  `orthogonal_Q_min_dimension`, `exists_orthogonal_Q_sketch_params_of_gt_sqrt_log`

## Source correspondence

* `dfbgn.tex` (`arXiv:2102.12016`), Section 2.4
  (``, lines 913–942), ``.

## Formalization Notes

In `dfbgn.tex` (`arXiv:2102.12016`, lines 924–936), the Random Orthogonal Basis theorem states the
strict inequality `‖Q_kᵀ v‖ > (p / n - θ √(p / n)) ‖v‖` (and `‖Q_kᵀ ∇ f(x_k)‖ > α_Q ‖∇ f(x_k)‖`)
with probability `> 1 - 3 exp (-p θ^2 / 64)` (resp. `> 1 - δ_S`) "for any fixed vector `v`".
When `v = 0`, the strict inequality reduces to `0 > 0` (probability `0`), falsifying both literal
strict bounds (`haarOrthogonalCols_strict_lt_zero_counterexample`). The strict `>` theorems require
`v ≠ 0`, whereas the non-strict `≤` alignment versions (`_ge` and `_aligned`, matching
`` / `IsWellAligned`) hold unconditionally for all
`v : EuclideanSpace ℝ (Fin n)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

/-! ### Common Continuity Helpers -/

private lemma continuous_toEuclideanLin_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin v := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun A B ↦ by simp [map_add]
      map_smul' := fun c A ↦ by simp [map_smul] }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma continuous_transpose_toEuclideanLin_apply {n p : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun M : Matrix (Fin n) (Fin p) ℝ ↦ Mᵀ.toEuclideanLin v :=
  (continuous_toEuclideanLin_apply v).comp continuous_id.matrix_transpose

/-! ### 1. Random Orthogonal Basis (Section 2.4.1) -/

section RandomOrthogonalBasis

private lemma measurableSet_sphere_sqrt_sum_sq_gt {p n : ℕ} (hpn : p ≤ n) (c : ℝ) :
    MeasurableSet
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        c < √(∑ i : Fin p, (u.val (Fin.castLE hpn i)) ^ 2)} := by
  have hcont : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      √(∑ i : Fin p, (u.val (Fin.castLE hpn i)) ^ 2) :=
    Continuous.sqrt (continuous_finsetSum Finset.univ fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (Fin.castLE hpn i)).comp
        continuous_subtype_val).pow 2)
  exact (isOpen_Ioi.preimage hcont).measurableSet

/-- Coordinate-block Euclidean norm concentration on the unit sphere: for `1 ≤ p ≤ n` and
`θ ∈ (0, 1)`, a uniform unit vector `u` on the sphere in `ℝ^n` satisfies
`√(∑_{i < p} u_i^2) > p / n - θ * √(p / n)` with probability strictly greater than
`1 - 3 * exp (-p * θ ^ 2 / 64)`. -/
theorem measureReal_uniformSphereMeasure_sqrt_sum_sq_gt {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) <
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (p : ℝ) / n - θ * √((p : ℝ) / n) <
            √(∑ i : Fin p, (u.val (Fin.castLE hpn i)) ^ 2)} := by
  have hn : 1 ≤ n := hp.trans hpn
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let toSph : (Fin n → ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun z ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z)
  have htoSph_meas : Measurable toSph :=
    (TauCeti.measurable_sphereDirection e).comp (WithLp.measurable_toLp 2 _)
  have hmap : μ.map toSph =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e,
      ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map (TauCeti.measurable_sphereDirection e) (WithLp.measurable_toLp 2 _)]
    rfl
  let thr : ℝ := (p : ℝ) / n - θ * √((p : ℝ) / n)
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {u | thr < √(∑ i : Fin p, (u.val (Fin.castLE hpn i)) ^ 2)}
  have hS_meas : MeasurableSet S := measurableSet_sphere_sqrt_sum_sq_gt hpn thr
  have hpre_meas : MeasurableSet (toSph ⁻¹' S) := hS_meas.preimage htoSph_meas
  let B₁ : Set (Fin n → ℝ) :=
    {z | (∑ i : Fin p, z (Fin.castLE hpn i) ^ 2) / (p : ℝ) ≤ 1 - θ / 2}
  let B₂ : Set (Fin n → ℝ) := {z | 1 + θ / 2 ≤ (∑ j : Fin n, z j ^ 2) / (n : ℝ)}
  have hsub : (toSph ⁻¹' S)ᶜ ⊆ B₁ ∪ B₂ := by
    intro z hz; by_contra hnot
    simp only [mem_union, not_or, B₁, B₂, mem_ofPred_eq, not_le] at hnot
    obtain ⟨hz₁, hz₂⟩ := hnot
    set X : ℝ := ∑ i : Fin p, z (Fin.castLE hpn i) ^ 2
    set Y : ℝ := ∑ j : Fin n, z j ^ 2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hX_gt : (1 - θ / 2) * p < X := (lt_div_iff₀ hp_pos).mp hz₁
    have hY_lt : Y < (1 + θ / 2) * n := (div_lt_iff₀ hn_pos).mp hz₂
    have hX_pos : 0 < X := lt_of_le_of_lt (mul_nonneg (by linarith) hp_pos.le) hX_gt
    have hXY : X ≤ Y := by
      have himg : X = ∑ j ∈ Finset.univ.image (Fin.castLE hpn), z j ^ 2 := by
        rw [Finset.sum_image]; intro a _ b _ hab; exact Fin.castLE_injective hpn hab
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hY_pos : 0 < Y := hX_pos.trans_le hXY
    have hnorm_sq : ‖WithLp.toLp 2 z‖ ^ 2 = Y := by simp [Y, EuclideanSpace.norm_sq_eq]
    have hz_ne : WithLp.toLp 2 z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; linarith
    have hdir : ∀ i : Fin p,
        (toSph z).val (Fin.castLE hpn i) = ‖WithLp.toLp 2 z‖⁻¹ * z (Fin.castLE hpn i) := by
      intro i; have hc := TauCeti.coe_sphereDirection_of_ne_zero e hz_ne
      change ((toSph z : EuclideanSpace ℝ (Fin n)) (Fin.castLE hpn i)) = _; rw [hc]; rfl
    have hsum_dir : ∑ i : Fin p, ((toSph z).val (Fin.castLE hpn i)) ^ 2 = X / Y := by
      simp_rw [hdir, mul_pow, ← Finset.mul_sum, inv_pow, hnorm_sq, div_eq_inv_mul]; rfl
    have hpoly : (1 + θ / 2) * (1 - θ) ^ 2 < 1 - θ / 2 := by
      have hdiff : (1 - θ / 2) - (1 + θ / 2) * (1 - θ) ^ 2 = θ * (1 - θ ^ 2 / 2) := by ring
      have h1 : 0 < 1 - θ ^ 2 / 2 := by nlinarith [sq_nonneg θ]
      linarith [mul_pos hθ0 h1]
    have hratio : ((p : ℝ) / n) * (1 - θ) ^ 2 < X / Y := by
      rw [lt_div_iff₀ hY_pos]
      calc
        ((p : ℝ) / n) * (1 - θ) ^ 2 * Y
            < ((p : ℝ) / n) * (1 - θ) ^ 2 * ((1 + θ / 2) * n) :=
              mul_lt_mul_of_pos_left hY_lt
                (mul_pos (div_pos hp_pos hn_pos) (sq_pos_of_pos (sub_pos.mpr hθ1)))
        _ = p * ((1 + θ / 2) * (1 - θ) ^ 2) := by field_simp [hn_pos.ne']
        _ < p * (1 - θ / 2) := mul_lt_mul_of_pos_left hpoly hp_pos
        _ < X := by linarith
    have hsqrt_lt : √((p : ℝ) / n) * (1 - θ) < √(X / Y) := by
      have hle : 0 ≤ √((p : ℝ) / n) * (1 - θ) :=
        mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hθ1.le)
      have hsq : (√((p : ℝ) / n) * (1 - θ)) ^ 2 = ((p : ℝ) / n) * (1 - θ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← Real.sqrt_sq hle, hsq]; exact Real.sqrt_lt_sqrt (by positivity) hratio
    have hpn_le_sqrt : (p : ℝ) / n ≤ √((p : ℝ) / n) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hle1 : (p : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hpn)
      nlinarith [div_nonneg hp_pos.le hn_pos.le]
    exact hz (by simp only [mem_preimage, S, mem_ofPred_eq, thr, hsum_dir]; linarith)
  have hindep_n : iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw_n : ∀ j : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z j) (gaussianReal 0 1) μ :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hB₁ : μ.real B₁ ≤ Real.exp (-(p : ℝ) * θ ^ 2 / 64) := by
    let Zp : Fin p → (Fin n → ℝ) → ℝ := fun i z ↦ z (Fin.castLE hpn i)
    have hind : iIndepFun Zp μ := hindep_n.precomp (Fin.castLE_injective hpn)
    have h := hind.measureReal_sum_sq_gaussian_div_le_le_exp_sq
      (fun i ↦ hlaw_n (Fin.castLE hpn i)) (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 < 1)
    simp only [Fintype.card_fin] at h; refine h.trans (Real.exp_le_exp.mpr ?_)
    have hnonneg : 0 ≤ (p : ℝ) * θ ^ 2 := by positivity
    linarith
  have hB₂ : μ.real B₂ ≤ Real.exp (-(p : ℝ) * θ ^ 2 / 64) := by
    have h := hindep_n.measureReal_sum_sq_gaussian_div_ge_le_exp hlaw_n (by linarith : 0 ≤ θ / 2)
    simp only [Fintype.card_fin] at h; refine h.trans (Real.exp_le_exp.mpr ?_)
    have hdiff : ((θ / 2) ^ 2 / 2 - (θ / 2) ^ 3 / 3) / 2 - θ ^ 2 / 64 =
        θ ^ 2 * (9 / 192 - θ / 48) := by ring
    have hpos : 0 ≤ θ ^ 2 * (9 / 192 - θ / 48) := mul_nonneg (sq_nonneg _) (by linarith)
    have h1 : θ ^ 2 / 64 ≤ ((θ / 2) ^ 2 / 2 - (θ / 2) ^ 3 / 3) / 2 := by linarith
    have h2 : (p : ℝ) * (θ ^ 2 / 64) ≤
        (n : ℝ) * (((θ / 2) ^ 2 / 2 - (θ / 2) ^ 3 / 3) / 2) :=
      mul_le_mul (Nat.cast_le.mpr hpn) h1 (by positivity) (Nat.cast_nonneg n)
    linarith
  have hcompl : μ.real (toSph ⁻¹' S)ᶜ < 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) := calc
    μ.real (toSph ⁻¹' S)ᶜ ≤ μ.real (B₁ ∪ B₂) := measureReal_mono hsub
    _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le B₁ B₂
    _ ≤ 2 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) := by linarith
    _ < 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) := by linarith [Real.exp_pos (-(p : ℝ) * θ ^ 2 / 64)]
  have hreal_eq : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real S =
      μ.real (toSph ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply htoSph_meas hS_meas]
  rw [hreal_eq]; rw [probReal_compl_eq_one_sub hpre_meas] at hcompl; linarith

/-- Pushing the normalized Haar probability measure on `O(n)` forward via its action on any fixed
unit vector `u₀` produces the uniform sphere probability measure. -/
theorem orthogonalHaarProbMeasure_map_smul_sphere {n : ℕ} (hn : 1 ≤ n)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (MeasureTheory.orthogonalHaarProbMeasure n).map
        (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
          MeasureTheory.orthToLinearIsometryEquiv U • u₀) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  let γ := MeasureTheory.orthogonalHaarProbMeasure n
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let act : Matrix.orthogonalGroup (Fin n) ℝ →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun U x ↦ MeasureTheory.orthToLinearIsometryEquiv U • x
  have hact_cont : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ act p.1 p.2) := by
    have hcont := (MeasureTheory.continuous_orthToLinearIsometryEquiv n).comp
      (continuous_fst : Continuous (Prod.fst : Matrix.orthogonalGroup (Fin n) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → _))
    have hclm := hcont.clm_apply (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk
      (hclm.congr fun p ↦ (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm) _
  have hact_left : Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ act U u₀ :=
    hact_cont.comp (continuous_id.prodMk continuous_const)
  have hact_right : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ act U x :=
    fun U ↦ hact_cont.comp (continuous_const.prodMk continuous_id)
  ext s hs
  rw [Measure.map_apply hact_left.measurable hs]
  let f : Matrix.orthogonalGroup (Fin n) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act p.1 p.2)
  have hf_meas : Measurable f := (measurable_const.indicator hs).comp hact_cont.measurable
  have hLHS : ∫⁻ U, ∫⁻ x, f (U, x) ∂σ ∂γ = σ s := by
    have hinner (U : Matrix.orthogonalGroup (Fin n) ℝ) : ∫⁻ x, f (U, x) ∂σ = σ s := by
      have hmap_U : σ.map (act U) = σ := by
        have hsub : act U = Subtype.map (MeasureTheory.orthToLinearIsometryEquiv U)
            (fun x hx ↦ by simpa only [mem_sphere_zero_iff_norm,
              LinearIsometryEquiv.norm_map] using hx) := by
          funext x; apply Subtype.ext; simp [act, LinearIsometryEquiv.coe_smul_unitSphere]
        rw [hsub]; exact (MeasureTheory.orthToLinearIsometryEquiv U).map_uniformSphereMeasure
      change ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act U x) ∂σ = σ s
      rw [← lintegral_map (measurable_const.indicator hs) (hact_right U).measurable, hmap_U,
        lintegral_indicator hs, setLIntegral_one]
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ x, ∫⁻ U, f (U, x) ∂γ ∂σ = γ ((fun U ↦ act U u₀) ⁻¹' s) := by
    have hinner (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        ∫⁻ U, f (U, x) ∂γ = γ ((fun U ↦ act U u₀) ⁻¹' s) := by
      obtain ⟨e, he⟩ := MulAction.exists_smul_eq
        (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) u₀ x
      obtain ⟨W, rfl⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n e
      have hact_eq (U : Matrix.orthogonalGroup (Fin n) ℝ) :
          act U (MeasureTheory.orthToLinearIsometryEquiv W • u₀) = act (U * W) u₀ := by
        apply Subtype.ext; simp [act, map_mul, LinearIsometryEquiv.coe_smul_unitSphere]
      simp_rw [f, ← he, hact_eq]
      rw [lintegral_mul_right_eq_self (fun U ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act U u₀)) W,
        show (fun U ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act U u₀)) =
          ((fun U ↦ act U u₀) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) from funext fun _ ↦ rfl,
        lintegral_indicator (hs.preimage hact_left.measurable), setLIntegral_one]
    simp_rw [hinner]; simp [σ]
  have hfub := (lintegral_prod (μ := γ) (ν := σ) f hf_meas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := σ) f hf_meas.aemeasurable)
  rw [hLHS, hRHS] at hfub
  exact hfub.symm

/-- Every matrix with orthonormal columns induces an isometric embedding `EuclideanSpace ℝ (Fin p) →
EuclideanSpace ℝ (Fin n)`. -/
theorem norm_toEuclideanLin_eq_of_isUnitaryCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsUnitaryCols) (x : EuclideanSpace ℝ (Fin p)) : ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (Q.toEuclideanLin x) =
        Q.toEuclideanLin x := by simp
    have h2 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by simp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [← h1]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin Q 1 x, Matrix.mul_one,
      Matrix.isUnitaryCols_iff.mp hQ, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every matrix with orthonormal columns has continuous linear map operator norm at most `1`. -/
theorem opNorm_toEuclideanCLM_le_one_of_isUnitaryCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsUnitaryCols) : ‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [LinearMap.coe_toContinuousLinearMap', one_mul] using
    (norm_toEuclideanLin_eq_of_isUnitaryCols hQ x).le

/-- Every matrix with orthonormal columns has Euclidean operator 2-norm at most `1`. -/
theorem l2_opNorm_le_one_of_isUnitaryCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsUnitaryCols) : ‖Q‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; exact opNorm_toEuclideanCLM_le_one_of_isUnitaryCols hQ

/-- Random orthogonal-basis alignment bound: if `Q : Ω → Matrix (Fin n) (Fin p) ℝ` (`1 ≤ p`) is
measurable, almost surely has orthonormal columns (`(Q ω).IsUnitaryCols`), and has
left-$O(n)$-invariant law, then for every `θ ∈ (0, 1)` and nonzero `v : EuclideanSpace ℝ (Fin n)`,
`P.real {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ < ‖(Q ω).transpose.toEuclideanLin v‖} >
1 - 3 * exp (-p * θ ^ 2 / 64)`. -/
theorem measureReal_transpose_toEuclideanLin_gt_of_orthInvariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hp : 1 ≤ p)
    {Q : Ω → Matrix (Fin n) (Fin p) ℝ} (hQ_meas : AEMeasurable Q P)
    (hQ_orth : ∀ᵐ ω ∂P, (Q ω).IsUnitaryCols)
    (hQ_inv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q ω) = P.map Q)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) <
      P.real {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ <
        ‖(Q ω).transpose.toEuclideanLin v‖} := by
  have hpn : p ≤ n := by
    obtain ⟨ω, hω⟩ := hQ_orth.exists; simpa [Fintype.card_fin] using hω.card_le
  have hn : 1 ≤ n := hp.trans hpn
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let Q' : Ω → Matrix (Fin n) (Fin p) ℝ := hQ_meas.mk Q
  have hQ'_meas : Measurable Q' := hQ_meas.measurable_mk
  have hQQ' : Q =ᵐ[P] Q' := hQ_meas.ae_eq_mk
  have hQ'_orth : ∀ᵐ ω ∂P, (Q' ω).IsUnitaryCols :=
    hQ_orth.mp (hQQ'.mono fun ω heq hω ↦ heq ▸ hω)
  have hQ'_inv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q' ω) = P.map Q' := fun U ↦ by
    have hae1 : (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q ω) =ᵐ[P]
        fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q' ω :=
      hQQ'.mono fun ω hω ↦ congrArg ((U : Matrix (Fin n) (Fin n) ℝ) * ·) hω
    rw [← Measure.map_congr hae1, hQ_inv U, Measure.map_congr hQQ']
  have hreal_eq :
      P.real {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ <
          ‖(Q ω).transpose.toEuclideanLin v‖} =
        P.real {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ <
          ‖(Q' ω).transpose.toEuclideanLin v‖} :=
    measureReal_congr (hQQ'.mono fun ω hω ↦ by simp [hω])
  rw [hreal_eq]
  let thr : ℝ := (p : ℝ) / n - θ * √((p : ℝ) / n)
  let E : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {M | thr * ‖v‖ < ‖M.transpose.toEuclideanLin v‖}
  have hE_meas : MeasurableSet E :=
    (isOpen_Ioi.preimage (continuous_transpose_toEuclideanLin_apply v).norm).measurableSet
  let γ := MeasureTheory.orthogonalHaarProbMeasure n
  let act : Matrix.orthogonalGroup (Fin n) ℝ × Ω → Matrix (Fin n) (Fin p) ℝ :=
    fun q ↦ ((q.1⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Q' q.2
  have hact_meas : Measurable act :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp
      (((continuous_subtype_val.comp continuous_inv).measurable.comp measurable_fst).prodMk
        (hQ'_meas.comp measurable_snd))
  let f : Matrix.orthogonalGroup (Fin n) ℝ × Ω → ℝ≥0∞ :=
    fun q ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act q)
  have hf_meas : Measurable f := (measurable_const.indicator hE_meas).comp hact_meas
  have hLHS : ∫⁻ U, ∫⁻ ω, f (U, ω) ∂P ∂γ = P (Q' ⁻¹' E) := by
    have hinner (U : Matrix.orthogonalGroup (Fin n) ℝ) : ∫⁻ ω, f (U, ω) ∂P = P (Q' ⁻¹' E) := by
      have hU_meas : Measurable fun ω ↦
          ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Q' ω :=
        (continuous_const.matrix_mul continuous_id).measurable.comp hQ'_meas
      change ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Q' ω) ∂P = _
      rw [← lintegral_map (measurable_const.indicator hE_meas) hU_meas, hQ'_inv U⁻¹,
        lintegral_indicator hE_meas, setLIntegral_one, Measure.map_apply hQ'_meas hE_meas]
    simp_rw [hinner]; simp [γ]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']⟩
  let S_sph : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {u | thr < √(∑ i : Fin p, (u.val (Fin.castLE hpn i)) ^ 2)}
  have hS_sph_meas : MeasurableSet S_sph := measurableSet_sphere_sqrt_sum_sq_gt hpn thr
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hRHS : ∫⁻ ω, ∫⁻ U, f (U, ω) ∂γ ∂P = σ S_sph := by
    have hae_inner : ∀ᵐ ω ∂P, ∫⁻ U, f (U, ω) ∂γ = σ S_sph := by
      filter_upwards [hQ'_orth] with ω hQ₀
      let Q₀ : Matrix (Fin n) (Fin p) ℝ := Q' ω
      have hQ₀_T : Q₀ᵀ * Q₀ᵀᴴ = 1 := by
        have h1 := Matrix.isUnitaryCols_iff.mp hQ₀
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 ⊢
        rw [Matrix.transpose_transpose]; exact h1
      obtain ⟨W, hW_orth, hW_sub⟩ :=
        Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Q₀ᵀ (Fin.castLE_injective hpn) hQ₀_T
      have hW_mem : W ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_orth
      let W' : Matrix.orthogonalGroup (Fin n) ℝ := ⟨W, hW_mem⟩
      have hQ₀_norm (x : EuclideanSpace ℝ (Fin n)) :
          ‖Q₀ᵀ.toEuclideanLin x‖ = √(∑ i : Fin p,
            ((MeasureTheory.orthToLinearIsometryEquiv W' x).ofLp (Fin.castLE hpn i)) ^ 2) := by
        have hcoord : ∀ i : Fin p, (Q₀ᵀ.toEuclideanLin x).ofLp i =
            (MeasureTheory.orthToLinearIsometryEquiv W' x).ofLp (Fin.castLE hpn i) := fun i ↦ by
          rw [MeasureTheory.orthToLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
          simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hc := congrFun (congrFun hW_sub i) j
          simp only [Matrix.submatrix_apply, id_eq] at hc; rw [← hc]
        simp_rw [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hcoord]
      have hv_eq : v = ‖v‖ • (u₀ : EuclideanSpace ℝ (Fin n)) := by
        simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      have hmem_iff (U : Matrix.orthogonalGroup (Fin n) ℝ) :
          act (U, ω) ∈ E ↔ MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀ ∈ S_sph := by
        have hU_inv_T :
            (((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))ᵀ =
              (U : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; simp [Matrix.UnitaryGroup.inv_val]
        have hT : (act (U, ω))ᵀ = Q₀ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) := by
          change (((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Q₀)ᵀ = _
          rw [Matrix.transpose_mul, hU_inv_T]
        have hmul_lin (x : EuclideanSpace ℝ (Fin n)) :
            (Q₀ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x =
              Q₀ᵀ.toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x) := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        have hlin : (U : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (u₀ : EuclideanSpace ℝ (Fin n)) =
            MeasureTheory.orthToLinearIsometryEquiv U (u₀ : EuclideanSpace ℝ (Fin n)) := by
          rw [MeasureTheory.orthToLinearIsometryEquiv_apply]; rfl
        have hnorm_U : ‖(act (U, ω))ᵀ.toEuclideanLin v‖ = ‖v‖ * √(∑ i : Fin p,
            ((MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀ :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).val (Fin.castLE hpn i)) ^ 2) := by
          conv_lhs => rw [hT, hmul_lin, hv_eq, map_smul, map_smul, norm_smul,
            Real.norm_of_nonneg hv_pos.le, hlin, hQ₀_norm]
          congr 1; refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
          simp [map_mul, LinearIsometryEquiv.coe_smul_unitSphere]
        simp only [E, S_sph, mem_ofPred_eq, hnorm_U]
        rw [mul_comm ‖v‖ _, mul_lt_mul_iff_left₀ hv_pos]
      have hmap_W : γ.map (fun U ↦ MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀) = σ := by
        have hmeas_act : Measurable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
            MeasureTheory.orthToLinearIsometryEquiv U • u₀) :=
          Continuous.measurable <| Continuous.subtype_mk
            (((MeasureTheory.continuous_orthToLinearIsometryEquiv n).clm_apply
              continuous_const).congr fun U ↦ (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm) _
        rw [show (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
            MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀) =
            (fun U ↦ MeasureTheory.orthToLinearIsometryEquiv U • u₀) ∘ (W' * ·) from rfl,
          ← Measure.map_map hmeas_act (measurable_const_mul W'), map_mul_left_eq_self,
          orthogonalHaarProbMeasure_map_smul_sphere hn u₀]
      have hind_eq : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ f (U, ω)) =
          ((fun U ↦ MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀) ⁻¹' S_sph).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext U; simp only [f, Set.indicator, mem_preimage]
        by_cases h : act (U, ω) ∈ E
        · rw [ite_eq_left h, ite_eq_left ((hmem_iff U).mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hmem_iff U).mpr h'))]
      have hmeas_WU : Measurable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
          MeasureTheory.orthToLinearIsometryEquiv (W' * U) • u₀) :=
        Continuous.measurable <| Continuous.subtype_mk
          ((((MeasureTheory.continuous_orthToLinearIsometryEquiv n).comp
            (continuous_const_mul W')).clm_apply continuous_const).congr fun U ↦
            (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm) _
      rw [hind_eq, lintegral_indicator (hS_sph_meas.preimage hmeas_WU), setLIntegral_one,
        ← Measure.map_apply hmeas_WU hS_sph_meas, hmap_W]
    rw [lintegral_congr_ae hae_inner]; simp
  have hfub := (lintegral_prod (μ := γ) (ν := P) f hf_meas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := P) f hf_meas.aemeasurable)
  rw [hLHS, hRHS] at hfub
  have hreal_P : P.real {ω | thr * ‖v‖ < ‖(Q' ω).transpose.toEuclideanLin v‖} =
      (P (Q' ⁻¹' E)).toReal := by rw [measureReal_def]; rfl
  have hreal_σ : σ.real S_sph = (σ S_sph).toReal := measureReal_def _ _
  rw [hreal_P, hfub, ← hreal_σ]
  exact measureReal_uniformSphereMeasure_sqrt_sum_sq_gt hp hpn hθ0 hθ1

/-- Unconditional non-strict random orthogonal-basis alignment bound (`∀ v`, including `v = 0`)
for left-$O(n)$-invariant orthonormal-column random matrices. -/
theorem measureReal_transpose_toEuclideanLin_ge_of_orthInvariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hp : 1 ≤ p)
    {Q : Ω → Matrix (Fin n) (Fin p) ℝ} (hQ_meas : AEMeasurable Q P)
    (hQ_orth : ∀ᵐ ω ∂P, (Q ω).IsUnitaryCols)
    (hQ_inv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q ω) = P.map Q)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (v : EuclideanSpace ℝ (Fin n)) :
    1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) <
      P.real {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ ≤
        ‖(Q ω).transpose.toEuclideanLin v‖} := by
  by_cases hv : v = 0
  · subst hv
    have huniv : {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(Q ω).transpose.toEuclideanLin 0‖} = Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ]
    have hexp : 0 < 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) := by positivity
    linarith
  · refine (measureReal_transpose_toEuclideanLin_gt_of_orthInvariant hp hQ_meas hQ_orth hQ_inv
      hθ0 hθ1 hv).trans_le (measureReal_mono fun ω hω ↦ ?_)
    exact (Set.mem_ofPred_eq.mp hω).le

/-- Selecting the first `p` columns of an orthogonal `n × n` matrix `U` (`p ≤ n`). -/
def haarOrthogonalCols {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hpn)

/-- Definitional unfolding of `haarOrthogonalCols`. -/
theorem haarOrthogonalCols_def {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    haarOrthogonalCols p hpn U =
      (U : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hpn) := rfl

/-- Entrywise evaluation of `haarOrthogonalCols`. -/
@[simp, grind =]
theorem haarOrthogonalCols_apply {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) (j : Fin p) :
    haarOrthogonalCols p hpn U i j = (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hpn j) := rfl

/-- Every matrix `haarOrthogonalCols p hpn U` has orthonormal columns. -/
theorem isUnitaryCols_haarOrthogonalCols {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarOrthogonalCols p hpn U).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]; ext i j
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have hcongr := congrFun (congrFun hUU (Fin.castLE hpn i)) (Fin.castLE hpn j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using hcongr

/-- Every matrix `haarOrthogonalCols p hpn U` has Euclidean operator 2-norm at most `1`. -/
theorem l2_opNorm_haarOrthogonalCols_le_one {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) : ‖haarOrthogonalCols p hpn U‖ ≤ 1 :=
  l2_opNorm_le_one_of_isUnitaryCols (isUnitaryCols_haarOrthogonalCols p hpn U)

/-- Continuity of `haarOrthogonalCols p hpn`. -/
@[continuity, fun_prop]
theorem continuous_haarOrthogonalCols {n : ℕ} (p : ℕ) (hpn : p ≤ n) :
    Continuous (haarOrthogonalCols (n := n) p hpn) :=
  continuous_subtype_val.matrix_submatrix id (Fin.castLE hpn)

/-- Measurability of `haarOrthogonalCols p hpn`. -/
@[fun_prop]
theorem measurable_haarOrthogonalCols {n : ℕ} (p : ℕ) (hpn : p ≤ n) :
    Measurable (haarOrthogonalCols (n := n) p hpn) :=
  (continuous_haarOrthogonalCols p hpn).measurable

/-- Left multiplication by an orthogonal matrix commutes with restricting to the first `p` columns
and preserves the law of `haarOrthogonalCols p hpn` under `orthogonalHaarProbMeasure n`. -/
theorem map_mul_haarOrthogonalCols_orthogonalHaarProbMeasure {n : ℕ} (p : ℕ) (hpn : p ≤ n)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (MeasureTheory.orthogonalHaarProbMeasure n).map
        (fun U ↦ (V : Matrix (Fin n) (Fin n) ℝ) * haarOrthogonalCols p hpn U) =
      (MeasureTheory.orthogonalHaarProbMeasure n).map (haarOrthogonalCols p hpn) := by
  have hcomp : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (V : Matrix (Fin n) (Fin n) ℝ) * haarOrthogonalCols p hpn U) =
      haarOrthogonalCols p hpn ∘ (V * ·) := by funext U; ext i j; simp [Matrix.mul_apply]
  rw [hcomp, ← Measure.map_map (measurable_haarOrthogonalCols p hpn) (measurable_const_mul V),
    map_mul_left_eq_self]

/-- Normalized `Measure.haar` on the compact group `O(n)` coincides with
`MeasureTheory.orthogonalHaarProbMeasure n`. -/
theorem normalized_haar_eq_orthogonalHaarProbMeasure (n : ℕ) :
    ((MeasureTheory.Measure.haar (G := Matrix.orthogonalGroup (Fin n) ℝ) Set.univ)⁻¹ •
      MeasureTheory.Measure.haar (G := Matrix.orthogonalGroup (Fin n) ℝ)) =
      MeasureTheory.orthogonalHaarProbMeasure n := by
  let h := MeasureTheory.Measure.haar (G := Matrix.orthogonalGroup (Fin n) ℝ)
  let μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ) := (h Set.univ)⁻¹ • h
  have hne0 : h Set.univ ≠ 0 := (isOpen_univ.measure_pos h ⟨1, mem_univ _⟩).ne'
  have _ : IsProbabilityMeasure μ :=
    ⟨by simp [μ, ENNReal.inv_mul_cancel hne0 (measure_ne_top h _)]⟩
  have _ : μ.IsMulLeftInvariant := ⟨fun g ↦ by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul g) hs]
    simp [μ, measure_preimage_mul]⟩
  exact MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant n μ

/-- Concrete Haar instantiation of the random orthogonal basis alignment bound on
`(Matrix.orthogonalGroup (Fin n) ℝ, MeasureTheory.orthogonalHaarProbMeasure n)` via
`haarOrthogonalCols p hpn`. -/
theorem measureReal_haarOrthogonalCols_gt {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) <
      (MeasureTheory.orthogonalHaarProbMeasure n).real
        {U : Matrix.orthogonalGroup (Fin n) ℝ |
          ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ <
            ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin v‖} :=
  measureReal_transpose_toEuclideanLin_gt_of_orthInvariant hp
    (measurable_haarOrthogonalCols p hpn).aemeasurable
    (ae_of_all _ (isUnitaryCols_haarOrthogonalCols p hpn))
    (map_mul_haarOrthogonalCols_orthogonalHaarProbMeasure p hpn) hθ0 hθ1 hv

/-- Unconditional (`∀ v`, including `v = 0`) concrete Haar random orthogonal basis bound. -/
theorem measureReal_haarOrthogonalCols_ge {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (v : EuclideanSpace ℝ (Fin n)) :
    1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) <
      (MeasureTheory.orthogonalHaarProbMeasure n).real
        {U : Matrix.orthogonalGroup (Fin n) ℝ |
          ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ ≤
            ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin v‖} :=
  measureReal_transpose_toEuclideanLin_ge_of_orthInvariant hp
    (measurable_haarOrthogonalCols p hpn).aemeasurable
    (ae_of_all _ (isUnitaryCols_haarOrthogonalCols p hpn))
    (map_mul_haarOrthogonalCols_orthogonalHaarProbMeasure p hpn) hθ0 hθ1 v

/-- Subspace dimension bound for a random orthogonal basis
(``):
for `0 < α_Q < 1`, `0 < δ_S < 1`, and a left-$O(n)$-invariant random orthonormal-column matrix
`Q : Ω → Matrix (Fin n) (Fin p) ℝ`, choosing `p ≥ α_Q * n + √(64 * log (3 / δ_S) * n)` guarantees
that for every nonzero `v`, `‖Qᵀ v‖ > α_Q * ‖v‖` with probability strictly greater than `1 - δ_S`,
and `‖Q‖ ≤ 1` (`Qmax = 1`) almost surely. -/
theorem eq_orthogonal_Q_sketch_dimension
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {Q : Ω → Matrix (Fin n) (Fin p) ℝ} (hQ_meas : AEMeasurable Q P)
    (hQ_orth : ∀ᵐ ω ∂P, (Q ω).IsUnitaryCols)
    (hQ_inv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q ω) = P.map Q)
    {α_Q δ_S : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hδ0 : 0 < δ_S) (hδ1 : δ_S < 1)
    (hp : α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    1 - δ_S < P.real {ω | α_Q * ‖v‖ < ‖(Q ω).transpose.toEuclideanLin v‖} ∧
      (∀ᵐ ω ∂P, ‖Q ω‖ ≤ 1) := by
  have hpn : p ≤ n := by
    obtain ⟨ω, hω⟩ := hQ_orth.exists; simpa [Fintype.card_fin] using hω.card_le
  have hn_pos_nat : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; exact hv (Subsingleton.elim _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hlog_pos : 0 < Real.log (3 / δ_S) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hp_pos_real : (0 : ℝ) < p := by
    have h1 : 0 < α_Q * n := mul_pos hα0 hn_pos
    have h2 : 0 ≤ √(64 * Real.log (3 / δ_S) * n) := Real.sqrt_nonneg _; linarith
  have hp_ge_one : 1 ≤ p := Nat.succ_le_of_lt (Nat.cast_pos.mp hp_pos_real)
  have hL_lt_n : 64 * Real.log (3 / δ_S) < n := by
    have hsqrt_lt : √(64 * Real.log (3 / δ_S) * n) < n := by
      have hp_le_n : (p : ℝ) ≤ n := Nat.cast_le.mpr hpn; linarith [mul_pos hα0 hn_pos]
    have hsq : 64 * Real.log (3 / δ_S) * n < n ^ 2 := by
      have h1 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    nlinarith
  have hL_lt_p : 64 * Real.log (3 / δ_S) < p := by
    have h1 : (64 * Real.log (3 / δ_S)) ^ 2 < 64 * Real.log (3 / δ_S) * n := by nlinarith
    have h64 : 64 * Real.log (3 / δ_S) = √((64 * Real.log (3 / δ_S)) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    have h2 : 64 * Real.log (3 / δ_S) < √(64 * Real.log (3 / δ_S) * n) := by
      conv_lhs => rw [h64]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    linarith [mul_pos hα0 hn_pos]
  let θ : ℝ := 8 * √(Real.log (3 / δ_S)) / √(p : ℝ)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one (Real.sqrt_pos.mpr hp_pos_real)]
    have hsq_eq : (8 * √(Real.log (3 / δ_S))) ^ 2 = 64 * Real.log (3 / δ_S) := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * √(Real.log (3 / δ_S))), hsq_eq]
    exact Real.sqrt_lt_sqrt (by positivity) hL_lt_p
  have hexp_eq : 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) = δ_S := by
    have hθ_sq : -(p : ℝ) * θ ^ 2 / 64 = -Real.log (3 / δ_S) := by
      dsimp only [θ]; rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hp_pos_real.le]
      field_simp [hp_pos_real.ne']; ring
    rw [hθ_sq, Real.exp_neg, Real.exp_log (by positivity), inv_div]; field_simp
  have hmargin : α_Q ≤ (p : ℝ) / n - θ * √((p : ℝ) / n) := by
    have hprod : θ * √((p : ℝ) / n) = √(64 * Real.log (3 / δ_S) * n) / n := by
      dsimp only [θ]
      rw [Real.sqrt_div (Nat.cast_nonneg p),
        show (64 : ℝ) * Real.log (3 / δ_S) * n = 8 ^ 2 * Real.log (3 / δ_S) * n by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsqrt_p_ne : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos_real).ne'
      have hsqrt_n_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc
        8 * √(Real.log (3 / δ_S)) / √(p : ℝ) * (√(p : ℝ) / √(n : ℝ))
            = 8 * √(Real.log (3 / δ_S)) / √(n : ℝ) := by field_simp [hsqrt_p_ne, hsqrt_n_ne]
        _ = (8 * √(Real.log (3 / δ_S)) * √(n : ℝ)) / (√(n : ℝ) * √(n : ℝ)) := by
              field_simp [hsqrt_n_ne]
        _ = (8 * √(Real.log (3 / δ_S)) * √(n : ℝ)) / n := by rw [Real.mul_self_sqrt hn_pos.le]
    rw [hprod, le_sub_iff_add_le, le_div_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
    exact hp
  have hsub :
      {ω | ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖v‖ < ‖(Q ω).transpose.toEuclideanLin v‖} ⊆
        {ω | α_Q * ‖v‖ < ‖(Q ω).transpose.toEuclideanLin v‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmargin (norm_nonneg v)) hω
  have hprob := measureReal_transpose_toEuclideanLin_gt_of_orthInvariant hp_ge_one hQ_meas
    hQ_orth hQ_inv hθ0 hθ1 hv
  rw [hexp_eq] at hprob
  exact ⟨lt_of_lt_of_le hprob (measureReal_mono hsub),
    hQ_orth.mono fun ω hω ↦ l2_opNorm_le_one_of_isUnitaryCols hω⟩

/-- Unconditional (`∀ v`, including `v = 0`) non-strict well-alignment version of
`eq_orthogonal_Q_sketch_dimension`, matching `` (`IsWellAligned`) and
`` (`‖Q‖ ≤ 1`). -/
theorem eq_orthogonal_Q_sketch_dimension_aligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {Q : Ω → Matrix (Fin n) (Fin p) ℝ} (hQ_meas : AEMeasurable Q P)
    (hQ_orth : ∀ᵐ ω ∂P, (Q ω).IsUnitaryCols)
    (hQ_inv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q ω) = P.map Q)
    {α_Q δ_S : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hδ0 : 0 < δ_S) (hδ1 : δ_S < 1)
    (hp : α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p) :
    (∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ_S < P.real {ω | α_Q * ‖v‖ ≤ ‖(Q ω).transpose.toEuclideanLin v‖}) ∧
      (∀ᵐ ω ∂P, ‖Q ω‖ ≤ 1) := by
  refine ⟨fun v ↦ ?_, hQ_orth.mono fun ω hω ↦ l2_opNorm_le_one_of_isUnitaryCols hω⟩
  by_cases hv : v = 0
  · subst hv
    have huniv : {ω | α_Q * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(Q ω).transpose.toEuclideanLin 0‖} = Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ]; linarith
  · refine (eq_orthogonal_Q_sketch_dimension hQ_meas hQ_orth hQ_inv hα0 hα1 hδ0 hδ1 hp
      hv).1.trans_le (measureReal_mono fun ω hω ↦ ?_)
    exact (Set.mem_ofPred_eq.mp hω).le

/-- Concrete Haar realization of `` for all `v : EuclideanSpace ℝ (Fin n)`. -/
theorem haarOrthogonalCols_sketch_achieved {n p : ℕ} (hpn : p ≤ n)
    {α_Q δ_S : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hδ0 : 0 < δ_S) (hδ1 : δ_S < 1)
    (hp : α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p) :
    (∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ_S < (MeasureTheory.orthogonalHaarProbMeasure n).real
        {U : Matrix.orthogonalGroup (Fin n) ℝ |
          α_Q * ‖v‖ ≤ ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin v‖}) ∧
      (∀ U : Matrix.orthogonalGroup (Fin n) ℝ, ‖haarOrthogonalCols p hpn U‖ ≤ 1) :=
  ⟨(eq_orthogonal_Q_sketch_dimension_aligned (measurable_haarOrthogonalCols p hpn).aemeasurable
      (ae_of_all _ (isUnitaryCols_haarOrthogonalCols p hpn))
      (map_mul_haarOrthogonalCols_orthogonalHaarProbMeasure p hpn) hα0 hα1 hδ0 hδ1 hp).1,
    l2_opNorm_haarOrthogonalCols_le_one p hpn⟩

/-- Counterexample at `v = 0` refuting the literal strict `>` inequalities in
`dfbgn.tex` lines 927 and 934 (`‖Q_kᵀ v‖ > c ‖v‖`) when `v = 0` is permitted. -/
theorem haarOrthogonalCols_strict_lt_zero_counterexample :
    ∃ (p n : ℕ) (hpn : p ≤ n) (θ αQ δS : ℝ),
      1 ≤ p ∧ 0 < θ ∧ θ < 1 ∧ 0 < αQ ∧ αQ < 1 ∧ 0 < δS ∧ δS < 1 ∧
      αQ * n + √(64 * Real.log (3 / δS) * n) ≤ p ∧
      let σ := MeasureTheory.orthogonalHaarProbMeasure n
      σ.real {U : Matrix.orthogonalGroup (Fin n) ℝ |
        ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ <
          ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin 0‖} <
        1 - 3 * Real.exp (-(p : ℝ) * θ ^ 2 / 64) ∧
      σ.real {U : Matrix.orthogonalGroup (Fin n) ℝ |
        αQ * ‖(0 : EuclideanSpace ℝ (Fin n))‖ <
          ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin 0‖} <
        1 - δS := by
  let p : ℕ := 512
  let n : ℕ := 1024
  have hpn : p ≤ n := by decide
  let θ : ℝ := 1 / 2
  let αQ : ℝ := 1 / 8
  let δS : ℝ := 3 * Real.exp (-2)
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hδS_lt1 : δS < 1 := by
    dsimp only [δS]
    rw [Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp2
    linarith
  have hlog : Real.log (3 / δS) = 2 := by
    have hdiv : 3 / δS = Real.exp 2 := by
      dsimp only [δS]; rw [Real.exp_neg]; field_simp
    rw [hdiv, Real.log_exp]
  have hdim : αQ * n + √(64 * Real.log (3 / δS) * n) ≤ p := by
    rw [hlog]
    have hsqrt : √(64 * 2 * (1024 : ℝ)) < 384 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 384)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    dsimp only [αQ, p, n]; norm_num at hsqrt ⊢; linarith
  have hexp_eq : -(p : ℝ) * θ ^ 2 / 64 = -2 := by dsimp [p, θ]; norm_num
  have hempty1 : {U : Matrix.orthogonalGroup (Fin n) ℝ |
      ((p : ℝ) / n - θ * √((p : ℝ) / n)) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ <
        ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin 0‖} = ∅ := by
    ext U; simp
  have hempty2 : {U : Matrix.orthogonalGroup (Fin n) ℝ |
      αQ * ‖(0 : EuclideanSpace ℝ (Fin n))‖ <
        ‖(haarOrthogonalCols p hpn U).transpose.toEuclideanLin 0‖} = ∅ := by
    ext U; simp
  refine ⟨p, n, hpn, θ, αQ, δS, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, hδS_lt1, hdim, ?_, ?_⟩
  · simp only [hempty1, measureReal_empty, hexp_eq]
    change 0 < 1 - δS; linarith
  · simp only [hempty2, measureReal_empty]; linarith

/-- Under `δ_S < 1 / (1 + C_4)` (`0 < C_4`) and `1 ≤ n`, the subspace dimension condition
`p ≥ α_Q * n + √(64 * log (3 / δ_S) * n)` implies `p > √(64 * log (3 + 3 * C_4) * n)`. -/
theorem orthogonal_Q_min_dimension {n p : ℕ} (hn : 1 ≤ n) {C_4 α_Q δ_S : ℝ}
    (hC4 : 0 < C_4) (hα0 : 0 < α_Q) (hδ0 : 0 < δ_S) (hδC : δ_S < 1 / (1 + C_4))
    (hp : α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p) :
    √(64 * Real.log (3 + 3 * C_4) * n) < p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hratio : 3 + 3 * C_4 < 3 / δ_S := by
    rw [lt_div_iff₀ hδ0]; have h1 : δ_S * (1 + C_4) < 1 := (lt_div_iff₀ (by linarith)).mp hδC
    linarith
  have hsqrt : √(64 * Real.log (3 + 3 * C_4) * n) < √(64 * Real.log (3 / δ_S) * n) := by
    refine Real.sqrt_lt_sqrt (mul_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith))) hn_pos.le) ?_
    nlinarith [Real.log_lt_log (by linarith) hratio]
  linarith [mul_pos hα0 hn_pos]

/-- Converse parameter existence for `\eqref{eq_orthogonal_Q_sketch_dimension}`: whenever
`1 ≤ p ≤ n` and `p > √(64 * log (3 + 3 * C_4) * n)` with `C_4 > 0`, there exist `α_Q ∈ (0, 1)`
and `δ_S ∈ (0, 1 / (1 + C_4))` satisfying `p ≥ α_Q * n + √(64 * log (3 / δ_S) * n)`. -/
theorem exists_orthogonal_Q_sketch_params_of_gt_sqrt_log {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n)
    {C_4 : ℝ} (hC4 : 0 < C_4) (hmin : √(64 * Real.log (3 + 3 * C_4) * n) < p) :
    ∃ α_Q δ_S : ℝ, 0 < α_Q ∧ α_Q < 1 ∧ 0 < δ_S ∧ δ_S < 1 / (1 + C_4) ∧ δ_S < 1 ∧
      α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hp1.trans hpn)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  let L₀ : ℝ := 64 * Real.log (3 + 3 * C_4) * n
  have hL₀_nonneg : 0 ≤ L₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hn_pos.le
  have hL₀_lt_p2 : L₀ < (p : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hmin (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hL₀_nonneg] at hsq
  let gap : ℝ := ((p : ℝ) ^ 2 - L₀) / (64 * n)
  have hgap_pos : 0 < gap := div_pos (sub_pos.mpr hL₀_lt_p2) (by positivity)
  let δ₀ : ℝ := 1 / (1 + C_4)
  have hδ₀_pos : 0 < δ₀ := div_pos zero_lt_one (by linarith)
  have hδ₀_lt_one : δ₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let δ_S : ℝ := δ₀ * Real.exp (-(gap / 2))
  have hδS_pos : 0 < δ_S := mul_pos hδ₀_pos (Real.exp_pos _)
  have hδS_lt_δ₀ : δ_S < δ₀ := by
    simpa [δ_S, mul_one] using
      mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith)) hδ₀_pos
  have hlog_eq : Real.log (3 / δ_S) = Real.log (3 + 3 * C_4) + gap / 2 := by
    have h3δ : 3 / δ_S = (3 + 3 * C_4) * Real.exp (gap / 2) := by
      dsimp only [δ_S, δ₀]; rw [Real.exp_neg]; field_simp
    rw [h3δ, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hL_lt_p2 : 64 * Real.log (3 / δ_S) * n < (p : ℝ) ^ 2 := by
    rw [hlog_eq]
    have hmul : 64 * (Real.log (3 + 3 * C_4) + gap / 2) * n = (L₀ + (p : ℝ) ^ 2) / 2 := by
      dsimp only [L₀, gap]; field_simp [hn_pos.ne']; ring
    rw [hmul]; linarith
  have hlog_nn : 0 ≤ Real.log (3 / δ_S) :=
    Real.log_nonneg ((one_le_div hδS_pos).mpr (by linarith [hδS_lt_δ₀.trans hδ₀_lt_one]))
  have hsqrt_lt_p : √(64 * Real.log (3 / δ_S) * n) < p := by
    rw [← Real.sqrt_sq hp_pos.le (x := (p : ℝ))]
    exact Real.sqrt_lt_sqrt (mul_nonneg (mul_nonneg (by norm_num) hlog_nn) hn_pos.le) hL_lt_p2
  let α_Q : ℝ := min (1 / 2) ((p - √(64 * Real.log (3 / δ_S) * n)) / n)
  have hbound : α_Q * n + √(64 * Real.log (3 / δ_S) * n) ≤ p := by
    have h2 : α_Q * n ≤ p - √(64 * Real.log (3 / δ_S) * n) :=
      (le_div_iff₀ hn_pos).mp (min_le_right _ _)
    linarith
  exact ⟨α_Q, δ_S, lt_min (by norm_num) (div_pos (sub_pos.mpr hsqrt_lt_p) hn_pos),
    (min_le_left _ _).trans_lt (by norm_num), hδS_pos, hδS_lt_δ₀,
    hδS_lt_δ₀.trans hδ₀_lt_one, hbound⟩

end RandomOrthogonalBasis

end Papers.arxiv_2102_12016
