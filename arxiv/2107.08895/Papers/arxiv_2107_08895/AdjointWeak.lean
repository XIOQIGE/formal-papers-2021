module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08895.AdjointEq

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weight Differentiability and Weak-Form Directional Derivative `Q_{f,φ}` (Section 3.5, Part 2)

Pointwise/uniform MVT estimates for filtered SIMP weights `(F * φ)^p` and the directional
derivative `regWeakFormDerivPhi` (`Q_{f,φ}`) of the weak form with respect to the density field
`φ` (`responsive.tex`, Section 3.5).

## Main declarations

* `Papers.«arxiv-2107.08895».simpRespWeightDeriv`,
  `Papers.«arxiv-2107.08895».hasDerivAt_simpRespWeight_line`,
  `Papers.«arxiv-2107.08895».hasDerivWithinAt_simpRespWeight_line`,
  `Papers.«arxiv-2107.08895».simpRespWeight_uniform_taylor_bound`,
  `Papers.«arxiv-2107.08895».simpRespWeight_uniform_diff_bound`.
* `Papers.«arxiv-2107.08895».regWeakFormDerivPhi`,
  `Papers.«arxiv-2107.08895».regWeakForm_deriv_phi`,
  `Papers.«arxiv-2107.08895».regWeakFormDerivPhiDual`,
  `Papers.«arxiv-2107.08895».hasDerivWithinAt_regWeakForm_phi`.

## Source correspondence

* `responsive.tex`, Section 3.5 (`Q_{f,φ}` directional sensitivity).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. SIMP Weight Differentiability and Uniform MVT Estimates -/

section WeightDifferentiability

variable {d : ℕ} (D : ElasticDomain d)

/-- Directional derivative of the SIMP responsive weight `t ↦ (F * (φ + t dφ))(x)^p` at `t = 0`:
`p * (F * φ)(x)^(p - 1) * (F * dφ)(x)`. -/
def simpRespWeightDeriv (F : FilterKernel d) (p : ℝ) (φ dφ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p * (filterConv D F φ x) ^ (p - 1) * filterConv D F dφ x

theorem simpRespWeightDeriv_def (F : FilterKernel d) (p : ℝ) (φ dφ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    simpRespWeightDeriv D F p φ dφ x =
      p * (filterConv D F φ x) ^ (p - 1) * filterConv D F dφ x := by rfl

theorem continuous_simpRespWeightDeriv (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (φ dφ : DensityField D) : Continuous (simpRespWeightDeriv D F p φ dφ) :=
  (continuous_const.mul
    ((continuous_filterConv D F φ).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp))).mul
    (continuous_filterConv D F dφ)

theorem closure_bound_of_continuous {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Continuous w) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K := by
  let Kset : Set (EuclideanSpace ℝ (Fin d)) := closure (D.dom : Set (EuclideanSpace ℝ (Fin d)))
  have hK : IsCompact Kset := isCompact_of_isClosed_isBounded isClosed_closure
    ((isBoundedLipschitzDomain_iff.mp D.hLip).1.closure)
  obtain ⟨xmax, _, hxmax⟩ := hK.exists_isMaxOn (D.hconn.nonempty.mono subset_closure)
    hw.abs.continuousOn
  exact ⟨|w xmax|, abs_nonneg _, fun x hx ↦ hxmax hx⟩

private lemma ae_bound_of_closure_bound {w : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hK : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K) :
    ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K := by
  filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet] with x hx
  exact hK x (subset_closure hx)

private lemma hasDerivAt_filterConv_line (F : FilterKernel d) (φ dφ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ filterConv D F (φ + τ • dφ) x) (filterConv D F dφ x) t := by
  have heq : (fun τ : ℝ ↦ filterConv D F (φ + τ • dφ) x) =
      fun τ ↦ filterConv D F φ x + τ * filterConv D F dφ x := by
    ext τ; simp only [filterConv_add, filterConv_smul]
  rw [heq]
  simpa using ((hasDerivAt_id t).mul_const (filterConv D F dφ x)).const_add (filterConv D F φ x)

/-- Pointwise differentiability of `t ↦ (F * (φ + t dφ))(x)^p` at `t = 0` when `(F * φ)(x) > 0`.
-/
theorem hasDerivAt_simpRespWeight_line (F : FilterKernel d) (p : ℝ) (φ dφ : DensityField D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < filterConv D F φ x) :
    HasDerivAt (fun t : ℝ ↦ simpRespWeight D F p (φ + t • dφ) x)
      (simpRespWeightDeriv D F p φ dφ x) 0 := by
  have hline := hasDerivAt_filterConv_line D F φ dφ x 0
  have hne : filterConv D F (φ + (0 : ℝ) • dφ) x ≠ 0 := by
    simpa only [zero_smul, add_zero] using hx.ne'
  have hrp := hline.rpow_const (p := p) (Or.inl hne)
  have hfn : (fun t : ℝ ↦ simpRespWeight D F p (φ + t • dφ) x) =
      fun t ↦ (filterConv D F (φ + t • dφ) x) ^ p :=
    funext fun t ↦ simpRespWeight_def D F p (φ + t • dφ) x
  rw [hfn]
  convert hrp using 1
  rw [simpRespWeightDeriv_def, zero_smul, add_zero]
  ring

private lemma simpRespWeight_mvt_bound_Icc {p : ℝ} (hp : 1 < p) {M : ℝ}
    {r₀ d_val t η : ℝ} (hr₀ : r₀ ∈ Icc 0 M) (hrt : r₀ + t * d_val ∈ Icc 0 M)
    (hη : ∀ r ∈ Icc 0 M, |r - r₀| ≤ |t| * |d_val| →
      |p * r ^ (p - 1) - p * r₀ ^ (p - 1)| ≤ η) :
    |(r₀ + t * d_val) ^ p - r₀ ^ p - t * (p * r₀ ^ (p - 1) * d_val)| ≤ η * |d_val| * |t| := by
  let g : ℝ → ℝ := fun τ ↦ (r₀ + τ * d_val) ^ p - τ * (p * r₀ ^ (p - 1) * d_val)
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g
      ((p * (r₀ + τ * d_val) ^ (p - 1) - p * r₀ ^ (p - 1)) * d_val) τ := fun τ ↦ by
    have haff : HasDerivAt (fun s : ℝ ↦ r₀ + s * d_val) d_val τ := by
      simpa using ((hasDerivAt_id τ).mul_const d_val).const_add r₀
    have hlin : HasDerivAt (fun s : ℝ ↦ s * (p * r₀ ^ (p - 1) * d_val))
        (p * r₀ ^ (p - 1) * d_val) τ := by
      simpa using (hasDerivAt_id τ).mul_const (p * r₀ ^ (p - 1) * d_val)
    convert (haff.rpow_const (Or.inr hp.le)).sub hlin using 1; ring
  have hbound : ∀ τ ∈ segment ℝ 0 t,
      ‖(p * (r₀ + τ * d_val) ^ (p - 1) - p * r₀ ^ (p - 1)) * d_val‖ ≤ η * |d_val| := by
    intro τ hτ
    rw [segment_eq_image ℝ 0 t] at hτ
    rcases hτ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [smul_eq_mul, mul_zero, zero_add]
    have hmem : r₀ + (θ * t) * d_val ∈ Icc 0 M := by
      have hid : r₀ + (θ * t) * d_val = (1 - θ) * r₀ + θ * (r₀ + t * d_val) := by ring
      rw [hid]; exact convex_Icc 0 M hr₀ hrt (by linarith) hθ0 (by ring)
    have hdist : |(r₀ + (θ * t) * d_val) - r₀| ≤ |t| * |d_val| := by
      have hid : (r₀ + (θ * t) * d_val) - r₀ = θ * (t * d_val) := by ring
      rw [hid, abs_mul, abs_mul, abs_of_nonneg hθ0]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg t) (abs_nonneg d_val)) hθ1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hη _ hmem hdist) (abs_nonneg d_val)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ ↦ (hg_deriv τ).hasDerivWithinAt) hbound (convex_segment 0 t)
    (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
  simp only [g, zero_mul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  simpa only [sub_right_comm, mul_assoc] using hmvt

/-- Pointwise differentiability along `s` of `t ↦ (F * (φ + t dφ))(x)^p` at `t = 0` for `1 < p`
when `(F * φ)(x) ≥ 0` and `(F * (φ + t dφ))(x) ≥ 0` on `s`. -/
theorem hasDerivWithinAt_simpRespWeight_line (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (φ dφ : DensityField D) {x : EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hx : 0 ≤ filterConv D F φ x)
    (hxs : ∀ t ∈ s, 0 ≤ filterConv D F (φ + t • dφ) x) :
    HasDerivWithinAt (fun t : ℝ ↦ simpRespWeight D F p (φ + t • dφ) x)
      (simpRespWeightDeriv D F p φ dφ x) s 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := filterConv D F φ x + |filterConv D F dφ x| + 1
  have hM0 : filterConv D F φ x ∈ Icc 0 M :=
    ⟨hx, by dsimp only [M]; linarith [abs_nonneg (filterConv D F dφ x)]⟩
  have hcont_deriv : Continuous fun r : ℝ ↦ p * r ^ (p - 1) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le))
  have huc : UniformContinuousOn (fun r : ℝ ↦ p * r ^ (p - 1)) (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_deriv.continuousOn
  let D₀ : ℝ := |filterConv D F dφ x| + 1
  have hD₀_pos : 0 < D₀ := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / D₀) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (δ₀ / D₀), lt_min zero_lt_one (div_pos hδ₀_pos hD₀_pos), fun t ht_ball hts ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_ball
  have ht1 : |t| ≤ 1 := (ht_ball.trans_le (min_le_left _ _)).le
  have ht_d0 : |t| < δ₀ / D₀ := ht_ball.trans_le (min_le_right _ _)
  have hxt_mem : filterConv D F φ x + t * filterConv D F dφ x ∈ Icc 0 M := by
    refine ⟨by simpa only [filterConv_add, filterConv_smul] using hxs t hts, ?_⟩
    have hle : t * filterConv D F dφ x ≤ |filterConv D F dφ x| := by
      calc t * filterConv D F dφ x ≤ |t * filterConv D F dφ x| := le_abs_self _
        _ = |t| * |filterConv D F dφ x| := abs_mul _ _
        _ ≤ 1 * |filterConv D F dφ x| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
        _ = |filterConv D F dφ x| := one_mul _
    dsimp only [M]; linarith
  have hη : ∀ r ∈ Icc 0 M, |r - filterConv D F φ x| ≤ |t| * |filterConv D F dφ x| →
      |p * r ^ (p - 1) - p * (filterConv D F φ x) ^ (p - 1)| ≤ ε / D₀ := by
    intro r hr hdist
    have hlt : |t| * |filterConv D F dφ x| < δ₀ := by
      calc |t| * |filterConv D F dφ x| ≤ |t| * D₀ :=
            mul_le_mul_of_nonneg_left (by dsimp only [D₀]; linarith) (abs_nonneg t)
        _ < (δ₀ / D₀) * D₀ := mul_lt_mul_of_pos_right ht_d0 hD₀_pos
        _ = δ₀ := div_mul_cancel₀ δ₀ hD₀_pos.ne'
    exact (hδ₀ r hr (filterConv D F φ x) hM0
      (by simpa only [Real.dist_eq] using hdist.trans_lt hlt)).le
  have hmvt := simpRespWeight_mvt_bound_Icc hp hM0 hxt_mem hη
  have hle : (ε / D₀) * |filterConv D F dφ x| * |t| ≤ ε * |t| := by
    calc (ε / D₀) * |filterConv D F dφ x| * |t|
        ≤ (ε / D₀) * D₀ * |t| := by gcongr; dsimp only [D₀]; linarith
      _ = ε * |t| := by rw [div_mul_cancel₀ ε hD₀_pos.ne']
  simpa only [sub_zero, simpRespWeight_def, simpRespWeightDeriv_def, filterConv_add,
    filterConv_smul, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs] using hmvt.trans hle

/-- Uniform Taylor remainder estimate on `closure Ω` for `simpRespWeight` via uniform continuity
of `r ↦ p * r ^ (p - 1)` on `[0, M]`. -/
theorem simpRespWeight_uniform_taylor_bound (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    {M : ℝ} (hM : 0 ≤ M) (φ dφ : DensityField D)
    (hφ₀ : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      filterConv D F φ x ∈ Icc 0 M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ), |t| < δ →
      ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        filterConv D F (φ + t • dφ) x ∈ Icc 0 M →
        |simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x -
          t * simpRespWeightDeriv D F p φ dφ x| ≤ ε * |t| := by
  let _ := hM
  obtain ⟨M₁, _, hM₁⟩ := closure_bound_of_continuous D (continuous_filterConv D F dφ)
  let D₀ : ℝ := M₁ + 1
  have hD₀_pos : 0 < D₀ := by
    have : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ _ (subset_closure D.hconn.nonempty.some_mem))
    positivity
  have hD₀_bd : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |filterConv D F dφ x| ≤ D₀ := fun x hx ↦ (hM₁ x hx).trans (by dsimp only [D₀]; linarith)
  have hcont_deriv : Continuous fun r : ℝ ↦ p * r ^ (p - 1) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le))
  have huc : UniformContinuousOn (fun r : ℝ ↦ p * r ^ (p - 1)) (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_deriv.continuousOn
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / D₀) (by positivity)
  refine ⟨δ₀ / D₀, div_pos hδ₀_pos hD₀_pos, fun t ht x hx hxt ↦ ?_⟩
  have hdt_lt : |t| * |filterConv D F dφ x| < δ₀ := by
    calc |t| * |filterConv D F dφ x| ≤ |t| * D₀ :=
          mul_le_mul_of_nonneg_left (hD₀_bd x hx) (abs_nonneg t)
      _ < (δ₀ / D₀) * D₀ := mul_lt_mul_of_pos_right ht hD₀_pos
      _ = δ₀ := div_mul_cancel₀ δ₀ hD₀_pos.ne'
  have hη : ∀ r ∈ Icc 0 M, |r - filterConv D F φ x| ≤ |t| * |filterConv D F dφ x| →
      |p * r ^ (p - 1) - p * (filterConv D F φ x) ^ (p - 1)| ≤ ε / D₀ := fun r hr hdist ↦
    (hδ₀ r hr (filterConv D F φ x) (hφ₀ x hx)
      (by simpa only [Real.dist_eq] using hdist.trans_lt hdt_lt)).le
  have hmvt := simpRespWeight_mvt_bound_Icc hp (hφ₀ x hx)
    (by simpa only [filterConv_add, filterConv_smul] using hxt) hη
  have hle : (ε / D₀) * |filterConv D F dφ x| * |t| ≤ ε * |t| := by
    calc (ε / D₀) * |filterConv D F dφ x| * |t|
        ≤ (ε / D₀) * D₀ * |t| := by gcongr; exact hD₀_bd x hx
      _ = ε * |t| := by rw [div_mul_cancel₀ ε hD₀_pos.ne']
  simpa only [simpRespWeight_def, simpRespWeightDeriv_def, filterConv_add, filterConv_smul] using
    hmvt.trans hle

/-- Uniform continuity bound on `closure Ω` for `(F * (φ + t dφ))^p - (F * φ)^p` on `[0, M]`. -/
theorem simpRespWeight_uniform_diff_bound (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) (φ dφ : DensityField D)
    (hφ₀ : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      filterConv D F φ x ∈ Icc 0 M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ), |t| < δ →
      ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        filterConv D F (φ + t • dφ) x ∈ Icc 0 M →
        |simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x| ≤ ε := by
  let _ := hM
  obtain ⟨M₁, _, hM₁⟩ := closure_bound_of_continuous D (continuous_filterConv D F dφ)
  let D₀ : ℝ := M₁ + 1
  have hD₀_pos : 0 < D₀ := by
    have : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ _ (subset_closure D.hconn.nonempty.some_mem))
    positivity
  have hD₀_bd : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |filterConv D F dφ x| ≤ D₀ := fun x hx ↦ (hM₁ x hx).trans (by dsimp only [D₀]; linarith)
  have hcont : Continuous fun r : ℝ ↦ r ^ p := continuous_id.rpow_const fun _ ↦ Or.inr hp
  have huc : UniformContinuousOn (fun r : ℝ ↦ r ^ p) (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ₀ / D₀, div_pos hδ₀_pos hD₀_pos, fun t ht x hx hxt ↦ ?_⟩
  have hdist : dist (filterConv D F (φ + t • dφ) x) (filterConv D F φ x) < δ₀ := by
    rw [filterConv_add, filterConv_smul, Real.dist_eq, add_sub_cancel_left, abs_mul]
    calc |t| * |filterConv D F dφ x| ≤ |t| * D₀ :=
          mul_le_mul_of_nonneg_left (hD₀_bd x hx) (abs_nonneg t)
      _ < (δ₀ / D₀) * D₀ := mul_lt_mul_of_pos_right ht hD₀_pos
      _ = δ₀ := div_mul_cancel₀ δ₀ hD₀_pos.ne'
  rw [simpRespWeight_def, simpRespWeight_def, ← Real.dist_eq]
  exact (hδ₀ _ hxt _ (hφ₀ x hx) hdist).le

end WeightDifferentiability

/-! ### 2. Weak-Form Derivative `Q_{f,φ}` (`regWeakFormDerivPhi`) -/

section WeakFormDerivPhi

variable {d : ℕ} (D : ElasticDomain d)

/-- Directional derivative `Q_{f,φ}(φ, u, v, S)(dφ)` of the SIMP weak form in direction `dφ`. -/
def regWeakFormDerivPhi (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) : ℝ :=
  weightedHookePairing C_r.tensor (simpRespWeightDeriv D F p φ dφ)
      (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
    weightedHookePairing C_s.tensor (simpRespWeightDeriv D F p φ dφ)
      (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)

theorem regWeakFormDerivPhi_def (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) :
    regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ =
      weightedHookePairing C_r.tensor (simpRespWeightDeriv D F p φ dφ)
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor (simpRespWeightDeriv D F p φ dφ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) := by rfl

private lemma real_mul_sub_mul (w a b : ℝ) : w * a - w * b = w * (-b + a) := by ring

/-- Explicit integral formula for `Q_{f,φ}(φ, u, v, S)(dφ)`:
`∫_Ω p * (F*φ)^(p-1) * (F*dφ) * (-ℂ_s ε(u)·ε(v) + ℂ_r (ε(u) - ε*)·ε(v)) dx`. -/
theorem regWeakForm_deriv_phi (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) :
    regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ =
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        p * (filterConv D F φ x) ^ (p - 1) * filterConv D F dφ x *
          (-⟪Elasticity.applyMatrix C_s.tensor
                (L2TensorField.atPoint (TauCeti.PDE.sobolevSymmStrainL u) x),
              L2TensorField.atPoint (TauCeti.PDE.sobolevSymmStrainL v) x⟫_ℝ +
            ⟪Elasticity.applyMatrix C_r.tensor
                (L2TensorField.atPoint (TauCeti.PDE.sobolevSymmStrainL u - epsStar) x),
              L2TensorField.atPoint (TauCeti.PDE.sobolevSymmStrainL v) x⟫_ℝ) := by
  have hcont := continuous_simpRespWeightDeriv D F hp φ dφ
  obtain ⟨K, _, hK_cl⟩ := closure_bound_of_continuous D hcont
  have hK_bdd := ae_bound_of_closure_bound D hK_cl
  have hint_r := integrable_weightedHookeIntegrand C_r.tensor hcont.aestronglyMeasurable hK_bdd
    (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v)
  have hint_s := integrable_weightedHookeIntegrand C_s.tensor hcont.aestronglyMeasurable hK_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)
  rw [regWeakFormDerivPhi_def, weightedHookePairing_def, weightedHookePairing_def,
    ← integral_sub hint_r hint_s]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact real_mul_sub_mul (simpRespWeightDeriv D F p φ dφ x) _ _

/-- Bundled continuous linear functional `v ↦ Q_{f,φ}(φ, u, v, S)(dφ)` on `H¹(Ω; ℝ^d)`. -/
def regWeakFormDerivPhiDual (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (φ : DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) :
    StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
  have hcont := continuous_simpRespWeightDeriv D F hp φ dφ
  let K := (closure_bound_of_continuous D hcont).choose
  have hK_nn : 0 ≤ K := (closure_bound_of_continuous D hcont).choose_spec.1
  have hK_bdd := ae_bound_of_closure_bound D (closure_bound_of_continuous D hcont).choose_spec.2
  (weightedHookeBilin C_r hcont.aestronglyMeasurable hK_nn hK_bdd
        (TauCeti.PDE.sobolevSymmStrainL u - epsStar) -
      weightedHookeBilin C_s hcont.aestronglyMeasurable hK_nn hK_bdd
        (TauCeti.PDE.sobolevSymmStrainL u)).comp TauCeti.PDE.sobolevSymmStrainL

@[simp]
theorem regWeakFormDerivPhiDual_apply (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) :
    regWeakFormDerivPhiDual D F hp C_s C_r epsStar φ u dφ v =
      regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ := by
  dsimp only [regWeakFormDerivPhiDual]
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    weightedHookeBilin_apply, regWeakFormDerivPhi_def]

theorem weightedHookePairing_sub_weight (C : Elasticity.FourthOrderTensor (Fin d))
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (A B : L2TensorField D.dom) :
    weightedHookePairing C (fun x ↦ w₁ x - w₂ x) A B =
      weightedHookePairing C w₁ A B - weightedHookePairing C w₂ A B := by
  obtain ⟨K₁, _, hK₁⟩ := closure_bound_of_continuous D hw₁
  obtain ⟨K₂, _, hK₂⟩ := closure_bound_of_continuous D hw₂
  have h1 := integrable_weightedHookeIntegrand C hw₁.aestronglyMeasurable
    (ae_bound_of_closure_bound D hK₁) A B
  have h2 := integrable_weightedHookeIntegrand C hw₂.aestronglyMeasurable
    (ae_bound_of_closure_bound D hK₂) A B
  simp only [weightedHookePairing_def]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

private lemma weightedHookePairing_smul_weight (C : Elasticity.FourthOrderTensor (Fin d))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (A B : L2TensorField D.dom) :
    weightedHookePairing C (fun x ↦ t * w x) A B = t * weightedHookePairing C w A B := by
  simp only [weightedHookePairing_def, ← integral_const_mul, mul_assoc]

theorem weightedHookePairing_struct_diff (C : Elasticity.FourthOrderTensor (Fin d))
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (A B : L2TensorField D.dom) :
    weightedHookePairing C (fun x ↦ 1 - w₁ x) A B -
        weightedHookePairing C (fun x ↦ 1 - w₂ x) A B =
      -(weightedHookePairing C w₁ A B - weightedHookePairing C w₂ A B) := by
  have hc1 : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := continuous_const
  have h1 := weightedHookePairing_sub_weight D C hc1 hw₁ A B
  have h2 := weightedHookePairing_sub_weight D C hc1 hw₂ A B
  linarith only [h1, h2]

theorem weightedHookePairing_simpStruct_diff (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C : Elasticity.FourthOrderTensor (Fin d)) (φ₁ φ₂ : DensityField D)
    (A B : L2TensorField D.dom) :
    weightedHookePairing C (simpStructWeight D F p φ₁) A B -
        weightedHookePairing C (simpStructWeight D F p φ₂) A B =
      -(weightedHookePairing C (simpRespWeight D F p φ₁) A B -
        weightedHookePairing C (simpRespWeight D F p φ₂) A B) := by
  have hc1 : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := continuous_const
  have hd1 := weightedHookePairing_sub_weight D C hc1 (continuous_simpRespWeight D F hp φ₁) A B
  have hd2 := weightedHookePairing_sub_weight D C hc1 (continuous_simpRespWeight D F hp φ₂) A B
  have hs1 : weightedHookePairing C (simpStructWeight D F p φ₁) A B =
      weightedHookePairing C (fun x ↦ 1 - simpRespWeight D F p φ₁ x) A B :=
    congrArg (fun w ↦ weightedHookePairing C w A B)
      (funext fun x ↦ by rw [simpStructWeight_def, simpRespWeight_def])
  have hs2 : weightedHookePairing C (simpStructWeight D F p φ₂) A B =
      weightedHookePairing C (fun x ↦ 1 - simpRespWeight D F p φ₂ x) A B :=
    congrArg (fun w ↦ weightedHookePairing C w A B)
      (funext fun x ↦ by rw [simpStructWeight_def, simpRespWeight_def])
  linarith only [hd1, hd2, hs1, hs2]

theorem abs_twoPhase_pairing_sub_le (C_s C_r : HookeModulus d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    (A₁ A₂ : L2TensorField D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) :
    |weightedHookePairing C_r.tensor w A₁ (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor w A₂ (TauCeti.PDE.sobolevSymmStrainL v)| ≤
      K * (C_s.upperBound * ‖A₂‖ + C_r.upperBound * ‖A₁‖) *
        ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖v‖ := by
  have hbr := abs_weightedHookePairing_le C_r hw.aestronglyMeasurable hK hw_bdd A₁
    (TauCeti.PDE.sobolevSymmStrainL v)
  have hbs := abs_weightedHookePairing_le C_s hw.aestronglyMeasurable hK hw_bdd A₂
    (TauCeti.PDE.sobolevSymmStrainL v)
  have hsv := TauCeti.PDE.sobolevSymmStrainL.le_opNorm v
  have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
  have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
  calc _ ≤ |weightedHookePairing C_r.tensor w A₁ (TauCeti.PDE.sobolevSymmStrainL v)| +
          |weightedHookePairing C_s.tensor w A₂ (TauCeti.PDE.sobolevSymmStrainL v)| := abs_sub _ _
    _ ≤ K * C_r.upperBound * ‖A₁‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ +
          K * C_s.upperBound * ‖A₂‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ := add_le_add hbr hbs
    _ = K * (C_s.upperBound * ‖A₂‖ + C_r.upperBound * ‖A₁‖) *
          ‖TauCeti.PDE.sobolevSymmStrainL v‖ := by ring
    _ ≤ K * (C_s.upperBound * ‖A₂‖ + C_r.upperBound * ‖A₁‖) *
          (‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖v‖) := by gcongr
    _ = _ := by ring

private lemma real_taylor_weakform_id
    {remr drdiff drtd wrt wr0 dr0 rems dsdiff dstd wst ws0 ds0 swt sw0 tr qt wwt q0 ww0 qd t :
      ℝ}
    (hr1 : remr = drdiff - drtd) (hr2 : drdiff = wrt - wr0) (hr3 : drtd = t * dr0)
    (hs1 : rems = dsdiff - dstd) (hs2 : dsdiff = wst - ws0) (hs3 : dstd = t * ds0)
    (hsw : swt - sw0 = -(wst - ws0))
    (hqt : qt = wwt) (hwwt : wwt = swt + wrt - tr)
    (hq0 : q0 = ww0) (hww0 : ww0 = sw0 + wr0 - tr) (hqd : qd = dr0 - ds0) :
    qt - q0 - t * qd = remr - rems := by
  have hdiff : swt + wrt - tr - (sw0 + wr0 - tr) = (swt - sw0) + (wrt - wr0) := by ring
  rw [hr1, hr2, hr3, hs1, hs2, hs3, hqt, hwwt, hq0, hww0, hqd, hdiff, hsw]
  ring

theorem regWeakForm_taylor_diff_bound (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {M : ℝ} (hM : 0 ≤ M) {φ dφ : DensityField D}
    (hφ₀ : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      filterConv D F φ x ∈ Icc 0 M)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ), |t| < δ →
      (∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        filterConv D F (φ + t • dφ) x ∈ Icc 0 M) →
      ∀ v : TauCeti.PDE.SobolevH1Vec D.dom,
        |regWeakForm D F p C_s C_r epsStar f (φ + t • dφ) u v -
          regWeakForm D F p C_s C_r epsStar f φ u v -
          t * regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ| ≤
        ε * |t| * ‖v‖ := by
  let C_norm : ℝ :=
    (C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ +
      C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u - epsStar‖) *
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ + 1
  have hC_pos : 0 < C_norm := by
    have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
    have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
    positivity
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := simpRespWeight_uniform_taylor_bound D F hp hM φ dφ hφ₀
    (ε / C_norm) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht hxt v ↦ ?_⟩
  let rem : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x -
      t * simpRespWeightDeriv D F p φ dφ x
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hcont_t := continuous_simpRespWeight D F hp0 (φ + t • dφ)
  have hcont_0 := continuous_simpRespWeight D F hp0 φ
  have hcont_d := continuous_simpRespWeightDeriv D F hp.le φ dφ
  have hcont_td : Continuous (fun x ↦ t * simpRespWeightDeriv D F p φ dφ x) :=
    continuous_const.mul hcont_d
  have hrem_cont : Continuous rem := (hcont_t.sub hcont_0).sub hcont_td
  have hrem_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |rem x| ≤ (ε / C_norm) * |t| := by
    filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet] with x hx
    exact hδ t ht x (subset_closure hx) (hxt x (subset_closure hx))
  have hrem_fn : rem = fun x ↦
      (simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x) -
        t * simpRespWeightDeriv D F p φ dφ x := rfl
  have hr1 : weightedHookePairing C_r.tensor rem
        (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_r.tensor
          (fun x ↦ simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x)
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_r.tensor (fun x ↦ t * simpRespWeightDeriv D F p φ dφ x)
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [hrem_fn]
    exact weightedHookePairing_sub_weight D C_r.tensor (hcont_t.sub hcont_0) hcont_td _ _
  have hs1 : weightedHookePairing C_s.tensor rem
        (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_s.tensor
          (fun x ↦ simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor (fun x ↦ t * simpRespWeightDeriv D F p φ dφ x)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [hrem_fn]
    exact weightedHookePairing_sub_weight D C_s.tensor (hcont_t.sub hcont_0) hcont_td _ _
  have hsw := weightedHookePairing_simpStruct_diff D F hp0 C_s.tensor (φ + t • dφ) φ
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)
  have h_id : regWeakForm D F p C_s C_r epsStar f (φ + t • dφ) u v -
      regWeakForm D F p C_s C_r epsStar f φ u v -
      t * regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ =
      weightedHookePairing C_r.tensor rem
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor rem
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) :=
    real_taylor_weakform_id hr1
      (weightedHookePairing_sub_weight D C_r.tensor hcont_t hcont_0 _ _)
      (weightedHookePairing_smul_weight D C_r.tensor t (simpRespWeightDeriv D F p φ dφ) _ _)
      hs1
      (weightedHookePairing_sub_weight D C_s.tensor hcont_t hcont_0 _ _)
      (weightedHookePairing_smul_weight D C_s.tensor t (simpRespWeightDeriv D F p φ dφ) _ _)
      hsw
      (regWeakForm_def D F p C_s C_r epsStar f (φ + t • dφ) u v)
      (weightedWeakForm_def D C_s C_r (simpStructWeight D F p (φ + t • dφ))
        (simpRespWeight D F p (φ + t • dφ)) epsStar f u v)
      (regWeakForm_def D F p C_s C_r epsStar f φ u v)
      (weightedWeakForm_def D C_s C_r (simpStructWeight D F p φ)
        (simpRespWeight D F p φ) epsStar f u v)
      (regWeakFormDerivPhi_def D F p C_s C_r epsStar φ u v dφ)
  rw [h_id]
  have hbd := abs_twoPhase_pairing_sub_le D C_s C_r hrem_cont (by positivity) hrem_bdd
    (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL u) v
  have hlin : (C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ +
      C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u - epsStar‖) *
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ≤ C_norm := by
    dsimp only [C_norm]; linarith
  calc _ ≤ (ε / C_norm) * |t| *
          ((C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ +
            C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u - epsStar‖) *
            ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖) * ‖v‖ := by
        simpa only [mul_assoc] using hbd
    _ ≤ (ε / C_norm) * |t| * C_norm * ‖v‖ := by gcongr
    _ = ε * |t| * ‖v‖ := by
        rw [mul_assoc (ε / C_norm), mul_comm |t| C_norm, ← mul_assoc (ε / C_norm),
          div_mul_cancel₀ ε hC_pos.ne']

/-- Directional differentiability along `s` of `t ↦ Q_f(φ + t dφ, u, v, S)` at `t = 0`. -/
theorem hasDerivWithinAt_regWeakForm_phi (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {φ dφ : DensityField D} {s : Set ℝ} (hs0 : 0 ∈ s)
    (hφs : ∀ t ∈ s, ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ filterConv D F (φ + t • dφ) x)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    HasDerivWithinAt (fun t : ℝ ↦ regWeakForm D F p C_s C_r epsStar f (φ + t • dφ) u v)
      (regWeakFormDerivPhi D F p C_s C_r epsStar φ u v dφ) s 0 := by
  have hcl : ∀ t ∈ s, ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ filterConv D F (φ + t • dφ) x := fun t ht ↦
    (isClosed_Ici.preimage (continuous_filterConv D F (φ + t • dφ))).closure_subset_iff.mpr
      fun x hx ↦ hφs t ht x hx
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := closure_bound_of_continuous D (continuous_filterConv D F φ)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := closure_bound_of_continuous D (continuous_filterConv D F dφ)
  let M : ℝ := M₀ + M₁
  have hφ₀_Icc : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      filterConv D F φ x ∈ Icc 0 M := fun x hx ↦
    ⟨by simpa only [zero_smul, add_zero] using hcl 0 hs0 x hx,
      (le_abs_self _).trans ((hM₀ x hx).trans (by dsimp only [M]; linarith))⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := regWeakForm_taylor_diff_bound D F hp C_s C_r epsStar f
    (add_nonneg hM₀_nn hM₁_nn) hφ₀_Icc u (ε / (‖v‖ + 1)) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht_ball hts ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_ball
  have ht_δ : |t| < δ := ht_ball.trans_le (min_le_left _ _)
  have ht_1 : |t| ≤ 1 := (ht_ball.trans_le (min_le_right _ _)).le
  have hxt_Icc : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      filterConv D F (φ + t • dφ) x ∈ Icc 0 M := fun x hx ↦ by
    refine ⟨hcl t hts x hx, ?_⟩
    rw [filterConv_add, filterConv_smul]
    have h1 := (le_abs_self _).trans (hM₀ x hx)
    have h2 : t * filterConv D F dφ x ≤ M₁ := by
      calc t * filterConv D F dφ x ≤ |t * filterConv D F dφ x| := le_abs_self _
        _ = |t| * |filterConv D F dφ x| := abs_mul _ _
        _ ≤ 1 * M₁ := mul_le_mul ht_1 (hM₁ x hx) (abs_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    dsimp only [M]; linarith
  have hbd := hδ t ht_δ hxt_Icc v
  have hv_le : (ε / (‖v‖ + 1)) * |t| * ‖v‖ ≤ ε * |t| := by
    have hv_div : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc _ = (‖v‖ / (‖v‖ + 1)) * (ε * |t|) := by ring
      _ ≤ 1 * (ε * |t|) := mul_le_mul_of_nonneg_right hv_div (by positivity)
      _ = ε * |t| := one_mul _
  simpa only [sub_zero, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs] using hbd.trans hv_le

end WeakFormDerivPhi

end Papers.arxiv_2107_08895
