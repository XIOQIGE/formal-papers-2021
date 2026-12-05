module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Riemannian Tangent-Bundle and Pointwise Derivative Norms

This file defines the pointwise and supremum Riemannian operator norms `\|Df(m)\|`, `\|Df\|_\infty`,
and `\|T_m \phi\|` from Section 2 (`RC21.tex:157-170`) of Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`), together with continuity
on compact and general manifolds.

## Main declarations

* `riemannianTangentNorm`, `pointwiseDerivNorm`, `supDerivNorm`, `pointwiseTangentMapNorm`.
* `continuous_pointwiseDerivNorm`, `continuous_pointwiseTangentMapNorm`.
* `supDerivNorm_add_le`, `supDerivNorm_smul`, `supDerivNorm_neg`,
  `riemannianTangentNorm_mfderiv_le_sup`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:157-170`): `riemannianTangentNorm`, `pointwiseDerivNorm`,
    `supDerivNorm`, `pointwiseTangentMapNorm`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff Manifold NNReal TauCeti.ManifoldWeakWhitney

section RiemannianNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞ω}

/-- The Riemannian norm `\sqrt{g_m(v, v)}` of a tangent vector `v \in T_m M`. -/
noncomputable def riemannianTangentNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v : TangentSpace I m) : ℝ :=
  √(g.inner m v v)

/-- Definitional equality for `riemannianTangentNorm`. -/
theorem riemannianTangentNorm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v : TangentSpace I m) :
    riemannianTangentNorm g m v = √(g.inner m v v) := rfl

/-- When `g` is installed as the `RiemannianBundle` instance, `riemannianTangentNorm g m v` agrees
with the fiber norm `‖v‖`. -/
theorem riemannianTangentNorm_eq_norm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v : TangentSpace I m) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    riemannianTangentNorm g m v = ‖v‖ := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [riemannianTangentNorm_def, norm_eq_sqrt_real_inner,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]

/-- Nonnegativity of `riemannianTangentNorm`. -/
theorem riemannianTangentNorm_nonneg
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v : TangentSpace I m) :
    0 ≤ riemannianTangentNorm g m v :=
  Real.sqrt_nonneg _

/-- `riemannianTangentNorm g m v = 0` iff `v = 0`. -/
@[simp]
theorem riemannianTangentNorm_eq_zero_iff
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v : TangentSpace I m) :
    riemannianTangentNorm g m v = 0 ↔ v = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [riemannianTangentNorm_eq_norm, norm_eq_zero]

/-- Homogeneity of `riemannianTangentNorm` under scalar multiplication. -/
theorem riemannianTangentNorm_smul
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (c : ℝ) (v : TangentSpace I m) :
    riemannianTangentNorm g m (c • v) = |c| * riemannianTangentNorm g m v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [riemannianTangentNorm_eq_norm, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `riemannianTangentNorm`. -/
theorem riemannianTangentNorm_add_le
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (m : M) (v w : TangentSpace I m) :
    riemannianTangentNorm g m (v + w) ≤
      riemannianTangentNorm g m v + riemannianTangentNorm g m w := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simpa only [riemannianTangentNorm_eq_norm] using norm_add_le v w

/-- Pointwise operator norm `\|Df(m)\|` of `mvfderiv I f m : T_m M \to F` with respect to the
Riemannian metric `g`. -/
noncomputable def pointwiseDerivNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) (m : M) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ‖mvfderiv I f m‖

/-- Definitional equality for `pointwiseDerivNorm`. -/
theorem pointwiseDerivNorm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) (m : M) :
    pointwiseDerivNorm g f m =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ‖mvfderiv I f m‖ := rfl

private theorem opNorm_eq_sSup_div {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V) :
    ‖L‖ = sSup ((fun u : U ↦ ‖L u‖ / ‖u‖) '' {u : U | u ≠ 0}) := by
  let S := (fun u : U ↦ ‖L u‖ / ‖u‖) '' {u : U | u ≠ 0}
  rcases subsingleton_or_nontrivial U with hsub | hnt
  · have hempty : {u : U | u ≠ 0} = ∅ := by
      ext u
      simp [Subsingleton.elim u 0]
    have hL0 : ‖L‖ = 0 := by
      refine le_antisymm (L.opNorm_le_bound le_rfl fun u ↦ ?_) (norm_nonneg L)
      simp [Subsingleton.elim u 0]
    simp [hempty, hL0]
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    have hSne : S.Nonempty := ⟨‖L u₀‖ / ‖u₀‖, u₀, hu₀, rfl⟩
    have hSbdd : BddAbove S := by
      refine ⟨‖L‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hu)).mpr (L.le_opNorm u)
    refine le_antisymm ?_ ?_
    · have hSnonneg : 0 ≤ sSup S :=
        le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (le_csSup hSbdd ⟨u₀, hu₀, rfl⟩)
      refine L.opNorm_le_bound hSnonneg fun u ↦ ?_
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (div_le_iff₀ (norm_pos_iff.mpr hu)).mp (le_csSup hSbdd ⟨u, hu, rfl⟩)
    · refine csSup_le hSne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hu)).mpr (L.le_opNorm u)

/-- Supremum formula for `pointwiseDerivNorm`:
`\|Df(m)\| = \sup_{v \ne 0} \|Df(m) v\| / \sqrt{g_m(v, v)}`. -/
theorem pointwiseDerivNorm_eq_sSup
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) (m : M) :
    pointwiseDerivNorm g f m =
      sSup ((fun v : TangentSpace I m ↦ ‖mvfderiv I f m v‖ / riemannianTangentNorm g m v) ''
        {v : TangentSpace I m | v ≠ 0}) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp_rw [pointwiseDerivNorm_def, riemannianTangentNorm_eq_norm]
  exact opNorm_eq_sSup_div (mvfderiv I f m)

/-- Operator norm bound `\|Df(m) v\| \le \|Df(m)\| \cdot \sqrt{g_m(v, v)}`. -/
theorem norm_mvfderiv_apply_le
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) (m : M) (v : TangentSpace I m) :
    ‖mvfderiv I f m v‖ ≤ pointwiseDerivNorm g f m * riemannianTangentNorm g m v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [pointwiseDerivNorm_def, riemannianTangentNorm_eq_norm]
  exact (mvfderiv I f m).le_opNorm v

/-- Nonnegativity of `pointwiseDerivNorm`. -/
theorem pointwiseDerivNorm_nonneg
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) (m : M) :
    0 ≤ pointwiseDerivNorm g f m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact norm_nonneg _

/-- Subadditivity of `pointwiseDerivNorm` for differentiable maps. -/
theorem pointwiseDerivNorm_add_le
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {f₁ f₂ : M → F} {m : M}
    (hf₁ : MDifferentiableAt I 𝓘(ℝ, F) f₁ m) (hf₂ : MDifferentiableAt I 𝓘(ℝ, F) f₂ m) :
    pointwiseDerivNorm g (f₁ + f₂) m ≤
      pointwiseDerivNorm g f₁ m + pointwiseDerivNorm g f₂ m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [pointwiseDerivNorm_def, mvfderiv_add hf₁ hf₂]
  exact norm_add_le _ _

/-- Scalar homogeneity of `pointwiseDerivNorm`. -/
theorem pointwiseDerivNorm_smul
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (f : M → F) (m : M) :
    pointwiseDerivNorm g (c • f) m = |c| * pointwiseDerivNorm g f m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [pointwiseDerivNorm_def, TauCeti.mvfderiv_const_smul_field, norm_smul,
    Real.norm_eq_abs]

private theorem norm_sandwich_tendsto_of_near_id {α : Type*} {l : Filter α}
    {A B₁ B₂ : α → ℝ} {a₀ : ℝ}
    (ha : Tendsto A l (𝓝 a₀)) (ha0 : 0 ≤ a₀) (hA_nonneg : ∀ y, 0 ≤ A y)
    (hB₁ : ∀ ρ : ℝ, 1 < ρ → ∀ᶠ y in l, B₁ y < ρ)
    (hB₂ : ∀ ρ : ℝ, 1 < ρ → ∀ᶠ y in l, B₂ y < ρ)
    {N : α → ℝ} (hN_nonneg : ∀ y, 0 ≤ N y)
    (hupper : ∀ᶠ y in l, N y ≤ A y * B₁ y)
    (hlower : ∀ᶠ y in l, A y ≤ N y * B₂ y) :
    Tendsto N l (𝓝 a₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (1 / 2) ((ε / 2) / (a₀ + 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε) (by linarith))
  let ρ : ℝ := 1 + δ
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hδ_mul : δ * (a₀ + 1) < ε / 2 := calc
    δ * (a₀ + 1) ≤ ((ε / 2) / (a₀ + 2)) * (a₀ + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    _ < ((ε / 2) / (a₀ + 2)) * (a₀ + 2) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos (half_pos hε) (by linarith))
    _ = ε / 2 := div_mul_cancel₀ _ (by linarith)
  have hρ_up : (ρ - 1) * (a₀ + 1) < ε / 2 := by simpa [ρ] using hδ_mul
  have hρ_lo : (1 - ρ⁻¹) * (a₀ + 1) < ε / 2 := by
    have h1' : 1 - ρ⁻¹ = δ / (1 + δ) := by dsimp [ρ]; field_simp; ring
    rw [h1']
    calc (δ / (1 + δ)) * (a₀ + 1)
        ≤ δ * (a₀ + 1) := mul_le_mul_of_nonneg_right (div_le_self hδ0.le (by linarith))
            (by linarith)
      _ < ε / 2 := hδ_mul
  let η : ℝ := min (1 / 2) (ε / (2 * ρ))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have ha_near : ∀ᶠ y in l, dist (A y) a₀ < η := (Metric.tendsto_nhds.mp ha) η hη0
  filter_upwards [ha_near, hB₁ ρ hρ1, hB₂ ρ hρ1, hupper, hlower] with y hy h1y h2y hup hlo
  rw [Real.dist_eq] at hy ⊢
  have hη_le : η ≤ ε / (2 * ρ) := min_le_right _ _
  have hη_mul : η * ρ ≤ ε / 2 := by
    calc η * ρ ≤ (ε / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right hη_le hρ0.le
      _ = ε / 2 := by field_simp
  have hη_half : η < ε / 2 := by
    calc η ≤ ε / (2 * ρ) := hη_le
      _ < ε / (2 * 1) := div_lt_div_of_pos_left hε (by norm_num) (by linarith)
      _ = ε / 2 := by ring
  have hN_up : N y - a₀ < ε := by
    have h1 : N y ≤ A y * ρ := hup.trans (mul_le_mul_of_nonneg_left h1y.le (hA_nonneg y))
    have h2 : A y - a₀ < η := lt_of_le_of_lt (le_abs_self _) hy
    calc N y - a₀ ≤ A y * ρ - a₀ := by linarith
      _ = (A y - a₀) * ρ + (ρ - 1) * a₀ := by ring
      _ ≤ η * ρ + (ρ - 1) * (a₀ + 1) := by
          gcongr
          linarith
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hη_mul hρ_up
      _ = ε := add_halves ε
  have hN_lo : a₀ - N y < ε := by
    have h2 : a₀ - A y < η := lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hy
    by_cases hB2_le : B₂ y ≤ 0
    · have hAy0 : A y ≤ 0 := hlo.trans (mul_nonpos_of_nonneg_of_nonpos (hN_nonneg y) hB2_le)
      have hAy_eq : A y = 0 := le_antisymm hAy0 (hA_nonneg y)
      linarith [hN_nonneg y]
    · have hB2_pos : 0 < B₂ y := lt_of_not_ge hB2_le
      have h1 : A y ≤ N y * ρ := hlo.trans (mul_le_mul_of_nonneg_left h2y.le (hN_nonneg y))
      have hinv_le : A y * ρ⁻¹ ≤ N y := by
        calc A y * ρ⁻¹ = A y / ρ := (div_eq_mul_inv _ _).symm
          _ ≤ N y := (div_le_iff₀ hρ0).mpr h1
      have hinv1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1.le
      calc a₀ - N y ≤ a₀ - A y * ρ⁻¹ := by linarith
        _ = (a₀ - A y) * ρ⁻¹ + (1 - ρ⁻¹) * a₀ := by ring
        _ ≤ η * 1 + (1 - ρ⁻¹) * (a₀ + 1) := by
            have ha1 : (a₀ - A y) * ρ⁻¹ ≤ η * 1 := by
              by_cases hsign : 0 ≤ a₀ - A y
              · exact mul_le_mul h2.le hinv1 (by positivity) hη0.le
              · have hneg : a₀ - A y ≤ 0 := le_of_not_ge hsign
                exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
            have ha2 : (1 - ρ⁻¹) * a₀ ≤ (1 - ρ⁻¹) * (a₀ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            linarith
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa only [mul_one] using hη_half) hρ_lo
        _ = ε := add_halves ε
  exact abs_lt.mpr ⟨by linarith, hN_up⟩

private theorem fderivWithin_extChartAt_target_eq_range {f : M → F} {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target (extChartAt I x y) =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x y) := by
  have hz : extChartAt I x y ∈ (extChartAt I x).target := (extChartAt I x).map_source hy
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x y) := by
    refine MDifferentiableAt.comp_mdifferentiableWithinAt _ ?_
      (mdifferentiableWithinAt_extChartAt_symm hz)
    rwa [(extChartAt I x).left_inv hy]
  have hd : HasFDerivWithinAt (f ∘ (extChartAt I x).symm)
      (fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x y))
      (range I) (extChartAt I x y) :=
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hmd).hasFDerivWithinAt
  exact (hd.mono (extChartAt_target_subset_range x)).fderivWithin
    (uniqueDiffOn_extChartAt_target x _ hz)

/-- Coordinate Fréchet derivative along `extChartAt` expressed via `mvfderiv` and chart
trivialization `symmL`. -/
theorem fderivWithin_comp_extChartAt_symm_apply_eq {f : M → F} {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) (u : E) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target (extChartAt I x y) u =
      mvfderiv I f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y u) := by
  rw [fderivWithin_extChartAt_target_eq_range hy hf, TauCeti.fderivWithin_comp_extChartAt_symm x hy]
  have hy' : y ∈ (chartAt H x).source := by simpa only [extChartAt_source] using hy
  have hcoord : tangentCoordChange I x y y u =
      (trivializationAt E (TangentSpace I) x).symmL ℝ y u := by
    rw [← TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hy' (mem_chart_source H y) u,
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  rw [ContinuousLinearMap.comp_apply, hcoord, mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- Manifold derivative `mvfderiv` expressed via `fderivWithin` in `extChartAt` and chart
trivialization `continuousLinearMapAt`. -/
theorem mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm {f : M → F} {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hf : MDifferentiableAt I 𝓘(ℝ, F) f y)
    (v : TangentSpace I y) :
    mvfderiv I f y v =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target (extChartAt I x y)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v) := by
  have hy' : y ∈ (chartAt H x).source := by simpa only [extChartAt_source] using hy
  rw [fderivWithin_comp_extChartAt_symm_apply_eq hy hf]
  congr 1
  exact ((trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt
    (by simpa [TangentBundle.trivializationAt_baseSet] using hy') v).symm

/-- For `f ∈ C^1(M, F)`, the pointwise Riemannian derivative norm `m ↦ ‖Df(m)‖` is continuous. -/
theorem continuous_pointwiseDerivNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    Continuous (pointwiseDerivNorm g f) := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r)
  rw [continuous_iff_continuousAt]
  intro x
  let D : (extChartAt I x).target → (E →L[ℝ] F) := fun z ↦
    continuousMultilinearCurryFin1 ℝ E F (ContMDiffMap.chartIteratedFDeriv f x 1 le_rfl z)
  have hD_cont : Continuous D :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp
      (ContMDiffMap.chartIteratedFDeriv f x 1 le_rfl).continuous
  have hD_eq : ∀ z : (extChartAt I x).target,
      D z = fderivWithin ℝ ((f : M → F) ∘ (extChartAt I x).symm) (extChartAt I x).target z := by
    intro z
    ext u
    have hc : ContMDiffMap.chartIteratedFDeriv f x 1 le_rfl z =
        iteratedFDerivWithin ℝ 1 ((f : M → F) ∘ (extChartAt I x).symm)
          (extChartAt I x).target z := by
      have h1 := ContMDiffMap.chartIteratedFDeriv_self_target_apply f x 1 le_rfl z
      exact h1
    change (continuousMultilinearCurryFin1 ℝ E F
      (ContMDiffMap.chartIteratedFDeriv f x 1 le_rfl z)) u = _
    rw [hc, continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply (uniqueDiffOn_extChartAt_target x _ z.2)]
    rfl
  let t := trivializationAt E (TangentSpace I) x
  let A_op : M → (TangentSpace I x →L[ℝ] F) := fun y ↦
    if hy : y ∈ (extChartAt I x).source then
      (D ⟨extChartAt I x y, (extChartAt I x).map_source hy⟩).comp (t.continuousLinearMapAt ℝ x)
    else 0
  have hA_on : ContinuousOn A_op (extChartAt I x).source := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun y : (extChartAt I x).source ↦
        (⟨extChartAt I x y, (extChartAt I x).map_source y.2⟩ : (extChartAt I x).target)) :=
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt x)) _
    have hsub : Continuous (fun y : (extChartAt I x).source ↦
        (D ⟨extChartAt I x y, (extChartAt I x).map_source y.2⟩).comp
          (t.continuousLinearMapAt ℝ x)) :=
      (hD_cont.comp hmap).clm_comp continuous_const
    exact hsub.congr fun y ↦ by
      dsimp only [Set.domRestrict_apply, A_op]
      split_ifs with h_mem
      · rfl
      · exact absurd y.2 h_mem
  have hA_cont : ContinuousAt A_op x := hA_on.continuousAt (extChartAt_source_mem_nhds x)
  have hAx : A_op x = mvfderiv I (f : M → F) x := by
    ext v
    dsimp only [A_op]
    split_ifs with h_mem
    · rw [ContinuousLinearMap.comp_apply, hD_eq]
      exact (mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm (mem_extChartAt_source x)
        (f.contMDiff.mdifferentiable one_ne_zero x) v).symm
    · exact absurd (mem_extChartAt_source x) h_mem
  have hupper : ∀ᶠ y in 𝓝 x,
      pointwiseDerivNorm g f y ≤ ‖A_op y‖ * ‖t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y‖ := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    have hfy := f.contMDiff.mdifferentiable one_ne_zero y
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hmv : mvfderiv I (f : M → F) y v =
        A_op y ((t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y) v) := by
      dsimp only [A_op]
      split_ifs
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hD_eq,
        mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm hy hfy v]
      change (fderivWithin ℝ ((f : M → F) ∘ (extChartAt I x).symm) (extChartAt I x).target
          (extChartAt I x y)) (t.continuousLinearMapAt ℝ y v) = _
      rw [t.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x)]
    rw [hmv]
    calc ‖A_op y ((t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y) v)‖
        ≤ ‖A_op y‖ * ‖(t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y) v‖ := (A_op y).le_opNorm _
      _ ≤ ‖A_op y‖ * (‖t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y).le_opNorm v)
            (norm_nonneg _)
      _ = ‖A_op y‖ * ‖t.symmL ℝ x ∘L t.continuousLinearMapAt ℝ y‖ * ‖v‖ := by ring
  have hlower : ∀ᶠ y in 𝓝 x,
      ‖A_op y‖ ≤ pointwiseDerivNorm g f y * ‖t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x‖ := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    have hy' : y ∈ t.baseSet := by simpa [t, TangentBundle.trivializationAt_baseSet,
      extChartAt_source] using hy
    have hfy := f.contMDiff.mdifferentiable one_ne_zero y
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (pointwiseDerivNorm_nonneg g f y) (norm_nonneg _)) fun w ↦ ?_
    have hmv : A_op y w =
        mvfderiv I (f : M → F) y ((t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x) w) := by
      dsimp only [A_op]
      split_ifs
      rw [ContinuousLinearMap.comp_apply, hD_eq,
        mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm hy hfy]
      change _ = (fderivWithin ℝ ((f : M → F) ∘ (extChartAt I x).symm) (extChartAt I x).target
          (extChartAt I x y))
        (t.continuousLinearMapAt ℝ y (t.symmL ℝ y (t.continuousLinearMapAt ℝ x w)))
      rw [t.continuousLinearMapAt_symmL hy']
    rw [hmv]
    calc ‖mvfderiv I (f : M → F) y ((t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x) w)‖
        ≤ pointwiseDerivNorm g f y * ‖(t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x) w‖ :=
          (mvfderiv I (f : M → F) y).le_opNorm _
      _ ≤ pointwiseDerivNorm g f y * (‖t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x).le_opNorm w)
            (pointwiseDerivNorm_nonneg g f y)
      _ = pointwiseDerivNorm g f y * ‖t.symmL ℝ y ∘L t.continuousLinearMapAt ℝ x‖ * ‖w‖ := by ring
  have htend : Tendsto (pointwiseDerivNorm g f) (𝓝 x) (𝓝 ‖A_op x‖) :=
    norm_sandwich_tendsto_of_near_id hA_cont.norm (norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (fun ρ hρ ↦ eventually_norm_symmL_trivializationAt_self_comp_lt E (fun z ↦ TangentSpace I z)
        x hρ)
      (fun ρ hρ ↦ eventually_norm_symmL_trivializationAt_comp_self_lt E (fun z ↦ TangentSpace I z)
        x hρ)
      (pointwiseDerivNorm_nonneg g f) hupper hlower
  rwa [hAx] at htend

/-- The supremum Riemannian derivative norm `\|Df\|_\infty = \sup_{m \in M} \|Df(m)\|`. -/
noncomputable def supDerivNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) : ℝ :=
  sSup (Set.range fun m : M ↦ pointwiseDerivNorm g f m)

/-- Definitional equality for `supDerivNorm`. -/
theorem supDerivNorm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : M → F) :
    supDerivNorm g f = sSup (Set.range fun m : M ↦ pointwiseDerivNorm g f m) := rfl

private theorem bddAbove_range_pointwiseDerivNorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    BddAbove (Set.range fun m : M ↦ pointwiseDerivNorm g f m) :=
  (isCompact_range (continuous_pointwiseDerivNorm g f)).bddAbove

/-- Pointwise derivative norm bound `\|Df(m)\| \le \|Df\|_\infty` on compact manifolds. -/
theorem pointwiseDerivNorm_le_supDerivNorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) (m : M) :
    pointwiseDerivNorm g f m ≤ supDerivNorm g f :=
  le_csSup (bddAbove_range_pointwiseDerivNorm g f) ⟨m, rfl⟩

/-- Nonnegativity of `supDerivNorm` on compact manifolds. -/
theorem supDerivNorm_nonneg [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    0 ≤ supDerivNorm g f := by
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact (pointwiseDerivNorm_nonneg g f m).trans (pointwiseDerivNorm_le_supDerivNorm g f m)
  · rw [not_nonempty_iff] at hM
    simp [supDerivNorm, Set.range_eq_empty]

/-- Equivalence `\|Df\|_\infty \le C \iff \forall m, \|Df(m)\| \le C` for `C \ge 0` on compact
`M`. -/
theorem supDerivNorm_le_iff [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) {C : ℝ} (hC : 0 ≤ C) :
    supDerivNorm g f ≤ C ↔ ∀ m : M, pointwiseDerivNorm g f m ≤ C := by
  refine ⟨fun h m ↦ (pointwiseDerivNorm_le_supDerivNorm g f m).trans h, fun h ↦ ?_⟩
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact csSup_le ⟨_, m, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact h y)
  · rw [not_nonempty_iff] at hM
    simpa [supDerivNorm, Set.range_eq_empty] using hC

/-- `supDerivNorm` of the zero map is `0`. -/
@[simp]
theorem supDerivNorm_zero
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x)) :
    supDerivNorm g (0 : M → F) = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hpt : (fun m : M ↦ pointwiseDerivNorm g (0 : M → F) m) = fun _ ↦ 0 := by
    ext m
    simp [pointwiseDerivNorm_def]
  by_cases hM : Nonempty M
  · have _ : Nonempty M := hM
    rw [supDerivNorm_def, hpt, Set.range_const, csSup_singleton]
  · rw [not_nonempty_iff] at hM
    simp [supDerivNorm_def, Set.range_eq_empty]

/-- Triangle inequality for `supDerivNorm` on `C^1` maps over a compact manifold. -/
theorem supDerivNorm_add_le [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f₁ f₂ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    supDerivNorm g (f₁ + f₂ : M → F) ≤ supDerivNorm g f₁ + supDerivNorm g f₂ := by
  have hle : 0 ≤ supDerivNorm g f₁ + supDerivNorm g f₂ :=
    add_nonneg (supDerivNorm_nonneg g f₁) (supDerivNorm_nonneg g f₂)
  rw [show (f₁ + f₂ : M → F) = ((f₁ + f₂ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) from rfl,
    supDerivNorm_le_iff g (f₁ + f₂) hle]
  intro m
  refine (pointwiseDerivNorm_add_le g (f₁.contMDiff.mdifferentiable one_ne_zero m)
    (f₂.contMDiff.mdifferentiable one_ne_zero m)).trans ?_
  exact add_le_add (pointwiseDerivNorm_le_supDerivNorm g f₁ m)
    (pointwiseDerivNorm_le_supDerivNorm g f₂ m)

/-- Homogeneity of `supDerivNorm` under scalar multiplication on compact manifolds. -/
theorem supDerivNorm_smul [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    supDerivNorm g (c • (f : M → F)) = |c| * supDerivNorm g f := by
  by_cases hM : Nonempty M
  · refine le_antisymm ?_ ?_
    · rw [show c • (f : M → F) = ((c • f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) from rfl,
        supDerivNorm_le_iff g (c • f) (mul_nonneg (abs_nonneg c) (supDerivNorm_nonneg g f))]
      intro m
      rw [ContMDiffMap.coe_smul, pointwiseDerivNorm_smul]
      exact mul_le_mul_of_nonneg_left (pointwiseDerivNorm_le_supDerivNorm g f m) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← ContMDiffMap.coe_smul]
        refine (le_div_iff₀' hpos).mp ?_
        rw [supDerivNorm_le_iff g f (div_nonneg (supDerivNorm_nonneg g (c • f)) hpos.le)]
        intro m
        rw [le_div_iff₀' hpos, ← pointwiseDerivNorm_smul g c f m, ← ContMDiffMap.coe_smul]
        exact pointwiseDerivNorm_le_supDerivNorm g (c • f) m
  · rw [not_nonempty_iff] at hM
    simp [supDerivNorm_def, Set.range_eq_empty]

/-- Negation invariance of `supDerivNorm` on compact manifolds. -/
theorem supDerivNorm_neg [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    supDerivNorm g (-f : M → F) = supDerivNorm g f := by
  simpa using supDerivNorm_smul g (-1) f

/-- Global derivative operator bound `\|Df(m) v\| \le \|Df\|_\infty \cdot \sqrt{g_m(v, v)}`. -/
theorem riemannianTangentNorm_mfderiv_le_sup [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) (m : M) (v : TangentSpace I m) :
    ‖mvfderiv I (f : M → F) m v‖ ≤ supDerivNorm g f * riemannianTangentNorm g m v :=
  (norm_mvfderiv_apply_le g f m v).trans
    (mul_le_mul_of_nonneg_right (pointwiseDerivNorm_le_supDerivNorm g f m)
      (riemannianTangentNorm_nonneg g m v))

/-- Pointwise operator norm `\|T_m \phi\|` of `mfderiv I I \phi m : T_m M \to T_{\phi(m)} M`. -/
noncomputable def pointwiseTangentMapNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) (m : M) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ‖mfderiv I I φ m‖

/-- Definitional equality for `pointwiseTangentMapNorm`. -/
theorem pointwiseTangentMapNorm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) (m : M) :
    pointwiseTangentMapNorm g φ m =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ‖mfderiv I I φ m‖ := rfl

/-- Nonnegativity of `pointwiseTangentMapNorm`. -/
theorem pointwiseTangentMapNorm_nonneg
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) (m : M) :
    0 ≤ pointwiseTangentMapNorm g φ m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact norm_nonneg _

/-- Supremum formula for `pointwiseTangentMapNorm`. -/
theorem pointwiseTangentMapNorm_eq_sSup
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) (m : M) :
    pointwiseTangentMapNorm g φ m =
      sSup ((fun v : TangentSpace I m ↦
        riemannianTangentNorm g (φ m) (mfderiv I I φ m v) / riemannianTangentNorm g m v) ''
          {v : TangentSpace I m | v ≠ 0}) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp_rw [pointwiseTangentMapNorm_def, riemannianTangentNorm_eq_norm]
  exact opNorm_eq_sSup_div (mfderiv I I φ m)

/-- Pointwise tangent-map bound
`g_{\phi(m)}(T_m\phi \cdot v)^{1/2} \le \|T_m\phi\| \cdot g_m(v)^{1/2}`. -/
theorem riemannianTangentNorm_mfderiv_le
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) (m : M) (v : TangentSpace I m) :
    riemannianTangentNorm g (φ m) (mfderiv I I φ m v) ≤
      pointwiseTangentMapNorm g φ m * riemannianTangentNorm g m v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [pointwiseTangentMapNorm_def, riemannianTangentNorm_eq_norm, riemannianTangentNorm_eq_norm]
  exact (mfderiv I I φ m).le_opNorm v

private theorem fderivWithin_extChartAt_self_apply_eq
    {φ : M → M} {x z y : M}
    (hyx : y ∈ (extChartAt I x).source) (hyz : φ y ∈ (extChartAt I z).source)
    (hφy : MDifferentiableAt I I φ y) (u : E) :
    fderivWithin ℝ (extChartAt I z ∘ φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y) u =
      (trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ (φ y)
        (mfderiv I I φ y ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)) := by
  have hyx' : y ∈ (chartAt H x).source := by simpa [extChartAt_source] using hyx
  have hyz' : φ y ∈ (chartAt H z).source := by simpa [extChartAt_source] using hyz
  rw [hφy.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hyx hyz]
  change (tangentCoordChange I (φ y) z (φ y))
    ((mfderiv I I φ y) ((tangentCoordChange I x y y) u)) = _
  have h1 : tangentCoordChange I x y y u =
      (trivializationAt E (TangentSpace I) x).symmL ℝ y u := by
    rw [← TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hyx' (mem_chart_source H y) u,
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  have h2 : tangentCoordChange I (φ y) z (φ y)
        ((mfderiv I I φ y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)) =
      (trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ (φ y)
        ((mfderiv I I φ y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)) := by
    let u' : E := (mfderiv I I φ y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)
    have hu' : (trivializationAt E (TangentSpace I) (φ y)).symmL ℝ (φ y) u' =
        (mfderiv I I φ y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u) :=
      TauCeti.Manifold.symmL_trivializationAt_self (I := I) (φ y) u'
    conv_rhs => rw [← hu']
    exact (TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange (I := I)
      (mem_chart_source H (φ y)) hyz' u').symm
  rw [h1, h2]

/-- For a `C^1` self-map `\phi : M \to M`, `m \mapsto \|T_m \phi\|` is continuous. -/
theorem continuous_pointwiseTangentMapNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) :
    Continuous (pointwiseTangentMapNorm g φ) := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r)
  rw [continuous_iff_continuousAt]
  intro x
  let z := φ x
  let tx := trivializationAt E (TangentSpace I) x
  let tz := trivializationAt E (TangentSpace I) z
  let U_H : Set H := (chartAt H x).target ∩ (chartAt H x).symm ⁻¹' (φ ⁻¹' (extChartAt I z).source)
  have hU_H : IsOpen U_H :=
    (chartAt H x).continuousOn_symm.isOpen_inter_preimage (chartAt H x).open_target
      ((isOpen_extChartAt_source z).preimage hφ.continuous)
  let U : Set E := I.symm ⁻¹' U_H
  have hU : IsOpen U := hU_H.preimage I.continuous_symm
  let s : Set E := range I ∩ U
  have hs_eq : s = (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (φ ⁻¹' (extChartAt I z).source) := by
    ext w
    simp only [s, U, U_H, mem_inter_iff, mem_preimage, extChartAt_target, extChartAt_coe_symm,
      Function.comp_apply]
    tauto
  have hs_uniq : UniqueDiffOn ℝ s := I.uniqueDiffOn.inter hU
  let ψ : E → E := extChartAt I z ∘ φ ∘ (extChartAt I x).symm
  have hψ_cd : ContDiffOn ℝ 1 ψ s := by
    have hs_sub : s ⊆ (extChartAt I x).target := by rw [hs_eq]; exact inter_subset_left
    have hs_maps : s ⊆ (φ ∘ (extChartAt I x).symm) ⁻¹' (extChartAt I z).source := by
      rw [hs_eq]
      exact inter_subset_right
    have hcm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 ψ s :=
      (contMDiffOn_extChartAt (I := I) (x := z)).comp
        (hφ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x).mono hs_sub))
        (by simpa only [extChartAt_source] using hs_maps)
    exact hcm.contDiffOn
  have hψ_cont : ContinuousOn (fderivWithin ℝ ψ s) s :=
    hψ_cd.continuousOn_fderivWithin hs_uniq le_rfl
  let V : Set M := (extChartAt I x).source ∩ φ ⁻¹' (extChartAt I z).source
  have hV_open : IsOpen V :=
    (isOpen_extChartAt_source x).inter ((isOpen_extChartAt_source z).preimage hφ.continuous)
  have hxV : x ∈ V := ⟨mem_extChartAt_source x, mem_extChartAt_source z⟩
  have hV_mem : V ∈ 𝓝 x := hV_open.mem_nhds hxV
  have hderiv_eq : ∀ y ∈ V, ∀ u : E,
      fderivWithin ℝ ψ s (extChartAt I x y) u =
        tz.continuousLinearMapAt ℝ (φ y) (mfderiv I I φ y (tx.symmL ℝ y u)) := by
    intro y hy u
    have hw_s : extChartAt I x y ∈ s := by
      rw [hs_eq]
      refine ⟨(extChartAt I x).map_source hy.1, ?_⟩
      change φ ((extChartAt I x).symm (extChartAt I x y)) ∈ (extChartAt I z).source
      have hyz := hy.2
      rwa [(extChartAt I x).left_inv hy.1]
    have hnhds : 𝓝[s] (extChartAt I x y) = 𝓝[range I] (extChartAt I x y) :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hw_s.2))
    have hfeq : fderivWithin ℝ ψ s (extChartAt I x y) =
        fderivWithin ℝ ψ (range I) (extChartAt I x y) :=
      fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp hnhds)
    rw [hfeq]
    exact fderivWithin_extChartAt_self_apply_eq hy.1 hy.2
      (hφ.mdifferentiable one_ne_zero y) u
  let A_op : M → (TangentSpace I x →L[ℝ] TangentSpace I z) := fun y ↦
    if y ∈ V then (tz.symmL ℝ z).comp ((fderivWithin ℝ ψ s (extChartAt I x y)).comp
      (tx.continuousLinearMapAt ℝ x)) else 0
  have hA_on : ContinuousOn A_op V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hchart : Continuous (fun y : V ↦ extChartAt I x y) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_extChartAt x).mono inter_subset_left)
    have hmaps : ∀ y : V, extChartAt I x y ∈ s := fun y ↦ by
      rw [hs_eq]
      refine ⟨(extChartAt I x).map_source y.2.1, ?_⟩
      change φ ((extChartAt I x).symm (extChartAt I x y)) ∈ (extChartAt I z).source
      have hyz := y.2.2
      rwa [(extChartAt I x).left_inv y.2.1]
    have hfd : Continuous (fun y : V ↦ fderivWithin ℝ ψ s (extChartAt I x y)) :=
      hψ_cont.comp_continuous hchart hmaps
    have hpost : Continuous (fun y : V ↦ (tz.symmL ℝ z).comp
        ((fderivWithin ℝ ψ s (extChartAt I x y)).comp (tx.continuousLinearMapAt ℝ x))) :=
      continuous_const.clm_comp (hfd.clm_comp continuous_const)
    exact hpost.congr fun y ↦ by
      dsimp only [Set.domRestrict_apply, A_op]
      split_ifs with h_mem
      · rfl
      · exact absurd y.2 h_mem
  have hA_cont : ContinuousAt A_op x := hA_on.continuousAt hV_mem
  have hAx : A_op x = mfderiv I I φ x := by
    ext v
    dsimp only [A_op]
    split_ifs
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hderiv_eq x hxV]
    change tz.symmL ℝ z (tz.continuousLinearMapAt ℝ (φ x) (mfderiv I I φ x
      (tx.symmL ℝ x (tx.continuousLinearMapAt ℝ x v)))) = mfderiv I I φ x v
    rw [tx.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x)]
    exact tz.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' z) _
  have hupper : ∀ᶠ y in 𝓝 x, pointwiseTangentMapNorm g φ y ≤
      ‖A_op y‖ * (‖tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z‖ *
        ‖tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y‖) := by
    filter_upwards [hV_mem] with y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hyz' : φ y ∈ tz.baseSet := by
      simpa [tz, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.2
    have hid_z : tz.symmL ℝ (φ y) (tz.continuousLinearMapAt ℝ z (tz.symmL ℝ z
        (tz.continuousLinearMapAt ℝ (φ y) (mfderiv I I φ y v)))) = mfderiv I I φ y v := by
      rw [tz.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' z),
        tz.symmL_continuousLinearMapAt hyz']
    have heq : mfderiv I I φ y v =
        (tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z)
          (A_op y ((tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y) v)) := by
      dsimp only [A_op]
      split_ifs
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hderiv_eq y hy]
      change mfderiv I I φ y v = tz.symmL ℝ (φ y) (tz.continuousLinearMapAt ℝ z
        (tz.symmL ℝ z (tz.continuousLinearMapAt ℝ (φ y) (mfderiv I I φ y
          (tx.symmL ℝ y (tx.continuousLinearMapAt ℝ x (tx.symmL ℝ x
            (tx.continuousLinearMapAt ℝ y v))))))))
      have hyx' : y ∈ tx.baseSet := by
        simpa [tx, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.1
      rw [tx.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x),
        tx.symmL_continuousLinearMapAt hyx']
      exact hid_z.symm
    rw [heq]
    calc ‖(tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z)
            (A_op y ((tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y) v))‖
        ≤ ‖tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z‖ *
            ‖A_op y ((tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y) v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z‖ *
            (‖A_op y‖ * ‖(tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y) v‖) :=
          mul_le_mul_of_nonneg_left ((A_op y).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z‖ *
            (‖A_op y‖ * (‖tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A_op y‖ * (‖tz.symmL ℝ (φ y) ∘L tz.continuousLinearMapAt ℝ z‖ *
            ‖tx.symmL ℝ x ∘L tx.continuousLinearMapAt ℝ y‖) * ‖v‖ := by ring
  have hlower : ∀ᶠ y in 𝓝 x, ‖A_op y‖ ≤
      pointwiseTangentMapNorm g φ y * (‖tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y)‖ *
        ‖tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x‖) := by
    filter_upwards [hV_mem] with y hy
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (pointwiseTangentMapNorm_nonneg g φ y) (by positivity)) fun v ↦ ?_
    have heq : A_op y v = (tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y))
        (mfderiv I I φ y ((tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x) v)) := by
      dsimp only [A_op]
      split_ifs
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hderiv_eq y hy]
    rw [heq]
    calc ‖(tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y))
            (mfderiv I I φ y ((tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x) v))‖
        ≤ ‖tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y)‖ *
            ‖mfderiv I I φ y ((tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x) v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y)‖ *
            (pointwiseTangentMapNorm g φ y * ‖(tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x) v‖) :=
          mul_le_mul_of_nonneg_left ((mfderiv I I φ y).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y)‖ *
            (pointwiseTangentMapNorm g φ y *
              (‖tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (pointwiseTangentMapNorm_nonneg g φ y))
            (norm_nonneg _)
      _ = pointwiseTangentMapNorm g φ y * (‖tz.symmL ℝ z ∘L tz.continuousLinearMapAt ℝ (φ y)‖ *
            ‖tx.symmL ℝ y ∘L tx.continuousLinearMapAt ℝ x‖) * ‖v‖ := by ring
  have hB_prod : ∀ {p₁ p₂ : M → ℝ} {ρ : ℝ}, 1 < ρ →
      (∀ σ : ℝ, 1 < σ → ∀ᶠ y in 𝓝 x, p₁ y < σ) →
      (∀ σ : ℝ, 1 < σ → ∀ᶠ y in 𝓝 x, p₂ y < σ) →
      (∀ y, 0 ≤ p₁ y) → (∀ y, 0 ≤ p₂ y) →
      ∀ᶠ y in 𝓝 x, p₁ y * p₂ y < ρ := by
    intro p₁ p₂ ρ hρ hp₁ hp₂ hp₁0 hp₂0
    have hsqrt : 1 < √ρ := (Real.lt_sqrt zero_le_one).mpr (by simpa using hρ)
    filter_upwards [hp₁ (√ρ) hsqrt, hp₂ (√ρ) hsqrt] with y hy₁ hy₂
    calc p₁ y * p₂ y < √ρ * √ρ := mul_lt_mul'' hy₁ hy₂ (hp₁0 y) (hp₂0 y)
      _ = ρ := Real.mul_self_sqrt (zero_le_one.trans hρ.le)
  have htend : Tendsto (pointwiseTangentMapNorm g φ) (𝓝 x) (𝓝 ‖A_op x‖) :=
    norm_sandwich_tendsto_of_near_id hA_cont.norm (norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (fun ρ hρ ↦ hB_prod hρ
        (fun σ hσ ↦ hφ.continuous.continuousAt.eventually
          (eventually_norm_symmL_trivializationAt_comp_self_lt E (fun w ↦ TangentSpace I w) z hσ))
        (fun σ hσ ↦ eventually_norm_symmL_trivializationAt_self_comp_lt E
          (fun w ↦ TangentSpace I w) x hσ)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      (fun ρ hρ ↦ hB_prod hρ
        (fun σ hσ ↦ hφ.continuous.continuousAt.eventually
          (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun w ↦ TangentSpace I w) z hσ))
        (fun σ hσ ↦ eventually_norm_symmL_trivializationAt_comp_self_lt E
          (fun w ↦ TangentSpace I w) x hσ)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      (pointwiseTangentMapNorm_nonneg g φ) hupper hlower
  rwa [hAx] at htend


end RiemannianNorms

end Papers.arxiv_2108_05024
