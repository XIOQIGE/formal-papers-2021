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

public import Papers.arxiv_2108_05024.RiemannianNorms
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Banach
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas

import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Riemannian `C^1` Banach Space Structure and Norm Equivalence

This file defines the supremum tangent-map norm `\|T\phi\|_\infty`, the supremum norm
`\|f\|_\infty`, and the weighted Riemannian `C^1` norms
`\|f\|_{C^1,\delta} = \|f\|_\infty + \delta \|Df\|_\infty`,
establishes equivalence with the finite-atlas seminorm on compact manifolds, and proves
completeness of `C^1(M, F)` and its closed bounded-derivative subsets for Section 2 of
Grigoryeva, Hart, and Ortega (*Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`).

## Main declarations

* `supTangentMapNorm`, `supNorm`, `riemannianC1Norm`, `riemannianC1Dist`.
* `supDerivNorm_comp_le`, `supTangentMapNorm_comp_le`.
* `exists_finiteAtlasSeminorm_le_riemannianC1Norm`,
  `exists_riemannianC1Norm_le_finiteAtlasSeminorm`.
* `riemannianC1NormedAddCommGroup`, `riemannianC1NormedSpace`, `completeSpace_riemannianC1`,
  `isClosed_mapsTo_and_supDerivNorm_le`, `completeSpace_sub_mapsTo_and_supDerivNorm_le`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:163-176`, eq. `definition c1d`): `supTangentMapNorm`, `supNorm`,
    `riemannianC1Norm`, `riemannianC1Dist`, `riemannianC1NormedAddCommGroup`,
    `completeSpace_riemannianC1`, and `completeSpace_sub_mapsTo_and_supDerivNorm_le`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff Manifold NNReal TauCeti.ManifoldWeakWhitney

section RiemannianC1Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞ω}

/-- The supremum Riemannian tangent-map norm `\|T\phi\|_\infty = \sup_{m \in M} \|T_m\phi\|`. -/
noncomputable def supTangentMapNorm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) : ℝ :=
  sSup (Set.range fun m : M ↦ pointwiseTangentMapNorm g φ m)

/-- Definitional equality for `supTangentMapNorm`. -/
theorem supTangentMapNorm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (φ : M → M) :
    supTangentMapNorm g φ = sSup (Set.range fun m : M ↦ pointwiseTangentMapNorm g φ m) := rfl

private theorem bddAbove_range_pointwiseTangentMapNorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) :
    BddAbove (Set.range fun m : M ↦ pointwiseTangentMapNorm g φ m) :=
  (isCompact_range (continuous_pointwiseTangentMapNorm g hφ)).bddAbove

/-- Pointwise tangent-map norm bound `\|T_m \phi\| \le \|T\phi\|_\infty` on compact manifolds. -/
theorem pointwiseTangentMapNorm_le_supTangentMapNorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) (m : M) :
    pointwiseTangentMapNorm g φ m ≤ supTangentMapNorm g φ :=
  le_csSup (bddAbove_range_pointwiseTangentMapNorm g hφ) ⟨m, rfl⟩

/-- Nonnegativity of `supTangentMapNorm` for `C^1` maps on compact manifolds. -/
theorem supTangentMapNorm_nonneg [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) :
    0 ≤ supTangentMapNorm g φ := by
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact (pointwiseTangentMapNorm_nonneg g φ m).trans
      (pointwiseTangentMapNorm_le_supTangentMapNorm g hφ m)
  · rw [not_nonempty_iff] at hM
    simp [supTangentMapNorm, Set.range_eq_empty]

/-- Equivalence `\|T\phi\|_\infty \le C \iff \forall m, \|T_m\phi\| \le C` on compact `M`. -/
theorem supTangentMapNorm_le_iff [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) {C : ℝ} (hC : 0 ≤ C) :
    supTangentMapNorm g φ ≤ C ↔ ∀ m : M, pointwiseTangentMapNorm g φ m ≤ C := by
  refine ⟨fun h m ↦ (pointwiseTangentMapNorm_le_supTangentMapNorm g hφ m).trans h, fun h ↦ ?_⟩
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact csSup_le ⟨_, m, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact h y)
  · rw [not_nonempty_iff] at hM
    simpa [supTangentMapNorm, Set.range_eq_empty] using hC

/-- Global tangent-map bound
`g_{\phi(m)}(T_m\phi \cdot v)^{1/2} \le \|T\phi\|_\infty \cdot g_m(v)^{1/2}`. -/
theorem riemannianTangentNorm_tangentMap_le_sup [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ : M → M} (hφ : ContMDiff I I 1 φ) (m : M) (v : TangentSpace I m) :
    riemannianTangentNorm g (φ m) (mfderiv I I φ m v) ≤
      supTangentMapNorm g φ * riemannianTangentNorm g m v :=
  (riemannianTangentNorm_mfderiv_le g φ m v).trans
    (mul_le_mul_of_nonneg_right (pointwiseTangentMapNorm_le_supTangentMapNorm g hφ m)
      (riemannianTangentNorm_nonneg g m v))

/-- Pointwise chain-rule bound `\|D(f \circ \phi)(m)\| \le \|Df(\phi(m))\| \cdot \|T_m \phi\|`. -/
theorem pointwiseDerivNorm_comp_le
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {f : M → F} {φ : M → M} {m : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (φ m)) (hφ : MDifferentiableAt I I φ m) :
    pointwiseDerivNorm g (f ∘ φ) m ≤
      pointwiseDerivNorm g f (φ m) * pointwiseTangentMapNorm g φ m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [pointwiseDerivNorm_def, pointwiseTangentMapNorm_def, mvfderiv_comp m hf hφ]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Global chain-rule bound
`\|D(f \circ \phi)\|_\infty \le \|Df\|_\infty \cdot \|T\phi\|_\infty`. -/
theorem supDerivNorm_comp_le [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) {φ : M → M} (hφ : ContMDiff I I 1 φ) :
    supDerivNorm g (f ∘ φ) ≤ supDerivNorm g f * supTangentMapNorm g φ := by
  let fφ : C^1⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨f ∘ φ, f.contMDiff.comp hφ⟩
  have hnonneg : 0 ≤ supDerivNorm g f * supTangentMapNorm g φ :=
    mul_nonneg (supDerivNorm_nonneg g f) (supTangentMapNorm_nonneg g hφ)
  rw [show (f ∘ φ : M → F) = (fφ : M → F) from rfl, supDerivNorm_le_iff g fφ hnonneg]
  intro m
  refine (pointwiseDerivNorm_comp_le g (f.contMDiff.mdifferentiable one_ne_zero (φ m))
    (hφ.mdifferentiable one_ne_zero m)).trans ?_
  exact mul_le_mul (pointwiseDerivNorm_le_supDerivNorm g f (φ m))
    (pointwiseTangentMapNorm_le_supTangentMapNorm g hφ m)
    (pointwiseTangentMapNorm_nonneg g φ m) (supDerivNorm_nonneg g f)

/-- Submultiplicativity
`\|T(\phi \circ \psi)\|_\infty \le \|T\phi\|_\infty \cdot \|T\psi\|_\infty`. -/
theorem supTangentMapNorm_comp_le [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {φ ψ : M → M} (hφ : ContMDiff I I 1 φ) (hψ : ContMDiff I I 1 ψ) :
    supTangentMapNorm g (φ ∘ ψ) ≤ supTangentMapNorm g φ * supTangentMapNorm g ψ := by
  have hcomp : ContMDiff I I 1 (φ ∘ ψ) := hφ.comp hψ
  have hnonneg : 0 ≤ supTangentMapNorm g φ * supTangentMapNorm g ψ :=
    mul_nonneg (supTangentMapNorm_nonneg g hφ) (supTangentMapNorm_nonneg g hψ)
  rw [supTangentMapNorm_le_iff g hcomp hnonneg]
  intro m
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [pointwiseTangentMapNorm_def,
    mfderiv_comp m (hφ.mdifferentiable one_ne_zero (ψ m)) (hψ.mdifferentiable one_ne_zero m)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (pointwiseTangentMapNorm_le_supTangentMapNorm g hφ (ψ m))
    (pointwiseTangentMapNorm_le_supTangentMapNorm g hψ m)
    (pointwiseTangentMapNorm_nonneg g ψ m) (supTangentMapNorm_nonneg g hφ)

/-- Supremum norm `\|f\|_\infty = \sup_{m \in M} \|f(m)\|` of a map `f : M \to F`. -/
noncomputable def supNorm (f : M → F) : ℝ :=
  sSup (Set.range fun m : M ↦ ‖f m‖)

omit [TopologicalSpace M] [NormedSpace ℝ F] in
/-- Definitional equality for `supNorm`. -/
theorem supNorm_def (f : M → F) : supNorm f = sSup (Set.range fun m : M ↦ ‖f m‖) := rfl

omit [IsManifold I 1 M] in
/-- Pointwise bound `\|f(m)\| \le \|f\|_\infty` for continuous maps on a compact space. -/
theorem norm_le_supNorm [CompactSpace M] (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) (m : M) :
    ‖f m‖ ≤ supNorm (f : M → F) :=
  le_csSup (isCompact_range (f.contMDiff.continuous.norm)).bddAbove ⟨m, rfl⟩

omit [IsManifold I 1 M] in
/-- Nonnegativity of `supNorm` on compact manifolds. -/
theorem supNorm_nonneg [CompactSpace M] (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    0 ≤ supNorm (f : M → F) := by
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact (norm_nonneg (f m)).trans (norm_le_supNorm f m)
  · rw [not_nonempty_iff] at hM
    simp [supNorm, Set.range_eq_empty]

omit [IsManifold I 1 M] in
/-- Equivalence `\|f\|_\infty \le C \iff \forall m, \|f(m)\| \le C` for `C \ge 0` on compact `M`. -/
theorem supNorm_le_iff [CompactSpace M] (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) {C : ℝ} (hC : 0 ≤ C) :
    supNorm (f : M → F) ≤ C ↔ ∀ m : M, ‖f m‖ ≤ C := by
  refine ⟨fun h m ↦ (norm_le_supNorm f m).trans h, fun h ↦ ?_⟩
  by_cases hM : Nonempty M
  · obtain ⟨m⟩ := hM
    exact csSup_le ⟨_, m, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact h y)
  · rw [not_nonempty_iff] at hM
    simpa [supNorm, Set.range_eq_empty] using hC

omit [TopologicalSpace M] [NormedSpace ℝ F] in
/-- `supNorm` of the zero map is `0`. -/
@[simp]
theorem supNorm_zero : supNorm (0 : M → F) = 0 := by
  by_cases hM : Nonempty M
  · have _ : Nonempty M := hM
    rw [supNorm, show (fun m : M ↦ ‖(0 : M → F) m‖) = fun _ ↦ (0 : ℝ) from by ext; simp,
      Set.range_const, csSup_singleton]
  · rw [not_nonempty_iff] at hM
    simp [supNorm, Set.range_eq_empty]

omit [IsManifold I 1 M] in
/-- Triangle inequality for `supNorm` on `C^1` maps over a compact manifold. -/
theorem supNorm_add_le [CompactSpace M] (f₁ f₂ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    supNorm (f₁ + f₂ : M → F) ≤ supNorm (f₁ : M → F) + supNorm (f₂ : M → F) := by
  have hle : 0 ≤ supNorm (f₁ : M → F) + supNorm (f₂ : M → F) :=
    add_nonneg (supNorm_nonneg f₁) (supNorm_nonneg f₂)
  rw [show (f₁ + f₂ : M → F) = ((f₁ + f₂ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) from rfl,
    supNorm_le_iff (f₁ + f₂) hle]
  intro m
  exact (norm_add_le (f₁ m) (f₂ m)).trans (add_le_add (norm_le_supNorm f₁ m) (norm_le_supNorm f₂ m))

omit [IsManifold I 1 M] in
/-- Homogeneity of `supNorm` under scalar multiplication on compact manifolds. -/
theorem supNorm_smul [CompactSpace M] (c : ℝ) (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    supNorm (c • (f : M → F)) = |c| * supNorm (f : M → F) := by
  by_cases hM : Nonempty M
  · refine le_antisymm ?_ ?_
    · rw [show c • (f : M → F) = ((c • f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) from rfl,
        supNorm_le_iff (c • f) (mul_nonneg (abs_nonneg c) (supNorm_nonneg f))]
      intro m
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_supNorm f m) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [show c • (f : M → F) = ((c • f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) from rfl]
        refine (le_div_iff₀' hpos).mp ?_
        rw [supNorm_le_iff f (div_nonneg (supNorm_nonneg (c • f)) hpos.le)]
        intro m
        rw [le_div_iff₀' hpos, ← Real.norm_eq_abs, ← norm_smul]
        exact norm_le_supNorm (c • f) m
  · rw [not_nonempty_iff] at hM
    simp [supNorm, Set.range_eq_empty]

/-- The weighted Riemannian `C^1` norm
`\|f\|_{C^1,\delta} = \|f\|_\infty + \delta \|Df\|_\infty`. -/
noncomputable def riemannianC1Norm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (f : M → F) : ℝ :=
  supNorm f + δ * supDerivNorm g f

/-- Definitional equality for `riemannianC1Norm`. -/
theorem riemannianC1Norm_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (f : M → F) :
    riemannianC1Norm g δ f = supNorm f + δ * supDerivNorm g f := rfl

/-- The weighted Riemannian `C^1` distance
`d_{C^1,\delta}(f_1, f_2) = \|f_1 - f_2\|_{C^1,\delta}`. -/
noncomputable def riemannianC1Dist
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (f₁ f₂ : M → F) : ℝ :=
  riemannianC1Norm g δ (f₁ - f₂)

/-- Definitional equality for `riemannianC1Dist`. -/
theorem riemannianC1Dist_def
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (f₁ f₂ : M → F) :
    riemannianC1Dist g δ f₁ f₂ = riemannianC1Norm g δ (f₁ - f₂) := rfl

private theorem exists_bound_symmL_trivializationAt_on_compact
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (c : M) (K : TopologicalSpace.Compacts (extChartAt I c).target) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∃ B > 0, ∀ z ∈ K,
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ ((extChartAt I c).symm z)‖ ≤ B := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r)
  let K_M : Set M := (extChartAt I c).symm '' (Subtype.val '' (K : Set (extChartAt I c).target))
  have hK_M : IsCompact K_M :=
    (K.isCompact.image continuous_subtype_val).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (by rintro _ ⟨z, _, rfl⟩; exact z.2))
  have hp : ∃ B > 0, ∀ y ∈ K_M, ‖(trivializationAt E (TangentSpace I) c).symmL ℝ y‖ ≤ B := by
    refine hK_M.induction_on ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
      (fun s t hst ⟨B, hB, ht⟩ ↦ ⟨B, hB, fun y hy ↦ ht y (hst hy)⟩)
      (fun s t ⟨B₁, hB₁, hs⟩ ⟨B₂, hB₂, ht⟩ ↦ ⟨max B₁ B₂, lt_max_of_lt_left hB₁,
        fun y hy ↦ hy.elim (fun h ↦ (hs y h).trans (le_max_left _ _))
          (fun h ↦ (ht y h).trans (le_max_right _ _))⟩) fun y₀ hy₀ ↦ ?_
    obtain ⟨z₀, hz₀, hy₀_eq⟩ := hy₀
    obtain ⟨w₀, _, rfl⟩ := hz₀
    have hy₀_src : y₀ ∈ (extChartAt I c).source := by
      rw [← hy₀_eq]
      exact (extChartAt I c).map_target w₀.2
    have hy₀_chart : y₀ ∈ (chartAt H c).source := by simpa [extChartAt_source] using hy₀_src
    obtain ⟨C₁, hC₁, hsymm⟩ :=
      eventually_norm_symmL_trivializationAt_lt E (fun w : M ↦ TangentSpace I w) y₀
    have hcc : ContinuousAt (tangentCoordChange I c y₀) y₀ :=
      (continuousOn_tangentCoordChange c y₀).continuousAt
        (((isOpen_extChartAt_source c).inter (isOpen_extChartAt_source y₀)).mem_nhds
          ⟨hy₀_src, mem_extChartAt_source y₀⟩)
    have hcc_bd : ∀ᶠ y in 𝓝 y₀, ‖tangentCoordChange I c y₀ y‖ <
        ‖tangentCoordChange I c y₀ y₀‖ + 1 :=
      (hcc.norm).eventually (gt_mem_nhds (lt_add_one _))
    have hch_c : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H c).source :=
      (chartAt H c).open_source.mem_nhds hy₀_chart
    have hch_y₀ : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H y₀).source :=
      chart_source_mem_nhds H y₀
    have hev : ∀ᶠ y in 𝓝 y₀, ‖(trivializationAt E (TangentSpace I) c).symmL ℝ y‖ ≤
        C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1) := by
      filter_upwards [hsymm, hcc_bd, hch_c, hch_y₀] with y hy1 hy2 hyc hy0
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have hy0' : y ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hy0
      have hfac : (trivializationAt E (TangentSpace I) c).symmL ℝ y u =
          (trivializationAt E (TangentSpace I) y₀).symmL ℝ y (tangentCoordChange I c y₀ y u) := by
        rw [← TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hyc hy0 u,
          (trivializationAt E (TangentSpace I) y₀).symmL_continuousLinearMapAt hy0']
      rw [hfac]
      calc ‖(trivializationAt E (TangentSpace I) y₀).symmL ℝ y (tangentCoordChange I c y₀ y u)‖
          ≤ ‖(trivializationAt E (TangentSpace I) y₀).symmL ℝ y‖ *
              ‖tangentCoordChange I c y₀ y u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(trivializationAt E (TangentSpace I) y₀).symmL ℝ y‖ *
              (‖tangentCoordChange I c y₀ y‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ C₁ * ((‖tangentCoordChange I c y₀ y₀‖ + 1) * ‖u‖) :=
            mul_le_mul hy1.le (mul_le_mul_of_nonneg_right hy2.le (norm_nonneg _))
              (by positivity) hC₁.le
        _ = C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1) * ‖u‖ := by ring
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp (hev :
      {y : M | ‖(trivializationAt E (TangentSpace I) c).symmL ℝ y‖ ≤
        C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1)} ∈ 𝓝 y₀)
    exact ⟨K_M ∩ U, inter_mem_nhdsWithin K_M (hU_open.mem_nhds hyU),
      C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1), by positivity, fun y hy ↦ hU_sub hy.2⟩
  obtain ⟨B, hB, hbd⟩ := hp
  exact ⟨B, hB, fun z hz ↦ hbd _ ⟨z, ⟨z, hz, rfl⟩, rfl⟩⟩

private theorem exists_bound_continuousLinearMapAt_on_compact
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (c : M) (K : TopologicalSpace.Compacts (extChartAt I c).target) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∃ B > 0, ∀ z ∈ K,
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ
        ((extChartAt I c).symm z)‖ ≤ B := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r)
  let K_M : Set M := (extChartAt I c).symm '' (Subtype.val '' (K : Set (extChartAt I c).target))
  have hK_M : IsCompact K_M :=
    (K.isCompact.image continuous_subtype_val).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (by rintro _ ⟨z, _, rfl⟩; exact z.2))
  have hp : ∃ B > 0, ∀ y ∈ K_M,
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y‖ ≤ B := by
    refine hK_M.induction_on ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
      (fun s t hst ⟨B, hB, ht⟩ ↦ ⟨B, hB, fun y hy ↦ ht y (hst hy)⟩)
      (fun s t ⟨B₁, hB₁, hs⟩ ⟨B₂, hB₂, ht⟩ ↦ ⟨max B₁ B₂, lt_max_of_lt_left hB₁,
        fun y hy ↦ hy.elim (fun h ↦ (hs y h).trans (le_max_left _ _))
          (fun h ↦ (ht y h).trans (le_max_right _ _))⟩) fun y₀ hy₀ ↦ ?_
    obtain ⟨z₀, hz₀, hy₀_eq⟩ := hy₀
    obtain ⟨w₀, _, rfl⟩ := hz₀
    have hy₀_src : y₀ ∈ (extChartAt I c).source := by
      rw [← hy₀_eq]
      exact (extChartAt I c).map_target w₀.2
    have hy₀_chart : y₀ ∈ (chartAt H c).source := by simpa [extChartAt_source] using hy₀_src
    obtain ⟨C₁, hC₁, hclm⟩ :=
      eventually_norm_trivializationAt_lt E (fun w : M ↦ TangentSpace I w) y₀
    have hcc : ContinuousAt (tangentCoordChange I y₀ c) y₀ :=
      (continuousOn_tangentCoordChange y₀ c).continuousAt
        (((isOpen_extChartAt_source y₀).inter (isOpen_extChartAt_source c)).mem_nhds
          ⟨mem_extChartAt_source y₀, hy₀_src⟩)
    have hcc_bd : ∀ᶠ y in 𝓝 y₀, ‖tangentCoordChange I y₀ c y‖ <
        ‖tangentCoordChange I y₀ c y₀‖ + 1 :=
      (hcc.norm).eventually (gt_mem_nhds (lt_add_one _))
    have hch_c : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H c).source :=
      (chartAt H c).open_source.mem_nhds hy₀_chart
    have hch_y₀ : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H y₀).source :=
      chart_source_mem_nhds H y₀
    have hev : ∀ᶠ y in 𝓝 y₀,
        ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y‖ ≤
          (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁ := by
      filter_upwards [hclm, hcc_bd, hch_c, hch_y₀] with y hy1 hy2 hyc hy0
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hy0' : y ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hy0
      have hv_eq : (trivializationAt E (TangentSpace I) y₀).symmL ℝ y
          ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y v) = v :=
        (trivializationAt E (TangentSpace I) y₀).symmL_continuousLinearMapAt hy0' v
      have hfac : (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y v =
          tangentCoordChange I y₀ c y
            ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y v) := by
        conv_lhs => rw [← hv_eq]
        exact TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hy0 hyc _
      rw [hfac]
      calc ‖tangentCoordChange I y₀ c y
              ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y v)‖
          ≤ ‖tangentCoordChange I y₀ c y‖ *
              ‖(trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖tangentCoordChange I y₀ c y‖ *
              (‖(trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (‖tangentCoordChange I y₀ c y₀‖ + 1) * (C₁ * ‖v‖) :=
            mul_le_mul hy2.le (mul_le_mul_of_nonneg_right hy1.le (norm_nonneg _))
              (by positivity) (by positivity)
        _ = (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁ * ‖v‖ := by ring
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp (hev :
      {y : M | ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y‖ ≤
        (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁} ∈ 𝓝 y₀)
    exact ⟨K_M ∩ U, inter_mem_nhdsWithin K_M (hU_open.mem_nhds hyU),
      (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁, by positivity, fun y hy ↦ hU_sub hy.2⟩
  obtain ⟨B, hB, hbd⟩ := hp
  exact ⟨B, hB, fun z hz ↦ hbd _ ⟨z, ⟨z, hz, rfl⟩, rfl⟩⟩

/-- **Norm equivalence (direction 1):** every finite-atlas `C^1` seminorm on a compact manifold
is bounded by a constant multiple of `riemannianC1Norm g δ`. -/
theorem exists_finiteAtlasSeminorm_le_riemannianC1Norm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [Fintype ι] (c : ι → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^1⟮I, M; 𝓘(ℝ, F), F⟯,
      ContMDiffMap.finiteAtlasSeminorm c K (n := 1) 1 (by simp) f ≤ C * riemannianC1Norm g δ f := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  choose B hB_pos hB_bd using fun i : ι ↦
    exists_bound_symmL_trivializationAt_on_compact g (c i) (K i)
  let Bmax : ℝ := 1 + ∑ i : ι, B i
  have hBmax_pos : 0 < Bmax :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hB_pos i).le)
  have hBi_le : ∀ i : ι, B i ≤ Bmax := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hB_pos j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let C : ℝ := max 1 (Bmax / δ)
  have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have hCnorm : 0 ≤ C * riemannianC1Norm g δ f :=
    mul_nonneg hC_pos.le
      (add_nonneg (supNorm_nonneg f) (mul_nonneg hδ.le (supDerivNorm_nonneg g f)))
  refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c K (n := 1) 1 (by simp) f hCnorm).mpr
    fun i m hm z hz ↦ ?_
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, norm_iteratedFDerivWithin_zero]
    calc ‖(f : M → F) ((extChartAt I (c i)).symm z)‖
        ≤ supNorm (f : M → F) := norm_le_supNorm f _
      _ ≤ riemannianC1Norm g δ f :=
          le_add_of_nonneg_right (mul_nonneg hδ.le (supDerivNorm_nonneg g f))
      _ ≤ C * riemannianC1Norm g δ f :=
          le_mul_of_one_le_left
            (add_nonneg (supNorm_nonneg f) (mul_nonneg hδ.le (supDerivNorm_nonneg g f)))
            (le_max_left 1 (Bmax / δ))
  · rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target (c i) _ z.2)]
    have hy_src : (extChartAt I (c i)).symm z ∈ (extChartAt I (c i)).source :=
      (extChartAt I (c i)).map_target z.2
    have hfy := f.contMDiff.mdifferentiable one_ne_zero ((extChartAt I (c i)).symm z)
    have hfd_bd : ‖fderivWithin ℝ ((f : M → F) ∘ (extChartAt I (c i)).symm)
        (extChartAt I (c i)).target z‖ ≤
        B i * pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (hB_pos i).le (pointwiseDerivNorm_nonneg g f _)) fun u ↦ ?_
      have hz_eq : (z : E) = extChartAt I (c i) ((extChartAt I (c i)).symm z) :=
        ((extChartAt I (c i)).right_inv z.2).symm
      conv_lhs => rw [hz_eq, fderivWithin_comp_extChartAt_symm_apply_eq hy_src hfy u]
      calc ‖mvfderiv I (f : M → F) ((extChartAt I (c i)).symm z)
              ((trivializationAt E (TangentSpace I) (c i)).symmL ℝ
                ((extChartAt I (c i)).symm z) u)‖
          ≤ pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) *
              ‖(trivializationAt E (TangentSpace I) (c i)).symmL ℝ
                ((extChartAt I (c i)).symm z) u‖ := (mvfderiv I (f : M → F) _).le_opNorm _
        _ ≤ pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) *
              (‖(trivializationAt E (TangentSpace I) (c i)).symmL ℝ
                ((extChartAt I (c i)).symm z)‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
              (pointwiseDerivNorm_nonneg g f _)
        _ ≤ pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) * (B i * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hB_bd i z hz) (norm_nonneg u))
              (pointwiseDerivNorm_nonneg g f _)
        _ = B i * pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) * ‖u‖ := by ring
    calc ‖fderivWithin ℝ ((f : M → F) ∘ (extChartAt I (c i)).symm)
            (extChartAt I (c i)).target z‖
        ≤ B i * pointwiseDerivNorm g f ((extChartAt I (c i)).symm z) := hfd_bd
      _ ≤ Bmax * supDerivNorm g f :=
          mul_le_mul (hBi_le i) (pointwiseDerivNorm_le_supDerivNorm g f _)
            (pointwiseDerivNorm_nonneg g f _) hBmax_pos.le
      _ = (Bmax / δ) * (δ * supDerivNorm g f) := by field_simp
      _ ≤ C * riemannianC1Norm g δ f :=
          mul_le_mul (le_max_right 1 (Bmax / δ))
            (le_add_of_nonneg_left (supNorm_nonneg f))
            (mul_nonneg hδ.le (supDerivNorm_nonneg g f)) hC_pos.le

/-- **Norm equivalence (direction 2):** on a compact manifold, `riemannianC1Norm g δ` is bounded
by a constant multiple of any finite-atlas `C^1` norm whose compact pieces cover `M`. -/
theorem exists_riemannianC1Norm_le_finiteAtlasSeminorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {δ : ℝ} (hδ : 0 ≤ δ) {ι : Type*} [Fintype ι] (c : ι → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^1⟮I, M; 𝓘(ℝ, F), F⟯,
      riemannianC1Norm g δ f ≤ C * ContMDiffMap.finiteAtlasSeminorm c K (n := 1) 1 (by simp) f := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  choose B hB_pos hB_bd using fun i : ι ↦
    exists_bound_continuousLinearMapAt_on_compact g (c i) (K i)
  let Bmax : ℝ := 1 + ∑ i : ι, B i
  have hBmax_pos : 0 < Bmax :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hB_pos i).le)
  have hBi_le : ∀ i : ι, B i ≤ Bmax := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hB_pos j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + δ * Bmax, by positivity, fun f ↦ ?_⟩
  let S := ContMDiffMap.finiteAtlasSeminorm c K (n := 1) 1 (by simp) f
  have hS_nonneg : 0 ≤ S := apply_nonneg _ _
  have hle_iff :=
    (ContMDiffMap.finiteAtlasSeminorm_le_iff c K (n := 1) 1 (by simp) f hS_nonneg).mp le_rfl
  have hsup : supNorm (f : M → F) ≤ S := by
    rw [supNorm_le_iff f hS_nonneg]
    intro y
    obtain ⟨i, hy, hyK⟩ := hK y
    have h0 := hle_iff i 0 (Nat.zero_le 1)
      ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ hyK
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, norm_iteratedFDerivWithin_zero,
      Function.comp_apply, (extChartAt I (c i)).left_inv hy] at h0
    exact h0
  have hderiv : supDerivNorm g f ≤ Bmax * S := by
    rw [supDerivNorm_le_iff g f (mul_nonneg hBmax_pos.le hS_nonneg)]
    intro y
    obtain ⟨i, hy, hyK⟩ := hK y
    let z : (extChartAt I (c i)).target :=
      ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩
    have h1 := hle_iff i 1 le_rfl z hyK
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target (c i) _ z.2)] at h1
    have hfy := f.contMDiff.mdifferentiable one_ne_zero y
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBmax_pos.le hS_nonneg) fun v ↦ ?_
    rw [mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm hy hfy v]
    have hy_eq : ((extChartAt I (c i)).symm z) = y := (extChartAt I (c i)).left_inv hy
    have hclm_bd : ‖(trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ y‖ ≤
        B i := by
      have hB := hB_bd i z hyK
      rwa [hy_eq] at hB
    calc ‖fderivWithin ℝ ((f : M → F) ∘ (extChartAt I (c i)).symm)
            (extChartAt I (c i)).target (extChartAt I (c i) y)
            ((trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ y v)‖
        ≤ ‖fderivWithin ℝ ((f : M → F) ∘ (extChartAt I (c i)).symm)
            (extChartAt I (c i)).target z‖ *
            ‖(trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ y v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ S * (‖(trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ y‖ * ‖v‖) :=
          mul_le_mul h1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hS_nonneg
      _ ≤ S * (B i * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclm_bd (norm_nonneg v)) hS_nonneg
      _ ≤ Bmax * S * ‖v‖ := by
          have : S * (B i * ‖v‖) = B i * S * ‖v‖ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBi_le i) hS_nonneg)
            (norm_nonneg v)
  calc riemannianC1Norm g δ f = supNorm (f : M → F) + δ * supDerivNorm g f := rfl
    _ ≤ S + δ * (Bmax * S) := add_le_add hsup (mul_le_mul_of_nonneg_left hderiv hδ)
    _ = (1 + δ * Bmax) * S := by ring

/-- Seminorm on `C^1(M, F)` given by `riemannianC1Norm g δ`. -/
noncomputable def riemannianC1Seminorm [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 ≤ δ) :
    Seminorm ℝ C^1⟮I, M; 𝓘(ℝ, F), F⟯ where
  toFun f := riemannianC1Norm g δ f
  map_zero' := by simp [riemannianC1Norm]
  add_le' f₁ f₂ := by
    change supNorm (f₁ + f₂ : M → F) + δ * supDerivNorm g (f₁ + f₂ : M → F) ≤
      (supNorm (f₁ : M → F) + δ * supDerivNorm g f₁) +
      (supNorm (f₂ : M → F) + δ * supDerivNorm g f₂)
    have h1 := supNorm_add_le f₁ f₂
    have h2 := mul_le_mul_of_nonneg_left (supDerivNorm_add_le g f₁ f₂) hδ
    linarith
  neg' f := by
    change supNorm (-f : M → F) + δ * supDerivNorm g (-f : M → F) =
      supNorm (f : M → F) + δ * supDerivNorm g f
    have h1 : supNorm (-f : M → F) = supNorm (f : M → F) := by
      simpa using supNorm_smul (-1) f
    have h2 := supDerivNorm_neg g f
    rw [h1, h2]
  smul' c f := by
    change supNorm (c • (f : M → F)) + δ * supDerivNorm g (c • (f : M → F)) =
      ‖c‖ * (supNorm (f : M → F) + δ * supDerivNorm g f)
    rw [supNorm_smul c f, supDerivNorm_smul g c f, Real.norm_eq_abs]
    ring

/-- The normed group structure on `C^1(M, F)` induced by `riemannianC1Norm g δ`, keeping the
weak Whitney topology. -/
noncomputable abbrev riemannianC1NormedAddCommGroup [CompactSpace M] [LocallyCompactSpace H]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) :
    NormedAddCommGroup C^1⟮I, M; 𝓘(ℝ, F), F⟯ := by
  let _ : Norm C^1⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨riemannianC1Seminorm (F := F) g δ hδ.le⟩
  let core : NormedSpace.Core ℝ C^1⟮I, M; 𝓘(ℝ, F), F⟯ :=
    { norm_nonneg f := apply_nonneg (riemannianC1Seminorm (F := F) g δ hδ.le) f
      norm_smul a f := map_smul_eq_mul (riemannianC1Seminorm (F := F) g δ hδ.le) a f
      norm_triangle f₁ f₂ := map_add_le_add (riemannianC1Seminorm (F := F) g δ hδ.le) f₁ f₂
      norm_eq_zero_iff f := by
        refine ⟨fun hf ↦ ?_,
          fun hf ↦ hf ▸ map_zero (riemannianC1Seminorm (F := F) g δ hδ.le)⟩
        ext m
        have hsup_le : supNorm (f : M → F) ≤ riemannianC1Norm g δ f :=
          le_add_of_nonneg_right (mul_nonneg hδ.le (supDerivNorm_nonneg g f))
        have hsup0 : supNorm (f : M → F) = 0 :=
          le_antisymm (hsup_le.trans hf.le) (supNorm_nonneg f)
        have hm := (norm_le_supNorm f m).trans hsup0.le
        exact norm_le_zero_iff.mp hm }
  refine NormedAddCommGroup.ofCoreReplaceTopology core ?_
  obtain ⟨N, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  have hp_aux : ∀ (n : ℕ∞ω) [IsManifold I n M] (hn : ((1 : ℕ) : ℕ∞ω) = n),
      WithSeminorms fun _ : Unit ↦
        ContMDiffMap.finiteAtlasSeminorm (F := F) (n := n) c K 1 (le_of_eq hn) := by
    intro n _ hn
    subst hn
    exact ContMDiffMap.withSeminorms_finiteAtlasSeminorm (F := F) 1 hK
  have hp : WithSeminorms fun _ : Unit ↦
      ContMDiffMap.finiteAtlasSeminorm (F := F) (n := 1) c K 1 (by simp) := by
    have h0 := hp_aux (1 : ℕ∞ω) Nat.cast_one
    convert h0
  obtain ⟨C₁, _, hC₁⟩ := exists_finiteAtlasSeminorm_le_riemannianC1Norm (F := F) g hδ c K
  obtain ⟨C₂, _, hC₂⟩ := exists_riemannianC1Norm_le_finiteAtlasSeminorm (F := F) g hδ.le c K
    (fun y ↦ (hK y).imp fun _ ⟨hy, hyK⟩ ↦ ⟨hy, interior_subset hyK⟩)
  have hq : WithSeminorms (𝕜 := ℝ) (E := C^1⟮I, M; 𝓘(ℝ, F), F⟯)
      (fun _ : Unit ↦ riemannianC1Seminorm (F := F) g δ hδ.le) := by
    refine hp.congr (Seminorm.IsBounded.of_real fun _ ↦ ⟨{()}, C₂, fun f ↦ ?_⟩)
      (Seminorm.IsBounded.of_real fun _ ↦ ⟨{()}, C₁, fun f ↦ ?_⟩)
    · simp only [LinearMap.id_apply, Finset.sup_singleton]
      exact hC₂ f
    · simp only [LinearMap.id_apply, Finset.sup_singleton]
      exact hC₁ f
  rw [hq.topologicalSpace_eq_iInf, ciInf_unique]

/-- The normed space structure on `C^1(M, F)` for `riemannianC1Norm g δ`. -/
noncomputable abbrev riemannianC1NormedSpace [CompactSpace M] [LocallyCompactSpace H]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) :
    let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
    NormedSpace ℝ C^1⟮I, M; 𝓘(ℝ, F), F⟯ :=
  let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
  { norm_smul_le a f := (map_smul_eq_mul (riemannianC1Seminorm (F := F) g δ hδ.le) a f).le }

/-- Under `riemannianC1NormedAddCommGroup`, the norm of `f` is `riemannianC1Norm g δ f`. -/
theorem norm_riemannianC1 [CompactSpace M] [LocallyCompactSpace H]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) (f : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
    ‖f‖ = riemannianC1Norm g δ f :=
  rfl

/-- Under `riemannianC1NormedAddCommGroup`, `dist f₁ f₂` equals `riemannianC1Dist g δ f₁ f₂`. -/
theorem dist_riemannianC1 [CompactSpace M] [LocallyCompactSpace H]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) (f₁ f₂ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
    dist f₁ f₂ = riemannianC1Dist g δ f₁ f₂ := by
  dsimp only
  let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
  rw [dist_eq_norm, norm_riemannianC1]
  rfl

/-- Completeness of `C^1(M, F)` under `riemannianC1NormedAddCommGroup` on compact manifolds
modelled on a locally compact space when `F` is complete. -/
theorem completeSpace_riemannianC1 [CompactSpace M] [LocallyCompactSpace H]
    [LocallyCompactSpace E] [CompleteSpace F]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) :
    let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
    CompleteSpace C^1⟮I, M; 𝓘(ℝ, F), F⟯ := by
  dsimp only
  let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
  have e : (PseudoMetricSpace.toUniformSpace : UniformSpace C^1⟮I, M; 𝓘(ℝ, F), F⟯) =
      IsTopologicalAddGroup.rightUniformSpace C^1⟮I, M; 𝓘(ℝ, F), F⟯ :=
    IsUniformAddGroup.ext inferInstance isUniformAddGroup_of_addCommGroup rfl
  rw [e]
  exact ContMDiffMap.completeSpace_manifoldWeakWhitney

/-- Closedness of `{f ∈ C^1(M, F) | (∀ m, f m ∈ W) ∧ supDerivNorm g f ≤ R}` for closed `W` in the
weak Whitney topology. -/
theorem isClosed_mapsTo_and_supDerivNorm_le [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    {W : Set F} (hW : IsClosed W) (R : ℝ) :
    IsClosed {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | (∀ m : M, f m ∈ W) ∧ supDerivNorm g f ≤ R} := by
  have h1 : IsClosed {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | ∀ m : M, f m ∈ W} := by
    rw [show {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | ∀ m : M, f m ∈ W} =
        ⋂ m : M, (fun f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ ↦ f m) ⁻¹' W by ext f; simp]
    exact isClosed_iInter fun m ↦
      hW.preimage (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney m)
  have h2 : IsClosed {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | supDerivNorm g f ≤ R} := by
    by_cases hR : 0 ≤ R
    · have heq : {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | supDerivNorm g f ≤ R} =
          ⋂ m : M, (fun f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ ↦ pointwiseDerivNorm g f m) ⁻¹' Set.Iic R := by
        ext f
        simp [supDerivNorm_le_iff g f hR]
      rw [heq]
      refine isClosed_iInter fun m ↦ isClosed_Iic.preimage ?_
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let t := trivializationAt E (TangentSpace I) m
      have hcont_chart : Continuous (fun f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ ↦
          (continuousMultilinearCurryFin1 ℝ E F (ContMDiffMap.chartIteratedFDeriv f m 1 (by simp)
            ⟨extChartAt I m m, mem_extChartAt_target m⟩)).comp
            (t.continuousLinearMapAt ℝ m)) := by
        have hev := (continuous_eval_const
          (⟨extChartAt I m m, mem_extChartAt_target m⟩ : (extChartAt I m).target)).comp
          (ContMDiffMap.continuous_chartIteratedFDeriv (I := I) (M := M) (F := F) (n := 1) m 1
            (by simp))
        exact ((continuousMultilinearCurryFin1 ℝ E F).continuous.comp hev).clm_comp
          continuous_const
      refine hcont_chart.norm.congr fun f ↦ ?_
      congr 1
      ext v
      have hmf := mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm (mem_extChartAt_source m)
        (f.contMDiff.mdifferentiable one_ne_zero m) v
      rw [hmf]
      have hc : ContMDiffMap.chartIteratedFDeriv f m 1 (by simp)
          ⟨extChartAt I m m, mem_extChartAt_target m⟩ =
          iteratedFDerivWithin ℝ 1 ((f : M → F) ∘ (extChartAt I m).symm)
            (extChartAt I m).target (extChartAt I m m) :=
        ContMDiffMap.chartIteratedFDeriv_self_target_apply f m 1 (by simp)
          ⟨extChartAt I m m, mem_extChartAt_target m⟩
      simp only [ContinuousLinearMap.comp_apply]
      rw [hc, continuousMultilinearCurryFin1_apply,
        iteratedFDerivWithin_one_apply
          (uniqueDiffOn_extChartAt_target m _ (mem_extChartAt_target m))]
      rfl
    · have hempty : {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | supDerivNorm g f ≤ R} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.mp hR) (supDerivNorm_nonneg g f)
      rw [hempty]
      exact isClosed_empty
  exact h1.inter h2

/-- Completeness of the closed invariant subset
`{f ∈ C^1(M, F) | (∀ m, f m ∈ W) ∧ supDerivNorm g f ≤ R}` under the Riemannian `C^1` metric. -/
theorem completeSpace_sub_mapsTo_and_supDerivNorm_le [CompactSpace M] [LocallyCompactSpace H]
    [LocallyCompactSpace E] [CompleteSpace F]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M ↦ TangentSpace I x))
    (δ : ℝ) (hδ : 0 < δ) {W : Set F} (hW : IsClosed W) (R : ℝ) :
    let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
    CompleteSpace {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | (∀ m : M, f m ∈ W) ∧ supDerivNorm g f ≤ R} := by
  dsimp only
  let _ := riemannianC1NormedAddCommGroup (F := F) g δ hδ
  have _ : CompleteSpace C^1⟮I, M; 𝓘(ℝ, F), F⟯ := completeSpace_riemannianC1 (F := F) g δ hδ
  exact (isClosed_mapsTo_and_supDerivNorm_le g hW R).completeSpace_coe

end RiemannianC1Space

end Papers.arxiv_2108_05024
