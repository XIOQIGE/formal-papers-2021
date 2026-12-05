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

public import Papers.arxiv_2108_05024.RiemannianC1Space
public import Papers.arxiv_2108_05024.SpectralRadius

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2108_05024.DifferentiableGS
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Non-Compact `C^1` Regularity of Linear Generalized Synchronizations and Chart Bounds

This file develops local Riemannian chart-trivialization bounds, tangent-map iterate estimates,
and the `r = 1` case of Proposition 2.3(ii) (`RC21.tex:241-245`) on arbitrary (possibly
non-compact) finite-dimensional boundaryless manifolds for Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`):

1. **Block-geometric summability and diffeomorphism iterates**:
   - `summable_pow_div`: summability of `j \mapsto r^{j / k}` for `0 \le r < 1` and `0 < k`.
   - `coe_diffeomorph_zpow_neg_eq_iterate_symm`: identification of `\phi^{-(j : \mathbb{Z})}`
     with `\phi^{-1^[j]}`.
2. **Chart-trivialization and tangent-map iterate bounds**:
   - `fderivWithin_extChartAt_self_apply_eq`: coordinate differential of a self-map expressed via
     `mfderiv`, `symmL`, and `continuousLinearMapAt`.
   - `pointwiseTangentMapNorm_comp_le`, `pointwiseTangentMapNorm_iterate_le`: pointwise
     submultiplicativity of `pointwiseTangentMapNorm` along compositions and iterates.
   - `exists_bound_symmL_trivializationAt_on_isCompact`,
     `exists_bound_continuousLinearMapAt_on_isCompact`: uniform operator-norm bounds for tangent
     chart trivializations over compact coordinate sets.
3. **Un-repaired Proposition 2.3(ii) (`r = 1`, non-compact `M`)**:
   - `linearGS_contMDiff_one_of_spectralRadius_lt_one`: `C^1` regularity and termwise manifold
     derivative series for `linearGS A C \phi \omega` under global bounds on `\omega`,
     `\|D\omega\|`, `\|T\phi^{-1}\|`, and `\|A^{k_1}\| L_{k_1} < 1`.

## Main declarations

* `summable_pow_div`, `coe_diffeomorph_zpow_neg_eq_iterate_symm`.
* `fderivWithin_extChartAt_self_apply_eq`, `pointwiseTangentMapNorm_comp_le`,
  `pointwiseTangentMapNorm_iterate_le`.
* `exists_bound_symmL_trivializationAt_on_isCompact`,
  `exists_bound_continuousLinearMapAt_on_isCompact`.
* `linearGS_contMDiff_one_of_spectralRadius_lt_one`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:241-245`, `generalized synch with spectral radius` part (ii), `r = 1`):
    `linearGS_contMDiff_one_of_spectralRadius_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle Manifold NNReal

section Helpers

/-- Block-geometric summability of `j \mapsto r^{j / k}` for `0 \le r < 1` and `0 < k`. -/
theorem summable_pow_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ} (hk : 0 < k) :
    Summable (fun j : ℕ ↦ r ^ (j / k)) := by
  have hblock : ∀ M : ℕ,
      ∑ j ∈ Finset.range (M * k), r ^ (j / k) = (k : ℝ) * ∑ m ∈ Finset.range M, r ^ m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∑ s ∈ Finset.range k, r ^ ((M * k + s) / k) =
          ∑ _s ∈ Finset.range k, r ^ M := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s < k := Finset.mem_range.mp hs
        rw [Nat.add_comm (M * k) s, Nat.mul_comm M k, Nat.add_mul_div_left s M hk,
          Nat.div_eq_of_lt hs', zero_add]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  refine summable_of_sum_range_le (c := (k : ℝ) * ∑' m : ℕ, r ^ m)
    (fun j ↦ pow_nonneg hr0 _) fun n ↦ ?_
  have hn : n ≤ (n / k + 1) * k := by
    calc n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
      _ ≤ k * (n / k) + k := Nat.add_le_add_left (Nat.mod_lt n hk).le _
      _ = (n / k + 1) * k := by ring
  calc ∑ j ∈ Finset.range n, r ^ (j / k)
      ≤ ∑ j ∈ Finset.range ((n / k + 1) * k), r ^ (j / k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ ↦ pow_nonneg hr0 _
    _ = (k : ℝ) * ∑ m ∈ Finset.range (n / k + 1), r ^ m := hblock (n / k + 1)
    _ ≤ (k : ℝ) * ∑' m : ℕ, r ^ m :=
        mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _) (by positivity)

/-- Identification of the negative integer power `\phi^{-(j : \mathbb{Z})}` of a diffeomorphism
with the `j`-fold iterate `\phi^{-1^[j]}`. -/
theorem coe_diffeomorph_zpow_neg_eq_iterate_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (φ : M ≃ₘ^r⟮I, I⟯ M) (j : ℕ) :
    (fun m : M ↦ (φ.toEquiv ^ (-(j : ℤ))) m) = (φ.symm^[j]) := by
  ext m
  induction j generalizing m with
  | zero => simp
  | succ k ih =>
    have hk : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by push_cast; ring
    rw [hk, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Function.iterate_succ_apply]
    exact ih (φ.symm m)

end Helpers

section ChartBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {r_g : WithTop ℕ∞}

/-- Coordinate differential of a manifold self-map `\phi` expressed via `mfderiv` and the tangent
chart trivializations `symmL` and `continuousLinearMapAt`. -/
theorem fderivWithin_extChartAt_self_apply_eq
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

/-- Pointwise submultiplicativity `\|T_m(\phi_1 \circ \phi_2)\| \le \|T_{\phi_2(m)}\phi_1\| \cdot
\|T_m \phi_2\|`. -/
theorem pointwiseTangentMapNorm_comp_le
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    {φ₁ φ₂ : M → M} {m : M}
    (h₁ : MDifferentiableAt I I φ₁ (φ₂ m)) (h₂ : MDifferentiableAt I I φ₂ m) :
    pointwiseTangentMapNorm g (φ₁ ∘ φ₂) m ≤
      pointwiseTangentMapNorm g φ₁ (φ₂ m) * pointwiseTangentMapNorm g φ₂ m := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [pointwiseTangentMapNorm_def, mfderiv_comp m h₁ h₂]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Pointwise tangent-map bound for iterates: if `\|T_m \psi\| \le L` everywhere, then
`\|T_m(\psi^k)\| \le L^k` everywhere. -/
theorem pointwiseTangentMapNorm_iterate_le
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    {ψ : M → M} (hψ : ContMDiff I I 1 ψ) {L : ℝ} (hL0 : 0 ≤ L)
    (hψ_bd : ∀ m : M, pointwiseTangentMapNorm g ψ m ≤ L) :
    ∀ (k : ℕ) (m : M), pointwiseTangentMapNorm g (ψ^[k]) m ≤ L ^ k := by
  intro k
  induction k with
  | zero =>
    intro m
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    simpa [pointwiseTangentMapNorm_def, mfderiv_id] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := TangentSpace I m))
  | succ k ih =>
    intro m
    rw [Function.iterate_succ', pow_succ']
    have hk_cd : ContMDiff I I 1 (ψ^[k]) := by
      clear ih
      induction k with
      | zero => exact contMDiff_id
      | succ n ihn =>
        rw [Function.iterate_succ']
        exact hψ.comp ihn
    refine (pointwiseTangentMapNorm_comp_le g (hψ.mdifferentiable one_ne_zero _)
      (hk_cd.mdifferentiable one_ne_zero m)).trans ?_
    exact mul_le_mul (hψ_bd _) (ih m) (pointwiseTangentMapNorm_nonneg g _ m) hL0

/-- Uniform Riemannian operator-norm bound on `symmL` over a compact subset `K` of an extended
chart target. -/
theorem exists_bound_symmL_trivializationAt_on_isCompact
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (c : M) {K : Set E} (hK : IsCompact K) (hK_sub : K ⊆ (extChartAt I c).target) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∃ B > 0, ∀ z ∈ K,
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ ((extChartAt I c).symm z)‖ ≤ B := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r_g)
  let K_M : Set M := (extChartAt I c).symm '' K
  have hK_M : IsCompact K_M :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hK_sub)
  have hp : ∃ B > 0, ∀ y ∈ K_M, ‖(trivializationAt E (TangentSpace I) c).symmL ℝ y‖ ≤ B := by
    refine hK_M.induction_on ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
      (fun _ _ hst ⟨B, hB, ht⟩ ↦ ⟨B, hB, fun y hy ↦ ht y (hst hy)⟩)
      (fun _ _ ⟨B₁, hB₁, hs⟩ ⟨B₂, hB₂, ht⟩ ↦ ⟨max B₁ B₂, lt_max_of_lt_left hB₁,
        fun y hy ↦ hy.elim (fun h ↦ (hs y h).trans (le_max_left _ _))
          (fun h ↦ (ht y h).trans (le_max_right _ _))⟩) fun y₀ hy₀ ↦ ?_
    obtain ⟨z₀, hz₀, hy₀_eq⟩ := hy₀
    have hy₀_src : y₀ ∈ (extChartAt I c).source :=
      hy₀_eq ▸ (extChartAt I c).map_target (hK_sub hz₀)
    have hy₀_chart : y₀ ∈ (chartAt H c).source := by simpa [extChartAt_source] using hy₀_src
    obtain ⟨C₁, hC₁, hsymm⟩ :=
      eventually_norm_symmL_trivializationAt_lt E (fun w : M ↦ TangentSpace I w) y₀
    have hcc : ContinuousAt (tangentCoordChange I c y₀) y₀ :=
      (continuousOn_tangentCoordChange c y₀).continuousAt
        (((isOpen_extChartAt_source c).inter (isOpen_extChartAt_source y₀)).mem_nhds
          ⟨hy₀_src, mem_extChartAt_source y₀⟩)
    have hcc_bd : ∀ᶠ y in 𝓝 y₀,
        ‖tangentCoordChange I c y₀ y‖ < ‖tangentCoordChange I c y₀ y₀‖ + 1 :=
      (hcc.norm).eventually (gt_mem_nhds (lt_add_one _))
    have hch_c : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H c).source :=
      (chartAt H c).open_source.mem_nhds hy₀_chart
    have hch_y₀ : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H y₀).source := chart_source_mem_nhds H y₀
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
              (‖tangentCoordChange I c y₀ y‖ * ‖u‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ C₁ * ((‖tangentCoordChange I c y₀ y₀‖ + 1) * ‖u‖) :=
            mul_le_mul hy1.le (mul_le_mul_of_nonneg_right hy2.le (norm_nonneg _))
              (by positivity) hC₁.le
        _ = C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1) * ‖u‖ := by ring
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp hev
    exact ⟨K_M ∩ U, inter_mem_nhdsWithin K_M (hU_open.mem_nhds hyU),
      C₁ * (‖tangentCoordChange I c y₀ y₀‖ + 1), by positivity, fun y hy ↦ hU_sub hy.2⟩
  obtain ⟨B, hB, hbd⟩ := hp
  exact ⟨B, hB, fun z hz ↦ hbd _ ⟨z, hz, rfl⟩⟩

/-- Uniform Riemannian operator-norm bound on `continuousLinearMapAt` over a compact subset `K` of
an extended chart target. -/
theorem exists_bound_continuousLinearMapAt_on_isCompact
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (c : M) {K : Set E} (hK : IsCompact K) (hK_sub : K ⊆ (extChartAt I c).target) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∃ B > 0, ∀ z ∈ K,
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ
        ((extChartAt I c).symm z)‖ ≤ B := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := r_g)
  let K_M : Set M := (extChartAt I c).symm '' K
  have hK_M : IsCompact K_M :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hK_sub)
  have hp : ∃ B > 0, ∀ y ∈ K_M,
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y‖ ≤ B := by
    refine hK_M.induction_on ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
      (fun _ _ hst ⟨B, hB, ht⟩ ↦ ⟨B, hB, fun y hy ↦ ht y (hst hy)⟩)
      (fun _ _ ⟨B₁, hB₁, hs⟩ ⟨B₂, hB₂, ht⟩ ↦ ⟨max B₁ B₂, lt_max_of_lt_left hB₁,
        fun y hy ↦ hy.elim (fun h ↦ (hs y h).trans (le_max_left _ _))
          (fun h ↦ (ht y h).trans (le_max_right _ _))⟩) fun y₀ hy₀ ↦ ?_
    obtain ⟨z₀, hz₀, hy₀_eq⟩ := hy₀
    have hy₀_src : y₀ ∈ (extChartAt I c).source :=
      hy₀_eq ▸ (extChartAt I c).map_target (hK_sub hz₀)
    have hy₀_chart : y₀ ∈ (chartAt H c).source := by simpa [extChartAt_source] using hy₀_src
    obtain ⟨C₁, hC₁, hclm⟩ :=
      eventually_norm_trivializationAt_lt E (fun w : M ↦ TangentSpace I w) y₀
    have hcc : ContinuousAt (tangentCoordChange I y₀ c) y₀ :=
      (continuousOn_tangentCoordChange y₀ c).continuousAt
        (((isOpen_extChartAt_source y₀).inter (isOpen_extChartAt_source c)).mem_nhds
          ⟨mem_extChartAt_source y₀, hy₀_src⟩)
    have hcc_bd : ∀ᶠ y in 𝓝 y₀,
        ‖tangentCoordChange I y₀ c y‖ < ‖tangentCoordChange I y₀ c y₀‖ + 1 :=
      (hcc.norm).eventually (gt_mem_nhds (lt_add_one _))
    have hch_c : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H c).source :=
      (chartAt H c).open_source.mem_nhds hy₀_chart
    have hch_y₀ : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H y₀).source := chart_source_mem_nhds H y₀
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
              (‖(trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y‖ * ‖v‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (‖tangentCoordChange I y₀ c y₀‖ + 1) * (C₁ * ‖v‖) :=
            mul_le_mul hy2.le (mul_le_mul_of_nonneg_right hy1.le (norm_nonneg _))
              (by positivity) (by positivity)
        _ = (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁ * ‖v‖ := by ring
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp hev
    exact ⟨K_M ∩ U, inter_mem_nhdsWithin K_M (hU_open.mem_nhds hyU),
      (‖tangentCoordChange I y₀ c y₀‖ + 1) * C₁, by positivity, fun y hy ↦ hU_sub hy.2⟩
  obtain ⟨B, hB, hbd⟩ := hp
  exact ⟨B, hB, fun z hz ↦ hbd _ ⟨z, hz, rfl⟩⟩

end ChartBounds

section NonCompactC1

/-- **Proposition 2.3(ii) (`r = 1`, possibly non-compact `M`, `RC21.tex:241-245`).**
On an arbitrary (not necessarily compact) finite-dimensional boundaryless manifold `M` equipped with
a Riemannian metric `g`, if `\rho(A) < 1`, `\omega \in C^1(M, \mathbb{R})` is bounded with
globally bounded derivative `\|D\omega(m)\| \le K_{D\omega}`, `\|T_m \phi^{-1}\| \le L_\phi`,
and `\|A^{k_1}\| L_{k_1} < 1` with `\|T_m \phi^{-k_1}\| \le L_{k_1}`, then
`linearGS A C \phi \omega` is `C^1` and its manifold derivative is the convergent termwise
series. -/
theorem linearGS_contMDiff_one_of_spectralRadius_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {r_g r_φ : WithTop ℕ∞} {N : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (hr_φ : 1 ≤ r_φ) (φ : M ≃ₘ^r_φ⟮I, I⟯ M)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (ω : M → ℝ) (hω_cd : ContMDiff I 𝓘(ℝ) 1 ω)
    (hω_bdd : BddAbove (Set.range fun m : M ↦ ‖ω m‖))
    {K_Dω : ℝ} (hω_deriv : ∀ m : M, pointwiseDerivNorm g ω m ≤ K_Dω)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {L_φ : ℝ} (hφ_tan : ∀ m : M, pointwiseTangentMapNorm g φ.symm m ≤ L_φ)
    (k₁ : ℕ) (hk₁ : 0 < k₁) {L_k₁ : ℝ}
    (hφ_k₁ : ∀ m : M, pointwiseTangentMapNorm g (φ.symm^[k₁]) m ≤ L_k₁)
    (hcontract : ‖matrixCLM A ^ k₁‖ * L_k₁ < 1) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) ∧
      ∀ (x : M) (v : TangentSpace I x),
        HasSum (fun j : ℕ ↦
          mvfderiv I (fun m ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) x v)
          (mvfderiv I (linearGS A C φ ω) x v) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  obtain ⟨m₀⟩ := hM
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hKD0 : 0 ≤ K_Dω := (pointwiseDerivNorm_nonneg g ω m₀).trans (hω_deriv m₀)
  have hLφ0 : 0 ≤ L_φ := (pointwiseTangentMapNorm_nonneg g φ.symm m₀).trans (hφ_tan m₀)
  have hLk0 : 0 ≤ L_k₁ := (pointwiseTangentMapNorm_nonneg g (φ.symm^[k₁]) m₀).trans (hφ_k₁ m₀)
  have hiter_cm : ∀ j : ℕ, ContMDiff I I 1 (φ.symm^[j]) := fun j ↦ by
    induction j with
    | zero => exact contMDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (φ.symm.contMDiff.of_le hr_φ).comp ih
  let T : ℕ → M → EuclideanSpace ℝ (Fin N) :=
    fun j m ↦ ω ((φ.symm^[j]) m) • (matrixCLM A ^ j) C
  have hT_eq : ∀ j : ℕ,
      (fun m : M ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) = T j := fun j ↦ by
    ext m i
    rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ j) m]
  have hT_cm : ∀ j : ℕ, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (T j) := fun j ↦
    (hω_cd.comp (hiter_cm j)).smul contMDiff_const
  have hgs_cont : Continuous (linearGS A C φ ω) :=
    (linearGS_continuous_of_spectralRadius_lt_one φ A C ω hω_cd.continuous hω_bdd hρ).2.1
  have hgs_sum : ∀ m : M, Summable (fun j : ℕ ↦ T j m) := fun m ↦
    (linearGS_summable_of_spectralRadius_lt_one A C φ ω hρ hω_bdd m).congr
      (fun j ↦ congrFun (hT_eq j) m)
  have hgs_eq : linearGS A C φ ω = fun m : M ↦ ∑' j : ℕ, T j m := by
    ext m i
    rw [linearGS_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i)
      (tsum_congr fun j ↦ congrFun (hT_eq j) m)
  obtain ⟨hKA0, hKA⟩ := norm_matrixCLM_pow_le_block A hk₁
  let K_A : ℝ := (Finset.range k₁).sup' ⟨0, Finset.mem_range.mpr hk₁⟩
    fun s ↦ ‖matrixCLM A ^ s‖
  let K_T : ℝ := (Finset.range k₁).sup' ⟨0, Finset.mem_range.mpr hk₁⟩ fun s ↦ L_φ ^ s
  have hKT0 : 0 ≤ K_T :=
    le_trans (pow_nonneg hLφ0 0) (Finset.le_sup' (fun s ↦ L_φ ^ s) (Finset.mem_range.mpr hk₁))
  have hT_tan : ∀ (j : ℕ) (m : M),
      pointwiseTangentMapNorm g (φ.symm^[j]) m ≤ L_k₁ ^ (j / k₁) * K_T := by
    intro j m
    have hdiv : (φ.symm^[j]) = ((φ.symm^[k₁])^[j / k₁]) ∘ (φ.symm^[j % k₁]) := by
      rw [← Function.iterate_mul, ← Function.iterate_add, Nat.div_add_mod]
    have hmul_cd : ContMDiff I I 1 ((φ.symm^[k₁])^[j / k₁]) := by
      rw [← Function.iterate_mul]
      exact hiter_cm (k₁ * (j / k₁))
    rw [hdiv]
    refine (pointwiseTangentMapNorm_comp_le g
      (hmul_cd.mdifferentiable one_ne_zero _)
      ((hiter_cm (j % k₁)).mdifferentiable one_ne_zero m)).trans ?_
    have h1 := pointwiseTangentMapNorm_iterate_le g (hiter_cm k₁) hLk0 hφ_k₁ (j / k₁)
      ((φ.symm^[j % k₁]) m)
    have h2 : pointwiseTangentMapNorm g (φ.symm^[j % k₁]) m ≤ K_T :=
      (pointwiseTangentMapNorm_iterate_le g (φ.symm.contMDiff.of_le hr_φ) hLφ0 hφ_tan
        (j % k₁) m).trans
        (Finset.le_sup' (fun s ↦ L_φ ^ s) (Finset.mem_range.mpr (Nat.mod_lt j hk₁)))
    exact mul_le_mul h1 h2 (pointwiseTangentMapNorm_nonneg g _ m) (pow_nonneg hLk0 _)
  have hT_deriv : ∀ (j : ℕ) (m : M),
      pointwiseDerivNorm g (T j) m ≤
        (K_A * ‖C‖ * K_Dω * K_T) * (‖matrixCLM A ^ k₁‖ * L_k₁) ^ (j / k₁) := by
    intro j m
    let L_j : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((matrixCLM A ^ j) C)
    have hL_j : ‖L_j‖ ≤ ‖(matrixCLM A ^ j) C‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
      simp [L_j, norm_smul, mul_comm]
    have hTj_comp : T j = L_j ∘ (ω ∘ (φ.symm^[j])) := rfl
    rw [pointwiseDerivNorm_def, hTj_comp]
    have hωφ : MDifferentiableAt I 𝓘(ℝ) (ω ∘ (φ.symm^[j])) m :=
      (hω_cd.mdifferentiable one_ne_zero _).comp m ((hiter_cm j).mdifferentiable one_ne_zero m)
    have hcomp1 : mvfderiv I (L_j ∘ (ω ∘ (φ.symm^[j]))) m =
        L_j.comp (mvfderiv I (ω ∘ (φ.symm^[j])) m) :=
      ContinuousLinearMap.ext fun v ↦ L_j.mvfderiv_comp_apply hωφ v
    have hcomp2 : mvfderiv I (ω ∘ (φ.symm^[j])) m =
        (mvfderiv I ω ((φ.symm^[j]) m)).comp (mfderiv I I (φ.symm^[j]) m) :=
      ContinuousLinearMap.ext fun v ↦
        mvfderiv_comp_apply m (hω_cd.mdifferentiable one_ne_zero _)
          ((hiter_cm j).mdifferentiable one_ne_zero m) v
    rw [hcomp1, hcomp2]
    calc ‖L_j.comp ((mvfderiv I ω ((φ.symm^[j]) m)).comp (mfderiv I I (φ.symm^[j]) m))‖
        ≤ ‖L_j‖ * ‖(mvfderiv I ω ((φ.symm^[j]) m)).comp (mfderiv I I (φ.symm^[j]) m)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(matrixCLM A ^ j) C‖ *
            (pointwiseDerivNorm g ω ((φ.symm^[j]) m) * pointwiseTangentMapNorm g (φ.symm^[j]) m) :=
          mul_le_mul hL_j (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ (‖matrixCLM A ^ j‖ * ‖C‖) * (K_Dω * (L_k₁ ^ (j / k₁) * K_T)) := by
          refine mul_le_mul ((matrixCLM A ^ j).le_opNorm C) ?_
            (mul_nonneg (pointwiseDerivNorm_nonneg _ _ _) (pointwiseTangentMapNorm_nonneg _ _ _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg C))
          exact mul_le_mul (hω_deriv _) (hT_tan j m)
            (pointwiseTangentMapNorm_nonneg g _ m) hKD0
      _ ≤ ((‖matrixCLM A ^ k₁‖ ^ (j / k₁) * K_A) * ‖C‖) * (K_Dω * (L_k₁ ^ (j / k₁) * K_T)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (hKA j) (norm_nonneg C)) le_rfl
            (mul_nonneg hKD0 (mul_nonneg (pow_nonneg hLk0 _) hKT0)) (by positivity)
      _ = (K_A * ‖C‖ * K_Dω * K_T) * (‖matrixCLM A ^ k₁‖ * L_k₁) ^ (j / k₁) := by
          rw [mul_pow]; ring
  have hκ0 : 0 ≤ ‖matrixCLM A ^ k₁‖ * L_k₁ := mul_nonneg (norm_nonneg _) hLk0
  have hloc : ∀ x₀ : M, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) x₀ ∧
      ∀ v : TangentSpace I x₀,
        HasSum (fun j : ℕ ↦ mvfderiv I (T j) x₀ v) (mvfderiv I (linearGS A C φ ω) x₀ v) := by
    intro x₀
    let z₀ : E := extChartAt I x₀ x₀
    have hz₀ : z₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_extChartAt_target x₀).mem_nhds hz₀)
    obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_bound_symmL_trivializationAt_on_isCompact g x₀
      (isCompact_closedBall z₀ δ) hball_sub
    let U : Set E := ball z₀ δ
    have hU_open : IsOpen U := isOpen_ball
    have hU_pre : IsPreconnected U := (convex_ball z₀ δ).isPreconnected
    have hU_sub : U ⊆ (extChartAt I x₀).target := ball_subset_closedBall.trans hball_sub
    let F_j : ℕ → E → EuclideanSpace ℝ (Fin N) := fun j ↦ T j ∘ (extChartAt I x₀).symm
    let F'_j : ℕ → E → E →L[ℝ] EuclideanSpace ℝ (Fin N) := fun j z ↦ fderiv ℝ (F_j j) z
    have hFj_cd : ∀ j : ℕ, ContDiffOn ℝ 1 (F_j j) (extChartAt I x₀).target := fun j ↦
      ((hT_cm j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    have hFj_diff : ∀ (j : ℕ) (z : E), z ∈ U → HasFDerivAt (F_j j) (F'_j j z) z := fun j z hz ↦
      (((hFj_cd j).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hU_sub hz))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hFj_cont : ∀ j : ℕ, ContinuousOn (F'_j j) U := fun j ↦ by
      have hcw := (hFj_cd j).continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x₀) le_rfl
      refine (hcw.mono hU_sub).congr fun z hz ↦ ?_
      exact (fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds (hU_sub hz))).symm
    let u : ℕ → ℝ := fun j ↦
      (B₀ * (K_A * ‖C‖ * K_Dω * K_T)) * (‖matrixCLM A ^ k₁‖ * L_k₁) ^ (j / k₁)
    have hu_sum : Summable u := (summable_pow_div hκ0 hcontract hk₁).mul_left _
    have hFj_bd : ∀ (j : ℕ) (z : E), z ∈ U → ‖F'_j j z‖ ≤ u j := by
      intro j z hz
      have hz_tgt : z ∈ (extChartAt I x₀).target := hU_sub hz
      have hz_cb : z ∈ closedBall z₀ δ := ball_subset_closedBall hz
      let y : M := (extChartAt I x₀).symm z
      have hy_src : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz_tgt
      have hzy : extChartAt I x₀ y = z := (extChartAt I x₀).right_inv hz_tgt
      have hfd_eq : F'_j j z = fderivWithin ℝ (F_j j) (extChartAt I x₀).target z :=
        (fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hz_tgt)).symm
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [hfd_eq, ← hzy, fderivWithin_comp_extChartAt_symm_apply_eq hy_src
        ((hT_cm j).mdifferentiable one_ne_zero y) v]
      have hsymm_bd : ‖(trivializationAt E (TangentSpace I) x₀).symmL ℝ y v‖ ≤ B₀ * ‖v‖ :=
        (((trivializationAt E (TangentSpace I) x₀).symmL ℝ y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hB₀ z hz_cb) (norm_nonneg v))
      calc ‖mvfderiv I (T j) y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y v)‖
          ≤ pointwiseDerivNorm g (T j) y *
              ‖(trivializationAt E (TangentSpace I) x₀).symmL ℝ y v‖ :=
            (mvfderiv I (T j) y).le_opNorm _
        _ ≤ ((K_A * ‖C‖ * K_Dω * K_T) * (‖matrixCLM A ^ k₁‖ * L_k₁) ^ (j / k₁)) *
              (B₀ * ‖v‖) :=
            mul_le_mul (hT_deriv j y) hsymm_bd (norm_nonneg _) (by positivity)
        _ = u j * ‖v‖ := by dsimp only [u]; ring
    have hz₀_U : z₀ ∈ U := mem_ball_self hδ_pos
    have hf0 : Summable (fun j : ℕ ↦ F_j j z₀) := by
      simpa [F_j, z₀, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using hgs_sum x₀
    have hhasFDeriv : ∀ z ∈ U,
        HasFDerivAt (fun w ↦ ∑' j : ℕ, F_j j w) (∑' j : ℕ, F'_j j z) z :=
      fun z hz ↦ hasFDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_pre hFj_diff hFj_bd hz₀_U
        hf0 hz
    have hF_eq : (fun w ↦ ∑' j : ℕ, F_j j w) = linearGS A C φ ω ∘ (extChartAt I x₀).symm := by
      ext w i
      simp [F_j, hgs_eq]
    have hhasFDeriv' : ∀ z ∈ U,
        HasFDerivAt (linearGS A C φ ω ∘ (extChartAt I x₀).symm) (∑' j : ℕ, F'_j j z) z := by
      simpa only [hF_eq] using hhasFDeriv
    have hcont_sum : ContinuousOn (fun z ↦ ∑' j : ℕ, F'_j j z) U :=
      continuousOn_tsum hFj_cont hu_sum hFj_bd
    have hcd_chart : ContDiffAt ℝ 1 (linearGS A C φ ω ∘ (extChartAt I x₀).symm) z₀ :=
      contDiffAt_one_iff.mpr ⟨_, U, Metric.ball_mem_nhds z₀ hδ_pos, hcont_sum, hhasFDeriv'⟩
    have hcm_at : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) x₀ := by
      rw [contMDiffAt_iff]
      refine ⟨hgs_cont.continuousAt, ?_⟩
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
        I.range_eq_univ, contDiffWithinAt_univ] using hcd_chart
    refine ⟨hcm_at, fun v ↦ ?_⟩
    have hsum_F' : Summable (fun j : ℕ ↦ F'_j j z₀) :=
      Summable.of_norm_bounded hu_sum fun j ↦ hFj_bd j z₀ hz₀_U
    have hhas_sum_F' : HasSum (fun j : ℕ ↦ F'_j j z₀)
        (fderiv ℝ (linearGS A C φ ω ∘ (extChartAt I x₀).symm) z₀) := by
      rw [(hhasFDeriv' z₀ hz₀_U).fderiv]
      exact hsum_F'.hasSum
    let u₀ : E := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ v
    have hhas_eval := hhas_sum_F'.map (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) u₀)
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) u₀).continuous
    have heval_j : ∀ j : ℕ,
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) u₀) (F'_j j z₀) =
          mvfderiv I (T j) x₀ v := fun j ↦ by
      change F'_j j z₀ u₀ = mvfderiv I (T j) x₀ v
      rw [mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm (mem_extChartAt_source x₀)
        ((hT_cm j).mdifferentiable one_ne_zero x₀) v]
      dsimp only [F'_j, u₀]
      rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hz₀)]
    have heval_gs :
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) u₀)
            (fderiv ℝ (linearGS A C φ ω ∘ (extChartAt I x₀).symm) z₀) =
          mvfderiv I (linearGS A C φ ω) x₀ v := by
      change fderiv ℝ (linearGS A C φ ω ∘ (extChartAt I x₀).symm) z₀ u₀ =
        mvfderiv I (linearGS A C φ ω) x₀ v
      rw [mvfderiv_apply_eq_fderivWithin_comp_extChartAt_symm (mem_extChartAt_source x₀)
        (hcm_at.mdifferentiableAt one_ne_zero) v]
      dsimp only [u₀]
      rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hz₀)]
    rw [heval_gs] at hhas_eval
    exact hhas_eval.congr_fun fun j ↦ (heval_j j).symm
  refine ⟨fun x₀ ↦ (hloc x₀).1, fun x₀ v ↦ ?_⟩
  simpa only [hT_eq] using (hloc x₀).2 v

end NonCompactC1

end Papers.arxiv_2108_05024
