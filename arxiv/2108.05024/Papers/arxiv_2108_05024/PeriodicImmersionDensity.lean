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

public import Papers.arxiv_2108_05024.HigherOrderGS
public import Papers.arxiv_2108_05024.PeriodicImmersion
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2108_05024.EmbeddingsSubmersion
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Periodic-Point Immersion Density for Linear Reservoir Systems

This file formalizes Step 1 of the generic immersion theorem for linear reservoir systems in
Grigoryeva, Hart, and Ortega (*Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`) under standard Lean axioms:

1. **Localized bump functions with prescribed differential**:
   - `exists_linear_bump_with_mvfderiv`: constructs a `C^2` real-valued bump supported inside a
     given open neighborhood of `x` with any prescribed covector `mvfderiv I ψ x = α`.
2. **Openness of the immersion locus**:
   - `isOpen_setOf_injective_mfderiv`: for any `C^2` map `f : M → ℝ^N`, the set of points where
     `mfderiv` is injective is open in `M`.
3. **Perturbation to immersivity on an open neighborhood of all periodic points**:
   - `exists_periodic_immersion_perturbation`: under the periodic-point hypotheses of Theorem 3.1,
     every weak-Whitney neighborhood of any `ω₀ ∈ C^2(M, ℝ)` contains an observation `ω₁` whose
     generalized synchronization `Θ ω₁` has injective differential on an open set `V_per`
     containing `periodicPoints φ`.

## Main declarations

* `exists_linear_bump_with_mvfderiv`
* `isOpen_setOf_injective_mfderiv`
* `exists_periodic_immersion_perturbation`

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 3 (`RC21.tex:388-445`, Step 1 of `linear GS is an immersion`):
    `exists_linear_bump_with_mvfderiv`, `isOpen_setOf_injective_mfderiv`,
    `exists_periodic_immersion_perturbation`.
-/

public section

namespace Papers.arxiv_2108_05024

open Filter Function Manifold Metric Set Topology
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

/-! ### 1. Localized `C^2` Bump Functions with Prescribed Differential -/

section LinearBump

/-- Given a point `x` in a finite-dimensional Hausdorff boundaryless `C^2` manifold `M`, an open
neighborhood `O` of `x`, and a continuous linear functional `\alpha : T_x M →L[ℝ] ℝ`, there
exists a `C^2` function `\psi` supported inside `O` with `mvfderiv I \psi x = \alpha`. -/
theorem exists_linear_bump_with_mvfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (x : M) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      tsupport (ψ : M → ℝ) ⊆ O ∧ mvfderiv I ψ x = α := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  set φ_c := extChartAt I x
  set w₀ : E := φ_c x
  have hopen_tgt : IsOpen (φ_c.target ∩ φ_c.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have hmem_tgt : w₀ ∈ φ_c.target ∩ φ_c.symm ⁻¹' O :=
    ⟨mem_extChartAt_target x, by simpa [φ_c, w₀, extChartAt_to_inv] using hxO⟩
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopen_tgt.mem_nhds hmem_tgt)
  let b : ContDiffBump w₀ := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let L : E →L[ℝ] ℝ := α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let w : E → ℝ := fun z ↦ b z * L (z - w₀)
  have hw_cd : ContDiff ℝ (2 : WithTop ℕ∞) w :=
    ((b.contDiff (n := (2 : ℕ∞))).of_le (by norm_num)).mul
      (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hw_supp_sub : tsupport w ⊆ tsupport b :=
    closure_minimal ((Function.support_mul_subset_left b _).trans (subset_tsupport b))
      (isClosed_tsupport b)
  have hw_csupp : HasCompactSupport w := b.hasCompactSupport.mul_right
  have hw_tsupp_tgt : tsupport w ⊆ φ_c.target :=
    hw_supp_sub.trans (by rw [b.tsupport_eq]; exact fun z hz ↦ (hR_sub hz).1)
  obtain ⟨ψ₀, hψ₀_cmd, _, hψ₀_supp, hψ₀_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := (2 : WithTop ℕ∞))
      (c := x) hw_cd hw_csupp hw_tsupp_tgt
  let ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨ψ₀, hψ₀_cmd⟩
  have hψ_tsupp : tsupport (ψ : M → ℝ) ⊆ O := by
    refine hψ₀_supp.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzb : z ∈ closedBall w₀ R := by
      rw [← b.tsupport_eq]
      exact hw_supp_sub hz
    exact (hR_sub hzb).2
  let V : Set M := φ_c.source ∩ φ_c ⁻¹' Metric.ball w₀ (R / 2)
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hxV : x ∈ V := ⟨mem_extChartAt_source x, mem_ball_self (half_pos hR_pos)⟩
  have hev : (ψ : M → ℝ) =ᶠ[𝓝 x] (fun z : E ↦ L (z - w₀)) ∘ φ_c := by
    refine Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun y hy ↦ ?_
    change ψ₀ y = L (φ_c y - w₀)
    conv_lhs => rw [← φ_c.left_inv hy.1, hψ₀_eq (φ_c y) (φ_c.map_source hy.1)]
    dsimp only [w]
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy.2), one_mul]
  have hderiv : mvfderiv I (ψ : M → ℝ) x = α := by
    rw [hev.mvfderiv_eq]
    ext v
    have hlin_fderiv : HasFDerivAt (fun z : E ↦ L (z - w₀)) L w₀ := by
      have hsub : HasFDerivAt (fun z : E ↦ z - w₀) (ContinuousLinearMap.id ℝ E) w₀ :=
        (hasFDerivAt_id w₀).sub_const w₀
      have hcomp := L.hasFDerivAt.comp w₀ hsub
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) φ_c x :=
      mdifferentiableAt_extChartAt (mem_chart_source H x)
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (I := I) (g := φ_c) (φ := fun z : E ↦ L (z - w₀))
      hlin_fderiv.differentiableAt hφ_mdiff v
    rw [hcomp, hlin_fderiv.fderiv,
      TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl v]
    rfl
  exact ⟨ψ, hψ_tsupp, hderiv⟩

end LinearBump

/-! ### 2. Openness of Injective Differentials in Domain and Function Space -/

section InjectivityOpenness

private lemma curryFin1_iteratedFDerivWithin_eq_fderiv_loc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : M) {w : E} (hw : w ∈ (extChartAt I x).target) :
    continuousMultilinearCurryFin1 ℝ E F
        (iteratedFDerivWithin ℝ 1 g (extChartAt I x).target w) =
      fderiv ℝ g w := by
  have hnhds : (extChartAt I x).target ∈ 𝓝 w := (isOpen_extChartAt_target x).mem_nhds hw
  have hu : UniqueDiffWithinAt ℝ (extChartAt I x).target w :=
    uniqueDiffOn_extChartAt_target x w hw
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply hu,
    Fin.snoc_zero, fderivWithin_of_mem_nhds hnhds]

/-- For any `C^2` map `f` from a finite-dimensional boundaryless `C^2` manifold `M` into
`EuclideanSpace ℝ (Fin N)`, the set of points where `mfderiv` of `f` is injective is open in
`M`. -/
theorem isOpen_setOf_injective_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (2 : WithTop ℕ∞) M] {N : ℕ}
    (f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯) :
    IsOpen {x : M | Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)} := by
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  rw [isOpen_iff_eventually]
  intro x hx
  set φ_c := extChartAt I x
  set ψ_c := extChartAt J (f x)
  set w₀ : E := φ_c x
  have hw₀ : w₀ ∈ φ_c.target := mem_extChartAt_target x
  have hn1 : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  have hcd : ContDiffWithinAt ℝ (1 : WithTop ℕ∞) (ψ_c ∘ f ∘ φ_c.symm) φ_c.target w₀ :=
    (f.contDiffWithinAt_extChartAt hw₀
      (by rw [extChartAt_to_inv]; exact mem_extChartAt_source (f x))).of_le hn1
  have hcont_fd : ContinuousAt (fderiv ℝ (ψ_c ∘ f ∘ φ_c.symm)) w₀ :=
    (hcd.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hw₀)).continuousAt_fderiv (by simp)
  have hinj_w₀ : Function.Injective (fderiv ℝ (ψ_c ∘ f ∘ φ_c.symm) w₀) :=
    (ContMDiffMap.injective_fderiv_extChartAt_iff f hn1
      (mem_extChartAt_source x) (mem_extChartAt_source (f x))).mpr hx
  have hev_w : ∀ᶠ w in 𝓝 w₀, Function.Injective (fderiv ℝ (ψ_c ∘ f ∘ φ_c.symm) w) :=
    hcont_fd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj_w₀)
  have hcont_φ : ContinuousAt φ_c x := continuousAt_extChartAt x
  have hev_src : ∀ᶠ z in 𝓝 x, z ∈ φ_c.source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have hev_inj : ∀ᶠ z in 𝓝 x, Function.Injective (fderiv ℝ (ψ_c ∘ f ∘ φ_c.symm) (φ_c z)) :=
    hcont_φ.eventually hev_w
  filter_upwards [hev_src, hev_inj] with z hz_src hz_inj
  have hfz_src : f z ∈ ψ_c.source := by simp [ψ_c, J]
  exact (ContMDiffMap.injective_fderiv_extChartAt_iff f hn1 hz_src hfz_src).mp hz_inj

private theorem isOpen_setOf_injective_mfderiv_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G N']
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N']
    (hn : (1 : WithTop ℕ∞) ≤ n) (x : M) :
    IsOpen {f : C^n⟮I, M; J, N'⟯ | Function.Injective (mfderiv I J f x)} := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  set φ_c := extChartAt I x
  set ψ_c := extChartAt J (f₀ x)
  set w₀ : E := φ_c x
  have hw₀ : w₀ ∈ φ_c.target := mem_extChartAt_target x
  have hf₀x : f₀ (φ_c.symm w₀) ∈ ψ_c.source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f₀ x)
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ n := by simpa using hn
  let V : Set (E [×1]→L[ℝ] E') :=
    (continuousMultilinearCurryFin1 ℝ E E') ⁻¹' {L : E →L[ℝ] E' | Function.Injective L}
  have hV_open : IsOpen V :=
    ContinuousLinearMap.isOpen_injective.preimage (continuousMultilinearCurryFin1 ℝ E E').continuous
  have hV_mem : V ∈ 𝓝 (iteratedFDerivWithin ℝ 1 (ψ_c ∘ f₀ ∘ φ_c.symm) φ_c.target w₀) := by
    refine hV_open.mem_nhds ?_
    change Function.Injective (continuousMultilinearCurryFin1 ℝ E E'
      (iteratedFDerivWithin ℝ 1 (ψ_c ∘ f₀ ∘ φ_c.symm) φ_c.target w₀))
    rw [curryFin1_iteratedFDerivWithin_eq_fderiv_loc (ψ_c ∘ f₀ ∘ φ_c.symm) x hw₀]
    exact (ContMDiffMap.injective_fderiv_extChartAt_iff f₀ hn
      (mem_extChartAt_source x) (mem_extChartAt_source (f₀ x))).mpr hf₀
  have ht1 : ∀ᶠ p : C^n⟮I, M; J, N'⟯ × E in 𝓝 f₀ ×ˢ 𝓝[φ_c.target] w₀,
      p.1 (φ_c.symm p.2) ∈ ψ_c.source :=
    ContMDiffMap.eventually_mem_extChartAt_source hw₀ hf₀x
  have ht2 : ∀ᶠ p : C^n⟮I, M; J, N'⟯ × E in 𝓝 f₀ ×ˢ 𝓝[φ_c.target] w₀,
      iteratedFDerivWithin ℝ 1 (ψ_c ∘ p.1 ∘ φ_c.symm) φ_c.target p.2 ∈ V :=
    (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw₀ hf₀x h1).eventually hV_mem
  have ht : ∀ᶠ p : C^n⟮I, M; J, N'⟯ × E in 𝓝 f₀ ×ˢ 𝓝 w₀,
      p.1 (φ_c.symm p.2) ∈ ψ_c.source ∧
      iteratedFDerivWithin ℝ 1 (ψ_c ∘ p.1 ∘ φ_c.symm) φ_c.target p.2 ∈ V := by
    rw [← (isOpen_extChartAt_target x).nhdsWithin_eq hw₀]
    exact ht1.and ht2
  rw [← nhds_prod_eq] at ht
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
  refine Filter.eventually_of_mem hU fun f hfU ↦ ?_
  have hp := hUW (mk_mem_prod hfU (mem_of_mem_nhds hW))
  have hfx_src : f x ∈ ψ_c.source := by
    simpa only [w₀, φ_c.left_inv (mem_extChartAt_source x)] using hp.1
  refine (ContMDiffMap.injective_fderiv_extChartAt_iff f hn
    (mem_extChartAt_source x) hfx_src).mp ?_
  rw [← curryFin1_iteratedFDerivWithin_eq_fderiv_loc (ψ_c ∘ f ∘ φ_c.symm) x hw₀]
  exact hp.2

end InjectivityOpenness

/-! ### 3. Periodic-Point Immersion Perturbation -/

section PeriodicPerturbation

private theorem linearIndependent_smul_ne_zero {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] {c : ι → ℂ} {b : ι → V}
    (hc : ∀ j, c j ≠ 0) (hb : LinearIndependent ℂ b) :
    LinearIndependent ℂ (fun j ↦ c j • b j) := by
  rw [linearIndependent_iff'] at hb ⊢
  intro s a ha j hj
  have hsum : ∑ i ∈ s, (a i * c i) • b i = 0 := by
    simpa [mul_smul] using ha
  exact (mul_eq_zero.mp (hb s (fun i ↦ a i * c i) hsum j hj)).resolve_right (hc j)

private theorem iterate_comp_iterate_symm_eq_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (φ : M ≃ₘ^r⟮I, I⟯ M) (k : ℕ) :
    (φ^[k]) ∘ (φ.symm^[k]) = id := by
  funext x
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change (φ^[k + 1]) ((φ.symm^[k + 1]) x) = x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', φ.apply_symm_apply]
    exact ih x

private theorem mdifferentiable_iterate_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (hr : 1 ≤ r) (φ : M ≃ₘ^r⟮I, I⟯ M) (k : ℕ) :
    MDifferentiable I I (φ^[k]) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  induction k with
  | zero => exact mdifferentiable_id
  | succ l ihl =>
    rw [Function.iterate_succ']
    exact (φ.contMDiff.mdifferentiable hr0).comp ihl

private theorem exists_orbit_bump_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    {m : M} {n : ℕ} (hmin : ∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n')
    (α : TangentSpace I m →L[ℝ] ℝ) :
    ∃ Ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      ∀ k ∈ Finset.range n, mvfderiv I ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m = α := by
  classical
  let y : Fin n → M := fun k ↦ (φ.symm^[k.1]) m
  have hy_inj : Function.Injective y := by
    intro k₁ k₂ heq
    dsimp only [y] at heq
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq' | hgt
    · exfalso
      have hd_pos : 0 < k₂.1 - k₁.1 := Nat.sub_pos_of_lt hlt
      have hk₂ : k₂.1 = k₁.1 + (k₂.1 - k₁.1) := (Nat.add_sub_of_le hlt.le).symm
      rw [hk₂, Function.iterate_add_apply] at heq
      have hper : (φ.symm^[k₂.1 - k₁.1]) m = m := φ.symm.injective.iterate k₁.1 heq.symm
      have hle := hmin (k₂.1 - k₁.1) hd_pos hper
      omega
    · exact Fin.ext heq'
    · exfalso
      have hd_pos : 0 < k₁.1 - k₂.1 := Nat.sub_pos_of_lt hgt
      have hk₁ : k₁.1 = k₂.1 + (k₁.1 - k₂.1) := (Nat.add_sub_of_le hgt.le).symm
      rw [hk₁, Function.iterate_add_apply] at heq
      have hper : (φ.symm^[k₁.1 - k₂.1]) m = m := φ.symm.injective.iterate k₂.1 heq
      have hle := hmin (k₁.1 - k₂.1) hd_pos hper
      omega
  have hr1 : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  have hφ_md : ∀ k : ℕ, MDifferentiable I I (φ^[k]) :=
    mdifferentiable_iterate_diffeomorph hr1 φ
  have hφs_md : ∀ k : ℕ, MDifferentiable I I (φ.symm^[k]) :=
    mdifferentiable_iterate_diffeomorph hr1 φ.symm
  have hbuild : ∀ k : Fin n, ∃ ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      (∀ l : Fin n, l ≠ k → y l ∉ tsupport (ψ : M → ℝ)) ∧
      mvfderiv I (ψ : M → ℝ) (y k) =
        α.comp ((tangentSpaceCast I ((φ^[k.1]) (y k)) m).toContinuousLinearMap.comp
          (mfderiv I I (φ^[k.1]) (y k))) := by
    intro k
    let S_other : Set M := y '' {l : Fin n | l ≠ k}
    have hO_open : IsOpen S_otherᶜ := (Set.toFinite S_other).isClosed.isOpen_compl
    have hyk_O : y k ∈ S_otherᶜ := by
      rintro ⟨l, hl, hlk⟩
      exact hl (hy_inj hlk)
    let β_k : TangentSpace I (y k) →L[ℝ] ℝ :=
      α.comp ((tangentSpaceCast I ((φ^[k.1]) (y k)) m).toContinuousLinearMap.comp
        (mfderiv I I (φ^[k.1]) (y k)))
    obtain ⟨ψ, hψ_supp, hψ_deriv⟩ :=
      exists_linear_bump_with_mvfderiv (I := I) (y k) hO_open hyk_O β_k
    refine ⟨ψ, fun l hl hmem ↦ ?_, hψ_deriv⟩
    exact hψ_supp hmem ⟨l, hl, rfl⟩
  choose ψ hψ_out hψ_deriv using hbuild
  let Ψ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := ∑ l : Fin n, ψ l
  refine ⟨Ψ, fun k hk ↦ ?_⟩
  have hk_lt : k < n := Finset.mem_range.mp hk
  let k' : Fin n := ⟨k, hk_lt⟩
  have hΨ_comp : ((Ψ : M → ℝ) ∘ (φ.symm^[k])) =
      fun x ↦ ∑ l : Fin n, ((ψ l : M → ℝ) ∘ (φ.symm^[k])) x := by
    funext x
    change (∑ l : Fin n, ψ l) ((φ.symm^[k]) x) = _
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Function.comp_apply]
      change (ψ a) ((φ.symm^[k]) x) + (∑ l ∈ s, ψ l) ((φ.symm^[k]) x) = _
      rw [ih]
      rfl
  have hcomp_md : ∀ l : Fin n,
      MDifferentiableAt I 𝓘(ℝ) ((ψ l : M → ℝ) ∘ (φ.symm^[k])) m := fun l ↦
    ((ψ l).contMDiff.mdifferentiable (by norm_num) _).comp m (hφs_md k m)
  rw [hΨ_comp, TauCeti.mvfderiv_fun_sum fun l _ ↦ hcomp_md l]
  have hterm : ∀ l : Fin n,
      mvfderiv I ((ψ l : M → ℝ) ∘ (φ.symm^[k])) m = if l = k' then α else 0 := by
    intro l
    ext u
    rw [mvfderiv_comp_apply m ((ψ l).contMDiff.mdifferentiable (by norm_num) _) (hφs_md k m) u]
    change mvfderiv I (ψ l : M → ℝ) (y k') (mfderiv I I (φ.symm^[k]) m u) = _
    split_ifs with hlk
    · rw [hlk, hψ_deriv k']
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hcomp_deriv :
          mfderiv I I (φ^[k'.1]) (y k') (mfderiv I I (φ.symm^[k'.1]) m u) =
            mfderiv I I ((φ^[k'.1]) ∘ (φ.symm^[k'.1])) m u := by
        rw [mfderiv_comp m (hφ_md k'.1 (y k')) (hφs_md k'.1 m)]
        rfl
      change α (tangentSpaceCast I (((φ^[k'.1]) ∘ (φ.symm^[k'.1])) m) m
        (mfderiv I I (φ^[k'.1]) (y k') (mfderiv I I (φ.symm^[k'.1]) m u))) = α u
      rw [hcomp_deriv]
      have hid_cast : ∀ (g : M → M), g = id → ∀ v : TangentSpace I m,
          tangentSpaceCast I (g m) m (mfderiv I I g m v) = v := by
        rintro _ rfl v
        simp [mfderiv_id, tangentSpaceCast]
      rw [hid_cast ((φ^[k'.1]) ∘ (φ.symm^[k'.1])) (iterate_comp_iterate_symm_eq_id φ k'.1) u]
    · have hzero_ev : (ψ l : M → ℝ) =ᶠ[𝓝 (y k')] (fun _ ↦ (0 : ℝ)) := by
        refine Filter.eventually_of_mem
          ((isClosed_tsupport _).isOpen_compl.mem_nhds (hψ_out l k' (Ne.symm hlk)))
          fun z hz ↦ ?_
        exact notMem_support.mp fun hs ↦ hz (subset_tsupport _ hs)
      rw [hzero_ev.mvfderiv_eq, mvfderiv_const]
      rfl
  simp_rw [hterm]
  simp [k']

private theorem exists_single_periodic_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    {m : M} {n : ℕ} (hm_per : (φ.symm^[n]) m = m)
    (hmin : ∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n')
    {lam : Fin (Module.finrank ℝ E) → ℂ}
    {v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)}
    (hv_li : LinearIndependent ℂ v)
    (hv_eig : ∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j)
    (hlam_ρ : ∀ j, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1)
    (hvec_li : LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
      (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
        ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
          ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ))))))
    {U : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U)
    {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hω : ω ∈ U) :
    ∃ ω' ∈ U, Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω') m) := by
  have _ : FiniteDimensional ℝ (TangentSpace I m) :=
    FiniteDimensional.of_injective (tangentSpaceCastModel I m).toLinearMap
      (tangentSpaceCastModel I m).injective
  obtain ⟨α_lin, hα_nz⟩ := exists_real_dual_complexify_ne_zero (fun j ↦ hv_li.ne_zero j)
  let α : TangentSpace I m →L[ℝ] ℝ := α_lin.toContinuousLinearMap
  obtain ⟨Ψ, hΨ_deriv⟩ := exists_orbit_bump_sum φ hmin α
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
  let Cℂ : Fin N → ℂ := fun i ↦ (C i : ℂ)
  let u_vec : Fin (Module.finrank ℝ E) → (Fin N → ℂ) := fun j ↦
    (1 - lam j • Aℂ ^ n)⁻¹.mulVec
      (∑ k ∈ Finset.range n,
        complexifyScalarLinear (mvfderiv I ((ω : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) •
          (Aℂ ^ k).mulVec Cℂ)
  let w_vec : Fin (Module.finrank ℝ E) → (Fin N → ℂ) := fun j ↦
    (1 - lam j • Aℂ ^ n)⁻¹.mulVec
      (∑ k ∈ Finset.range n,
        complexifyScalarLinear (mvfderiv I ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) •
          (Aℂ ^ k).mulVec Cℂ)
  have hw_eq : ∀ j : Fin (Module.finrank ℝ E),
      w_vec j = complexifyScalarLinear α_lin (v j) •
        (1 - lam j • Aℂ ^ n)⁻¹.mulVec
          ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ)) := by
    intro j
    dsimp only [w_vec]
    have hsum_eq : (∑ k ∈ Finset.range n,
        complexifyScalarLinear (mvfderiv I ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) •
          (Aℂ ^ k).mulVec Cℂ) =
        complexifyScalarLinear α_lin (v j) •
          ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ)) := by
      have hcongr : (∑ k ∈ Finset.range n,
          complexifyScalarLinear (mvfderiv I ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) •
            (Aℂ ^ k).mulVec Cℂ) =
          ∑ k ∈ Finset.range n,
            complexifyScalarLinear α_lin (v j) • (Aℂ ^ k).mulVec Cℂ :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hΨ_deriv k hk]; rfl
      rw [hcongr, ← Finset.smul_sum]
      congr 1
      rw [Matrix.mulVec_mulVec, inv_one_sub_mul_one_sub_pow_eq_geom_sum A hρ n,
        Matrix.sum_mulVec]
    rw [hsum_eq, Matrix.mulVec_smul]
  have hw_li : LinearIndependent ℂ w_vec := by
    have hfun : w_vec = fun j ↦ complexifyScalarLinear α_lin (v j) •
        (1 - lam j • Aℂ ^ n)⁻¹.mulVec
          ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ)) := funext hw_eq
    rw [hfun]
    exact linearIndependent_smul_ne_zero hα_nz hvec_li
  obtain ⟨δ₁, hδ₁_pos, hδ₁_li⟩ :=
    exists_pos_forall_linearIndependent_add_smul_complex u_vec w_vec hw_li
  have hray_cont : Continuous (fun t : ℝ ↦ ω + t • Ψ) := continuous_ray_weakWhitney ω Ψ
  have hray_0 : ω + (0 : ℝ) • Ψ ∈ U := by simpa using hω
  have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ω + t • Ψ ∈ U :=
    hray_cont.continuousAt.eventually (hU_open.mem_nhds hray_0)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.mem_nhds_iff.mp hev_U
  let ε : ℝ := min δ₁ δ₂ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hε_lt₁ : ε < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
  have hε_lt₂ : ε < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
  have hε_mem : ω + ε • Ψ ∈ U := by
    apply hδ₂_ball
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε_pos]
    exact hε_lt₂
  refine ⟨ω + ε • Ψ, hε_mem, ?_⟩
  have hΘ_eq : (⇑(Θ (ω + ε • Ψ)) : M → EuclideanSpace ℝ (Fin N)) =
      linearGS A C φ (ω + ε • Ψ) := funext (hΘ_apply (ω + ε • Ψ))
  rw [hΘ_eq]
  have hr1 : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by norm_num
  have hφs_md : ∀ k : ℕ, MDifferentiable I I (φ.symm^[k]) :=
    mdifferentiable_iterate_diffeomorph hr1 φ.symm
  have hωε_cd : ContMDiff I 𝓘(ℝ) 1 (ω + ε • Ψ : M → ℝ) :=
    (ω + ε • Ψ).contMDiff.of_le hr1
  have hωε_bdd : BddAbove (Set.range fun y : M ↦ ‖(ω + ε • Ψ) y‖) :=
    (isCompact_range (ω + ε • Ψ).contMDiff.continuous.norm).bddAbove
  have hf_diff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (linearGS A C φ (ω + ε • Ψ)) m := by
    rw [← hΘ_eq]
    exact ((Θ (ω + ε • Ψ)).contMDiff.mdifferentiable (by norm_num)) m
  have hvec_add : (fun j : Fin (Module.finrank ℝ E) ↦
      (1 - lam j • Aℂ ^ n)⁻¹.mulVec
        (∑ k ∈ Finset.range n,
          complexifyScalarLinear
            (mvfderiv I ((ω + ε • Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) •
            (Aℂ ^ k).mulVec Cℂ)) =
      fun j ↦ u_vec j + (ε : ℂ) • w_vec j := by
    funext j
    have hcomp_lin : ∀ k : ℕ,
        complexifyScalarLinear
            (mvfderiv I ((ω + ε • Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) =
          complexifyScalarLinear (mvfderiv I ((ω : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) +
            (ε : ℂ) * complexifyScalarLinear
              (mvfderiv I ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m).toLinearMap (v j) := by
      intro k
      have hfun_eq : ((ω + ε • Ψ : M → ℝ) ∘ (φ.symm^[k])) =
          ((ω : M → ℝ) ∘ (φ.symm^[k])) + ε • ((Ψ : M → ℝ) ∘ (φ.symm^[k])) := by
        funext x
        rfl
      have hmd1 : MDifferentiableAt I 𝓘(ℝ) ((ω : M → ℝ) ∘ (φ.symm^[k])) m :=
        (ω.contMDiff.mdifferentiable (by norm_num) _).comp m (hφs_md k m)
      have hmd2 : MDifferentiableAt I 𝓘(ℝ) ((Ψ : M → ℝ) ∘ (φ.symm^[k])) m :=
        (Ψ.contMDiff.mdifferentiable (by norm_num) _).comp m (hφs_md k m)
      rw [hfun_eq, mvfderiv_add hmd1 (hmd2.const_smul ε), TauCeti.mvfderiv_const_smul_field]
      apply Complex.ext <;>
        simp only [complexifyScalarLinear_apply_re, complexifyScalarLinear_apply_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, ContinuousLinearMap.coe_coe,
          add_apply, smul_apply, smul_eq_mul, zero_mul, sub_zero, add_zero]
    simp_rw [hcomp_lin, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl
  refine injective_mfderiv_linearGS_of_periodic hr1 φ A C hρ hωε_cd hωε_bdd hm_per hf_diff
    hv_li hv_eig hlam_ρ ?_
  rw [hvec_add]
  exact hδ₁_li ε hε_pos hε_lt₁

/-- Under the periodic-point non-degeneracy hypotheses for a linear reservoir system, given any
observation `\omega_0 \in C^2(M, \mathbb{R})` and any weak-Whitney open neighborhood `U` of
`\omega_0`, there exist a perturbed observation `\omega_1 \in U` and an open set
`V_{\mathrm{per}} \subseteq M` containing all periodic points `periodicPoints \phi` such that
`\Theta \omega_1` has injective manifold derivative at every point of `V_{\mathrm{per}}`. -/
theorem exists_periodic_immersion_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (hper_cond : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ))))))
    {U : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hU_open : IsOpen U)
    {ω₀ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯} (hω₀ : ω₀ ∈ U) :
    ∃ (ω₁ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (V_per : Set M),
      ω₁ ∈ U ∧ IsOpen V_per ∧ periodicPoints φ ⊆ V_per ∧
      ∀ x ∈ V_per, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω₁) x) := by
  classical
  have hind : ∀ S : Finset M, (∀ m ∈ S, m ∈ periodicPoints φ) →
      ∃ ω₁ ∈ U, ∀ m ∈ S, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω₁) m) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨ω₀, hω₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert m S hmS ih =>
      intro hsub
      obtain ⟨ω, hωU, hωS⟩ := ih fun m' hm' ↦ hsub m' (Finset.mem_insert_of_mem hm')
      let U' : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
        U ∩ ⋂ m' ∈ S, {ω' | Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω') m')}
      have hU'_open : IsOpen U' :=
        hU_open.inter (isOpen_biInter_finset fun m' _ ↦
          (isOpen_setOf_injective_mfderiv_at (I := I)
            (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (N' := EuclideanSpace ℝ (Fin N))
            (by norm_num) m').preimage hΘ_cont)
      have hωU' : ω ∈ U' :=
        ⟨hωU, mem_iInter₂.mpr fun m' hm' ↦ hωS m' hm'⟩
      obtain ⟨n, _, hm_per, lam, v, hmin, _, hv_li, hv_eig, hlam_ρ, hvec_li⟩ :=
        hper_cond m (hsub m (Finset.mem_insert_self m S))
      obtain ⟨ω', hω'U', hω'm⟩ := exists_single_periodic_perturbation φ A C hρ Θ hΘ_apply
        hm_per hmin hv_li hv_eig hlam_ρ hvec_li hU'_open hωU'
      refine ⟨ω', hω'U'.1, fun m' hm' ↦ ?_⟩
      rcases Finset.mem_insert.mp hm' with rfl | hm'S
      · exact hω'm
      · exact mem_iInter₂.mp hω'U'.2 m' hm'S
  obtain ⟨ω₁, hω₁U, hω₁_per⟩ := hind hper_fin.toFinset fun m hm ↦ hper_fin.mem_toFinset.mp hm
  let V_per : Set M :=
    {x : M | Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Θ ω₁) x)}
  exact ⟨ω₁, V_per, hω₁U, isOpen_setOf_injective_mfderiv (Θ ω₁),
    fun m hm ↦ hω₁_per m (hper_fin.mem_toFinset.mpr hm), fun _ hx ↦ hx⟩

end PeriodicPerturbation

end Papers.arxiv_2108_05024
