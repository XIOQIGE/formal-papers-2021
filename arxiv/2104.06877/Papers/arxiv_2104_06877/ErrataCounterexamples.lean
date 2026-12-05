/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen
   Wang, "Boundary homogenization of a class of obstacle problems", arXiv:2104.06877v1,
   https://arxiv.org/abs/2104.06877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06877.DensityMeasureLimit

import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import PaperLib.Analysis.PDE.HolderDomains
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Statement Discrepancy Counterexamples on the 3D Spherical Shell Domain

Explicit counterexamples on the preconnected bounded $C^{1,1/2}$ (hence $C^{1,\alpha}$) spherical
shell $D = B_2(0) \setminus \overline{B_1(0)} \subseteq \mathbb{R}^3$ (`annulusDomain3`) with
separated boundary partition $\Gamma = S_2(0)$, $\Sigma = S_1(0)$, elliptic coefficient
$\gamma \equiv I$, and densities $\mu \equiv 1$ or `limitDensity`, witnessing statement
discrepancies in `main.tex` (see
`Papers.arxiv_2104_06877.Refutation` for the main formal refutation of `Proposition \ref{prop}`):

1. `erratum_le3_omits_obstacle`: `Lemma \ref{le3}` (`main.tex:370-372`) omits the microscopic
   obstacle hypothesis $u_\epsilon \ge \varphi$ on $T_\epsilon$.
2. `erratum_le3_unshifted_negPart`: the unshifted decomposition $u_\epsilon = u_\epsilon^+ -
   u_\epsilon^-$ in `main.tex:375-382` fails even under all standing assumptions (`eq:lo1`,
   `eq:df1`, $H^{-1}(D)$ and $(W^{1,2}(D))^*$ dual convergence $\mu_\epsilon\, dx \to \mu\, dS_x$
   with nontrivial surface density $\mu = \mathrm{limitDensity} \ge 0$ having
   $\int_\Sigma \mu\, dS_x = \pi/18 > 0$), $u_\epsilon \in K^{\mathrm{int}}_\epsilon \cap
   K_\epsilon$, and $u_\epsilon \rightharpoonup \widetilde{u}$ in $W^{1,2}(D)$.
3. `erratum_cutoff_not_in_w1p0`: the cutoff $\omega_\theta^\epsilon = (\theta - \omega_\epsilon)_+$
   and its limit $\theta > 0$ (`main.tex:452`) do not belong to $H_0^1(D)$ (nor to
   $H^1(D, \Gamma)$).
4. `erratum_pr5_requires_nonneg_testFun`: `(pr5)` (`main.tex:352-353`) fails for signed test
   functions $\phi \in C^\infty(\overline{D})$ with $\phi|_\Gamma = 0$ unless $\phi \ge 0$.
5. `erratum_boundaryObstacle_not_subset_interiorObstacle`: the boundary obstacle set $K_\epsilon$
   (`main.tex:288`) is not contained in the interior obstacle set $K^{\mathrm{int}}_\epsilon$ needed
   in `Lemma \ref{le3}` and Step (i) of `Theorem \ref{thm}` (`main.tex:370-372, 477, 484`).

In addition, `cutoff_l2_norm_domain_factor_annulus3` records quantitatively that on `annulusDomain3`
($|D| = \frac{28\pi}{3} > 1$) the $L^2(D)$ norm of any constant $\theta > 0$ is $\theta |D|^{1/2} >
\theta$ (noting the omitted $|D|^{1/2}$ normalization at `main.tex:461`, which is immediately
absorbed into the generic constant $C$ on `main.tex:463`).

## Main declarations

* `Papers.arxiv_2104_06877.erratum_le3_omits_obstacle`
* `Papers.arxiv_2104_06877.erratum_le3_unshifted_negPart`
* `Papers.arxiv_2104_06877.erratum_cutoff_not_in_w1p0`
* `Papers.arxiv_2104_06877.erratum_pr5_requires_nonneg_testFun`
* `Papers.arxiv_2104_06877.erratum_boundaryObstacle_not_subset_interiorObstacle`
* `Papers.arxiv_2104_06877.cutoff_l2_norm_domain_factor_annulus3`

## Source correspondence

* `main.tex` (`arXiv:2104.06877v1`, Sections 1–2):
  `main.tex:288, 352-353, 370-382, 452, 461, 477, 484`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. Local Positive-Part Helper -/

section Helpers

private lemma value_posPart_ae' {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume D 2) :
    ⇑(W1p.value (W1p.posPart ENNReal.ofNat_ne_top u)) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ max (W1p.value u x) 0 := by
  have heq : W1p.posPart ENNReal.ofNat_ne_top u = u + W1p.negPart ENNReal.ofNat_ne_top u :=
    sub_eq_iff_eq_add.mp (W1p.posPart_sub_negPart ENNReal.ofNat_ne_top u)
  rw [heq]
  filter_upwards [W1p.value_add_ae u (W1p.negPart ENNReal.ofNat_ne_top u),
    W1p.value_negPart_ae ENNReal.ofNat_ne_top u] with x hadd hneg
  rw [hadd, Pi.add_apply, hneg]
  rcases le_total (W1p.value u x) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

end Helpers

/-! ### 2. Compiled Statement Discrepancy Counterexamples -/

section DiscrepancyCounterexamples

/-- **Counterexample without microscopic obstacle**:
Without assuming the microscopic obstacle $u_m \ge \varphi$ on $T_m$, the modified lower
semicontinuity inequality fails on `annulusDomain3`: taking $\Gamma = S_2(0)$, $\Sigma = S_1(0)$,
$\gamma \equiv I$, $\mu \equiv 1$, $\psi \equiv 0$, $\varphi \equiv 1$, and $u_m = \widetilde{u}
= 0$, we have $u_m|_\Gamma = \psi$ and $u_m \rightharpoonup \widetilde{u}$, yet $\liminf J(u_m) =
0 < \sigma_\partial(\Sigma) = J_\mu(\widetilde{u})$. -/
theorem erratum_le3_omits_obstacle :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    let Sigma : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let μ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let hψ : ContDiff ℝ ∞ ψ := contDiff_const
    let u : ℕ → W1p volume D 2 := fun _ ↦ 0
    IsSeparatedBoundaryPartition 1 (1 / 2 : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) Γ Sigma ∧
    IsPreconnected (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Γ ∧
    IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin 3))) γ 1 1 ∧
    (∀ m, u m ∈ homogenizedAdmissibleSet (by decide) hD Γ ψ hψ) ∧
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (u m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D 2) 0)) ∧
    Filter.liminf (fun m ↦ ((microEnergy γ D (u m) : ℝ) : EReal)) atTop <
      ((homogenizedEnergy (by decide) hD γ Sigma φ μ 0 : ℝ) : EReal) := by
  intro D hD Γ Sigma γ μ ψ φ hψ u
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hD
  refine ⟨annulusDomain3_partition, isPreconnected_annulus (by decide) 0 zero_lt_one (by norm_num),
    annulusDomain3_outer_pos, isUniformlyPositiveSymmetricOn_id3, ?_, tendsto_const_nhds, ?_⟩
  · intro _
    rw [mem_homogenizedAdmissibleSet_iff]
    have h0 : sobolevOfContDiff hD hψ = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      have hv0 : W1p.value (0 : W1p volume D 2) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      filter_upwards [value_sobolevOfContDiff_ae hD hψ,
        Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))] with x hx hz
      rw [hv0, hz, Pi.zero_apply]
      exact hx
    rw [h0, sub_self]
    exact (scalarMixedDirichletSubmodule (by decide) hD Γ).zero_mem
  · have hmicro : ∀ m, microEnergy γ D (u m) = 0 := fun _ ↦ by
      rw [microEnergy_def]
      exact symMatrixEnergy_zero_eq γ
    simp_rw [hmicro, Filter.liminf_const, EReal.coe_zero, EReal.coe_pos]
    rw [homogenizedEnergy_def, symMatrixEnergy_zero_eq γ, zero_add]
    have htr0 : frontierTraceEuclidL (by decide) hD (0 : W1p volume D 2) = 0 := map_zero _
    have hint_eq : ∫ x in Sigma,
        (max (-(frontierTraceEuclidL (by decide) hD (0 : W1p volume D 2) x - φ x)) 0) ^ 2 *
          μ x ∂σ = σ.real Sigma := by
      have hconst : ∫ _ in Sigma, (1 : ℝ) ∂σ = σ.real Sigma := by
        simp [measureReal_def]
      rw [← hconst]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hz
      rw [htr0, hz, Pi.zero_apply]
      dsimp only [φ, μ]
      norm_num
    rw [hint_eq]
    exact ENNReal.toReal_pos annulusDomain3_inner_pos.ne' (measure_lt_top σ Sigma).ne

/-- **Compatible counterexample to the unshifted negative-part lower semicontinuity inequality**:
On `annulusDomain3` with $\Gamma = S_2(0)$, $\Sigma = S_1(0)$, $\gamma \equiv I$, $\psi \equiv 0$,
$\varphi \equiv 1$, the dense spherical-cap perforation grid `gridCenter3` at scale `gridEps m`,
radius `densePerforationR m k = (gridEps m)^2`, and series coefficients `denseCtilde` satisfies
all standing hypotheses — including strong $(W^{1,2}(D))^*$ and $H^{-1}(D)$ dual convergence
`denseMuEps m → limitDensity dS_x` with nontrivial density `limitDensity` (`0 ≤ limitDensity ≤ 1`,
`∫_Σ limitDensity dσ = π / 18 > 0`). Yet the smooth nonnegative cutoff sequence
`u_m = denseCutoffW1p m ∈ K^{int}_m ∩ K_m` satisfies `u_m ⇀ 0 = u_tilde` in `W^{1,2}(D)` and
`W1p.negPart (u_m) = 0 = W1p.negPart u_tilde`, so the negative-part energy has `liminf = 0 < π / 18`
strictly below the unshifted right-hand side. -/
theorem erratum_le3_unshifted_negPart :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    let Sigma : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let hψ : ContDiff ℝ ∞ ψ := contDiff_const
    let ε : ℕ → ℝ := gridEps
    let ι : ℕ → Type := gridIndex
    let x₀ : ∀ m, ι m → EuclideanSpace ℝ (Fin 3) := gridCenter3
    let rTilde : ∀ m, ι m → ℝ := fun _ _ ↦ 1
    let Ctilde : ℕ → ℝ := denseCtilde
    let cSeries : ∀ m, ι m → ℝ := fun m _ ↦ ∑' i : ℕ, Ctilde i * (ε m) ^ i
    let r : ∀ m, ι m → ℝ := fun m k ↦ perforatedRadius 3 (ε m) (rTilde m k)
    let T : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun m ↦ interiorPerforationSet D (x₀ m) (r m)
    let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun m ↦ boundaryPerforationSet Sigma (x₀ m) (r m)
    let μ_eps : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun m ↦ perforationDensity (ε m) (x₀ m) (rTilde m) (cSeries m) (divMatrixField γ)
    let μ : EuclideanSpace ℝ (Fin 3) → ℝ := limitDensity
    let u : ℕ → W1p volume D 2 := denseCutoffW1p
    let u_tilde : W1p volume D 2 := 0
    IsSeparatedBoundaryPartition 1 (3 / 4 : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) Γ Sigma ∧
    IsPreconnected (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Γ ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Sigma ∧
    IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin 3))) γ 1 1 ∧
    (∀ i j, ContDiff ℝ ∞ (fun x ↦ γ x i j)) ∧ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ φ ∧
    (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ m k, x₀ m k ∈ Sigma) ∧
    (∀ m ⦃k₁ k₂ : ι m⦄, k₁ ≠ k₂ → 2 * ε m ≤ dist (x₀ m k₁) (x₀ m k₂)) ∧
    (∀ m k, (1 : ℝ) ≤ rTilde m k ∧ rTilde m k ≤ 1) ∧
    (∀ i, |Ctilde i| ≤ 1) ∧
    (∀ m, (T m).Nonempty ∧ (S m).Nonempty) ∧
    AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma) ∧
    (∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma,
      0 ≤ μ x ∧ |μ x| ≤ 1) ∧
    0 < ∫ x in Sigma, μ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (∃ (f : ℕ → StrongDual ℝ (W1p volume D 2)) (f₀ : StrongDual ℝ (W1p volume D 2)),
      (∀ m v, f m v = ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
        μ_eps m x * W1p.value v x) ∧
      (∀ v, f₀ v = ∫ x in Sigma, μ x * frontierTraceEuclidL (by decide) hD v x
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      Tendsto (fun m ↦ ‖f m - f₀‖) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ‖(f m).comp (w1p0Submodule volume D 2).subtypeL‖) atTop (𝓝 0)) ∧
    u_tilde ∈ homogenizedAdmissibleSet (by decide) hD Γ ψ hψ ∧
    (∀ m, u m ∈ interiorObstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (T m)) ∧
    (∀ m, u m ∈ obstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (S m)) ∧
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (u m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D 2) u_tilde)) ∧
    Filter.liminf (fun m ↦
        ((symMatrixEnergy γ D (W1p.negPart ENNReal.ofNat_ne_top (u m)) : ℝ) : EReal)) atTop <
      ((symMatrixEnergy γ D (W1p.negPart ENNReal.ofNat_ne_top u_tilde) +
        ∫ x in Sigma, (max (-(frontierTraceEuclidL (by decide) hD u_tilde x - φ x)) 0) ^ 2 *
          μ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ) : EReal) := by
  intro D hD Γ Sigma γ ψ φ hψ ε ι x₀ rTilde Ctilde cSeries r T S μ_eps μ u u_tilde
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hD
  have hcomp := compatibleDensePerforationLimit
  rcases hcomp with
    ⟨hpart, hpre, hΓpos, hSigma_pos, hγ_pos, hε_pos, hε_lim, hx₀_mem, hsep, hC_bd, hTS_ne,
      hu_int, hu_bdry, hneg_m, hu_weak, hf_lim, hf0_lim, hμ_pos⟩
  have hr_eq : ∀ m, r m = densePerforationR m :=
    fun m ↦ funext fun k ↦ (densePerforationR_def m k).symm
  have hT_eq : ∀ m, T m = interiorPerforationSet D (gridCenter3 m) (densePerforationR m) :=
    fun m ↦ by dsimp only [T, x₀]; rw [hr_eq m]
  have hS_eq : ∀ m, S m = boundaryPerforationSet Sigma (gridCenter3 m) (densePerforationR m) :=
    fun m ↦ by dsimp only [S, Sigma, x₀]; rw [hr_eq m]
  have hμeps_eq : ∀ m, μ_eps m = denseMuEps m := fun m ↦ (denseMuEps_def m).symm
  have hμ_bd : ∀ᵐ x ∂σ.restrict Sigma, 0 ≤ μ x ∧ |μ x| ≤ 1 := ae_of_all _ fun x ↦ by
    have hbd := limitDensity_bounds x
    have hle1 : limitDensity x ≤ 1 := hbd.2.trans (by linarith [Real.pi_lt_four])
    exact ⟨hbd.1, abs_le.mpr ⟨by linarith [hbd.1], hle1⟩⟩
  have hut_hom : u_tilde ∈ homogenizedAdmissibleSet (by decide) hD Γ ψ hψ := by
    rw [mem_homogenizedAdmissibleSet_iff]
    have h0 : sobolevOfContDiff hD hψ = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      have hv0 : W1p.value (0 : W1p volume D 2) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      filter_upwards [value_sobolevOfContDiff_ae hD hψ,
        Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))] with x hx hz
      rw [hv0, hz, Pi.zero_apply]
      exact hx
    dsimp only [u_tilde]
    rw [h0, sub_self]
    exact (scalarMixedDirichletSubmodule (by decide) hD Γ).zero_mem
  have hneg0 : W1p.negPart ENNReal.ofNat_ne_top u_tilde = 0 := by
    refine W1p.ext_value (Lp.ext ?_)
    have hv0 : W1p.value (0 : W1p volume D 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top (0 : W1p volume D 2),
      Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))] with x hnp hz
    dsimp only [u_tilde] at hnp ⊢
    rw [hnp, hv0, hz, Pi.zero_apply, neg_zero, max_self]
  refine ⟨hpart, hpre, hΓpos, hSigma_pos, hγ_pos, fun _ _ ↦ contDiff_const, contDiff_const,
    contDiff_const, hε_pos, hε_lim, hx₀_mem, hsep, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hC_bd,
    fun m ↦ by simpa only [hT_eq m, hS_eq m] using hTS_ne m,
    measurable_limitDensity.aestronglyMeasurable, hμ_bd, hμ_pos, ?_, hut_hom,
    fun m ↦ by simpa only [hT_eq m] using hu_int m,
    fun m ↦ by simpa only [hS_eq m] using hu_bdry m,
    hu_weak, ?_⟩
  · refine ⟨denseDualSeq, limitSurfaceDual, fun m v ↦ ?_, fun v ↦ limitSurfaceDual_apply v,
      hf_lim, hf0_lim⟩
    rw [hμeps_eq m]
    exact denseDualSeq_apply m v
  · have hLHS : ∀ m, symMatrixEnergy γ D (W1p.negPart ENNReal.ofNat_ne_top (u m)) = 0 :=
      fun m ↦ by rw [show u m = denseCutoffW1p m from rfl, hneg_m m, symMatrixEnergy_zero_eq]
    simp_rw [hLHS, Filter.liminf_const, EReal.coe_zero, EReal.coe_pos]
    rw [hneg0, symMatrixEnergy_zero_eq, zero_add]
    have htr0 : frontierTraceEuclidL (by decide) hD u_tilde = 0 := by
      dsimp only [u_tilde]; exact map_zero _
    have hint_eq : ∫ x in Sigma,
        (max (-(frontierTraceEuclidL (by decide) hD u_tilde x - φ x)) 0) ^ 2 * μ x ∂σ =
        ∫ x in Sigma, μ x ∂σ := by
      refine setIntegral_congr_ae isClosed_sphere.measurableSet ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hz _
      rw [htr0, hz, Pi.zero_apply]
      dsimp only [φ]
      norm_num
    rw [hint_eq]
    exact hμ_pos


/-- **Dirichlet trace non-vanishing of truncated correctors**:
For any $\theta > 0$, neither the constant function $\theta$ nor the truncated corrector
$(\theta - w)_+$ for any $w \in H^1(D, \Gamma)$ vanishes on $\Gamma$, so neither lies in
$H^1(D, \Gamma)$ nor in $H_0^1(D)$ on `annulusDomain3`. -/
theorem erratum_cutoff_not_in_w1p0 {θ : ℝ} (hθ : 0 < θ) :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let hfin := annulusDomain3_measure_lt_top
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    constW1p hfin θ ∉ scalarMixedDirichletSubmodule (by decide) hD Γ ∧
    constW1p hfin θ ∉ w1p0Submodule volume D 2 ∧
    ∀ w ∈ scalarMixedDirichletSubmodule (by decide) hD Γ,
      W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w) ∉
        scalarMixedDirichletSubmodule (by decide) hD Γ ∧
      W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w) ∉ w1p0Submodule volume D 2 := by
  intro D hD hfin Γ
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  have hne : (ae (σ.restrict Γ)).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact annulusDomain3_outer_pos.ne')
  have hnot_dir : ∀ w ∈ scalarMixedDirichletSubmodule (by decide) hD Γ,
      W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w) ∉
        scalarMixedDirichletSubmodule (by decide) hD Γ := fun w hw hmem ↦ by
    have hw0 : (partialBoundaryTraceL (by decide) hD Γ w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        σ.restrict Γ] 0 := by
      rw [(mem_scalarMixedDirichletSubmodule_iff (by decide) hD Γ w).mp hw]
      exact Lp.coeFn_zero ℝ 2 (σ.restrict Γ)
    have hp0 : (partialBoundaryTraceL (by decide) hD Γ
          (W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w)) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ.restrict Γ] 0 := by
      rw [(mem_scalarMixedDirichletSubmodule_iff (by decide) hD Γ _).mp hmem]
      exact Lp.coeFn_zero ℝ 2 (σ.restrict Γ)
    have hcontra : ∀ᵐ _x ∂σ.restrict Γ, θ = 0 := by
      filter_upwards [hp0, partialBoundaryTraceL_ae_eq (by decide) hD Γ
          (W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w)),
        ae_restrict_of_ae (frontierTraceEuclidL_posPart_ae (by decide) hD (constW1p hfin θ - w)),
        ae_restrict_of_ae (Lp.coeFn_sub (frontierTraceEuclidL (by decide) hD (constW1p hfin θ))
          (frontierTraceEuclidL (by decide) hD w)),
        ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae (by decide) hD hfin θ),
        partialBoundaryTraceL_ae_eq (by decide) hD Γ w, hw0]
        with x h0 hpa hpos hsub hc hpw hwz
      have h1 : frontierTraceEuclidL (by decide) hD
          (W1p.posPart ENNReal.ofNat_ne_top (constW1p hfin θ - w)) x = 0 := by
        rw [← hpa, h0, Pi.zero_apply]
      rw [hpos, map_sub, hsub, Pi.sub_apply, hc, ← hpw, hwz, Pi.zero_apply, sub_zero,
        max_eq_left hθ.le] at h1
      exact h1
    exact hθ.ne' hcontra.exists.choose_spec
  have hconst_not : constW1p hfin θ ∉ scalarMixedDirichletSubmodule (by decide) hD Γ := by
    have hpos_eq :
        W1p.posPart (p := 2) ENNReal.ofNat_ne_top (constW1p hfin θ - 0) =
          (constW1p hfin θ : W1p volume D 2) := by
      rw [sub_zero]
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [value_posPart_ae' (constW1p hfin θ), value_constW1p_ae hfin θ]
        with x hpos hθx
      rw [hpos, hθx, max_eq_left hθ.le]
    rw [← hpos_eq]
    exact hnot_dir 0 (scalarMixedDirichletSubmodule (by decide) hD Γ).zero_mem
  refine ⟨hconst_not, fun h0 ↦ hconst_not
    (w1p0Submodule_le_scalarMixedDirichletSubmodule (by decide) hD Γ h0),
    fun w hw ↦ ⟨hnot_dir w hw, fun h0 ↦ hnot_dir w hw
      (w1p0Submodule_le_scalarMixedDirichletSubmodule (by decide) hD Γ h0)⟩⟩

/-- **Signed test-function pairing counterexample**:
Without assuming nonnegativity $\phi \ge 0$, the asymptotic lower-bound pairing fails on
`annulusDomain3` for every corrector sequence `corr : ℕ → W1p volume D 2` and every perforation
family `T`: taking $v_m = v \equiv 1$ and $\phi(x) = \chi(x) (\|x\|^2 - 4)$ (with smooth cutoff
$\chi = 1$ on $\overline{D}$, so $\phi|_\Gamma = 0$ and $\phi|_\Sigma = -3 < 0$), we have $v_m \ge
0$ on $T_m$, $\|v_m\|_{L^\infty} \le 1$, and $v_m \rightharpoonup v$, while the bulk pairing is
identically $0 < 3 \sigma_\partial(\Sigma) = -\int_\Sigma v \phi \mu \, dS$. -/
theorem erratum_pr5_requires_nonneg_testFun
    (T : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (corr : ℕ → W1p volume annulusDomain3 2) :
    let v_lim : W1p volume annulusDomain3 2 := constW1p annulusDomain3_measure_lt_top 1
    let v : ℕ → W1p volume annulusDomain3 2 := fun _ ↦ v_lim
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 2, φ x = 0) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
        x ∈ T m → 0 ≤ W1p.value (v m) x) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
        |W1p.value (v m) x| ≤ 1) ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume annulusDomain3 2) (v m)) atTop
        (𝓝 (toWeakSpace ℝ (W1p volume annulusDomain3 2) v_lim)) ∧
      Filter.liminf (fun m ↦
          ((∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
              ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
                  (W1p.gradient (corr m) x),
                Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
                  (W1p.gradient (v m) x)⟫_ℝ * φ x : ℝ) : EReal)) atTop <
        ((-∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            frontierTraceEuclidL (by decide) annulusDomain3_lipschitz v_lim x * φ x * 1
            ∂euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) : ℝ) :
          EReal) := by
  intro v_lim v
  let σ := euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain annulusDomain3_lipschitz
  have hKcpt : IsCompact (closure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (isBoundedLipschitzDomain_iff.mp annulusDomain3_lipschitz).1.isCompact_closure
  obtain ⟨χ, _, hχ, _, hχ1, hχ_cs, _, _, _, _⟩ :=
    hKcpt.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
  let φ_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 - 4) :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    { toFun := fun x ↦ χ x * (‖x‖ ^ 2 - 4)
      contDiff' := hχ.mul φ_cd
      hasCompactSupport' := hχ_cs.mul_right
      tsupport_subset' := subset_univ _ }
  refine ⟨φ, ?_, ?_, ?_, tendsto_const_nhds, ?_⟩
  · intro x hx
    have hxcl : x ∈ closure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
      refine frontier_subset_closure ?_
      have hfr := frontier_openAnnulus (d := 3) (by decide) (0 : EuclideanSpace ℝ (Fin 3))
        zero_lt_one (by norm_num : (1 : ℝ) < 2)
      change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closedBall 0 1)
      rw [hfr]
      exact Or.inl hx
    have hx_norm : ‖x‖ = 2 := mem_sphere_zero_iff_norm.mp hx
    change χ x * (‖x‖ ^ 2 - 4) = 0
    rw [interior_subset (hχ1 hxcl), one_mul, hx_norm]
    norm_num
  · intro _
    filter_upwards [value_constW1p_ae annulusDomain3_measure_lt_top 1] with x hx _
    rw [hx]; norm_num
  · intro _
    filter_upwards [value_constW1p_ae annulusDomain3_measure_lt_top 1] with x hx
    rw [hx]; norm_num
  · have hLHS : ∀ m,
        ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
              (W1p.gradient (corr m) x),
            Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
              (W1p.gradient (v m) x)⟫_ℝ * φ x = 0 := by
      intro m
      have hgrad0 : W1p.gradient (v m) = 0 :=
        gradient_constW1p annulusDomain3_measure_lt_top 1
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
        (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))] with x hz
      rw [hgrad0, hz]
      simp
    simp_rw [hLHS, Filter.liminf_const, EReal.coe_zero, EReal.coe_pos]
    have hrhs_eq : -∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          frontierTraceEuclidL (by decide) annulusDomain3_lipschitz v_lim x * φ x * 1 ∂σ =
        3 * σ.real (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have hconst : 3 * σ.real (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
          ∫ _ in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (3 : ℝ) ∂σ := by
        simp [measureReal_def, mul_comm]
      rw [hconst, ← integral_neg]
      refine integral_congr_ae ?_
      have hS_meas : MeasurableSet (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isClosed_sphere.measurableSet
      filter_upwards [ae_restrict_of_ae
          (frontierTraceEuclidL_constW1p_ae (by decide) annulusDomain3_lipschitz
            annulusDomain3_measure_lt_top 1),
        ae_restrict_mem hS_meas]
        with x hx1 hxS
      have hxcl : x ∈ closure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
        refine frontier_subset_closure ?_
        have hfr := frontier_openAnnulus (d := 3) (by decide) (0 : EuclideanSpace ℝ (Fin 3))
          zero_lt_one (by norm_num : (1 : ℝ) < 2)
        change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closedBall 0 1)
        rw [hfr]
        exact Or.inr hxS
      have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
      have hφ_eq : φ x = -3 := by
        change χ x * (‖x‖ ^ 2 - 4) = -3
        rw [interior_subset (hχ1 hxcl), one_mul, hx_norm]
        norm_num
      dsimp only [v_lim]
      rw [hx1, hφ_eq]
      norm_num
    rw [hrhs_eq]
    exact mul_pos (by norm_num)
      (ENNReal.toReal_pos annulusDomain3_inner_pos.ne' (measure_lt_top σ _).ne)

/-- **Boundary obstacle set vs. interior obstacle set**:
On `annulusDomain3` with $\Gamma = S_2(0)$, $\Sigma = S_1(0)$, $\psi \equiv 0$, and $\varphi \equiv
1$, the smooth function $u(x) = (4 - \|x\|^2) / 3$ lies in the boundary obstacle admissible set
`obstacleAdmissibleSet` for every $S_\varepsilon \subseteq \Sigma$ (since $u|_\Gamma = 0$ and
$u|_\Sigma = 1 \ge \varphi$), yet $u < 1$ everywhere on $D$ and hence $u \notin
\mathrm{interiorObstacleAdmissibleSet}$ for every nonempty interior perforation set
$T_m = B_{1/(m+2)}(p_0) \cap D$. -/
theorem erratum_boundaryObstacle_not_subset_interiorObstacle :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    let Sigma : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let hψ : ContDiff ℝ ∞ ψ := contDiff_const
    let u_fun : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (4 - ‖x‖ ^ 2) / 3
    let hu_cd : ContDiff ℝ ∞ u_fun := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3
    let u : W1p volume D 2 := sobolevOfContDiff hD hu_cd
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let T : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun m ↦ interiorPerforationSet D (fun _ : Unit ↦ p₀) (fun _ ↦ 1 / ((m : ℝ) + 2))
    (∀ S_ε ⊆ Sigma, u ∈ obstacleAdmissibleSet (by decide) hD Γ ψ φ hψ S_ε) ∧
    (∀ m, u ∉ interiorObstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (T m)) := by
  intro D hD Γ Sigma ψ φ hψ u_fun hu_cd u p₀ T
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  have hu_hom : u ∈ homogenizedAdmissibleSet (by decide) hD Γ ψ hψ := by
    rw [mem_homogenizedAdmissibleSet_iff, mem_scalarMixedDirichletSubmodule_iff]
    refine Lp.ext ?_
    filter_upwards [partialBoundaryTraceL_ae_eq (by decide) hD Γ (u - sobolevOfContDiff hD hψ),
      ae_restrict_of_ae (Lp.coeFn_sub (frontierTraceEuclidL (by decide) hD u)
        (frontierTraceEuclidL (by decide) hD (sobolevOfContDiff hD hψ))),
      ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hu_cd),
      ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hψ),
      ae_restrict_mem
        (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 2)).measurableSet,
      Lp.coeFn_zero ℝ 2 (σ.restrict Γ)] with x hpa hsub hu_tr hψ_tr hxΓ hz
    have hx_norm : ‖x‖ = 2 := mem_sphere_zero_iff_norm.mp hxΓ
    have hu_eq : u_fun x = 0 := by dsimp only [u_fun]; rw [hx_norm]; norm_num
    rw [hpa, map_sub, hsub, Pi.sub_apply, hu_tr, hψ_tr, hu_eq, sub_zero, hz, Pi.zero_apply]
  refine ⟨fun S_ε hS ↦ ?_, fun m hu_int ↦ ?_⟩
  · rw [mem_obstacleAdmissibleSet_iff]
    refine ⟨hu_hom, ?_⟩
    filter_upwards [frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hu_cd]
      with x hx hxS
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hS hxS)
    rw [hx]
    dsimp only [u_fun, φ]
    rw [hx_norm]
    norm_num
  · rw [mem_interiorObstacleAdmissibleSet_iff] at hu_int
    have hp₀_norm : ‖p₀‖ = 1 := by simp [p₀]
    let q : EuclideanSpace ℝ (Fin 3) := (1 + 1 / (2 * ((m : ℝ) + 2))) • p₀
    let ρ : ℝ := 1 / (4 * ((m : ℝ) + 2))
    have hρ_pos : 0 < ρ := by positivity
    have hball_sub_T : ball q ρ ⊆ T m := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx
      have hx_p₀ : dist x p₀ < 1 / ((m : ℝ) + 2) := by
        have hqp : dist q p₀ = 1 / (2 * ((m : ℝ) + 2)) := by
          rw [dist_eq_norm]
          have hsub : q - p₀ = (1 / (2 * ((m : ℝ) + 2))) • p₀ := by
            dsimp only [q]
            rw [add_smul, one_smul, add_sub_cancel_left]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hp₀_norm, mul_one]
        calc dist x p₀ ≤ dist x q + dist q p₀ := dist_triangle x q p₀
          _ < 1 / (4 * ((m : ℝ) + 2)) + 1 / (2 * ((m : ℝ) + 2)) :=
              add_lt_add_of_lt_of_le hx hqp.le
          _ < 1 / ((m : ℝ) + 2) := by
              have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
              nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : 4 * ((m : ℝ) + 2) ≠ 0),
                div_mul_cancel₀ (1 : ℝ) (by positivity : 2 * ((m : ℝ) + 2) ≠ 0),
                div_mul_cancel₀ (1 : ℝ) (by positivity : (m : ℝ) + 2 ≠ 0)]
      have hq_norm : ‖q‖ = 1 + 1 / (2 * ((m : ℝ) + 2)) := by
        dsimp only [q]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hp₀_norm, mul_one]
      have hx_gt1 : 1 < ‖x‖ := by
        have h1 : ‖q‖ - ‖x - q‖ ≤ ‖x‖ := by
          have htri := norm_add_le x (q - x)
          have heq : x + (q - x) = q := by abel
          rw [heq, norm_sub_rev] at htri
          linarith
        have h2 : 1 / (4 * ((m : ℝ) + 2)) < 1 / (2 * ((m : ℝ) + 2)) := by
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith [hx]
      have hx_lt2 : ‖x‖ < 2 := by
        have h1 : ‖x‖ ≤ ‖q‖ + ‖x - q‖ := by
          have heq : x = q + (x - q) := by abel
          calc ‖x‖ = ‖q + (x - q)‖ := congrArg norm heq
            _ ≤ ‖q‖ + ‖x - q‖ := norm_add_le _ _
        have h2 : 1 / (2 * ((m : ℝ) + 2)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h3 : 1 / (4 * ((m : ℝ) + 2)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      dsimp only [T]
      rw [interiorPerforationSet_def, mem_inter_iff]
      refine ⟨mem_iUnion.mpr ⟨(), hx_p₀⟩, ?_⟩
      dsimp only [D]
      rw [annulusDomain3_def]
      simp only [Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_zero_right]
      exact ⟨hx_lt2, hx_gt1⟩
    have hball_sub_D : ball q ρ ⊆ (D : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx ↦
      (hball_sub_T hx).2
    have h_ae_not : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))), x ∉ ball q ρ := by
      filter_upwards [hu_int.2, value_sobolevOfContDiff_ae hD hu_cd] with x hge hval hxball
      have hxT := hball_sub_T hxball
      have hxD := hball_sub_D hxball
      have hx_gt1 : 1 < ‖x‖ := by
        dsimp only [D] at hxD
        rw [annulusDomain3_def] at hxD
        simp only [Set.mem_sdiff, mem_closedBall, not_le, dist_zero_right] at hxD
        exact hxD.2
      have h1 : (1 : ℝ) ≤ (4 - ‖x‖ ^ 2) / 3 := by
        have hle := hge hxT
        rwa [hval] at hle
      nlinarith
    have hzero : volume (ball q ρ) = 0 := by
      have h1 : (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3)))) (ball q ρ) = 0 := by
        rw [ae_iff] at h_ae_not
        simpa only [not_not, Set.ofPred_mem_eq] using h_ae_not
      rwa [Measure.restrict_apply measurableSet_ball,
        inter_eq_left.mpr hball_sub_D] at h1
    exact (Metric.measure_ball_pos volume q hρ_pos).ne' hzero

end DiscrepancyCounterexamples

/-! ### 3. Minor Domain-Volume Normalization Observation -/

section NormalizationObservation

/-- **Quantitative domain-volume factor for constant $L^2(D)$ limit (`main.tex:461`)**:
On `annulusDomain3`, the volume is $|D| = \frac{28\pi}{3} > 1$, so the $L^2(D)$ norm of any
positive constant $\theta > 0$ is $\theta |D|^{1/2} > \theta$. While `main.tex:461` writes
$\lim_{\epsilon \to 0} (\int_D |\omega_\theta^\epsilon|^2\, dx)^{1/2} = \theta$ without the factor
$|D|^{1/2}$, `main.tex:459-463` immediately absorbs all domain-dependent constants into the
generic constant $C$ (`main.tex:323`); thus this records a quantitative geometric normalization
observation rather than a substantive mathematical flaw. -/
theorem cutoff_l2_norm_domain_factor_annulus3 {θ : ℝ} (hθ : 0 < θ) :
    1 < volume.real (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
    θ < ‖W1p.value (constW1p annulusDomain3_measure_lt_top θ)‖ := by
  let D := annulusDomain3
  let hfin := annulusDomain3_measure_lt_top
  have hdiff : volume (D : Set (EuclideanSpace ℝ (Fin 3))) =
      volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 2) -
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    measure_sdiff (closedBall_subset_ball (by norm_num))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne
  have hreal_D : volume.real (D : Set (EuclideanSpace ℝ (Fin 3))) = (28 / 3 : ℝ) * Real.pi := by
    rw [measureReal_def, hdiff, ENNReal.toReal_sub_of_le
      (measure_mono (closedBall_subset_ball (by norm_num))) measure_ball_lt_top.ne,
      EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hgt1 : 1 < volume.real (D : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hreal_D]
    linarith [Real.pi_gt_three]
  have hnorm_sq : ‖W1p.value (constW1p hfin θ)‖ ^ 2 =
      θ ^ 2 * volume.real (D : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪W1p.value (constW1p hfin θ) x, W1p.value (constW1p hfin θ) x⟫_ℝ =
        ∫ _ in (D : Set (EuclideanSpace ℝ (Fin 3))), θ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [value_constW1p_ae hfin θ] with x hx
      change W1p.value (constW1p hfin θ) x * W1p.value (constW1p hfin θ) x = θ ^ 2
      rw [hx, sq]
    rw [h1, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have hsq_lt : θ ^ 2 < ‖W1p.value (constW1p hfin θ)‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [sq_pos_of_pos hθ]
  refine ⟨hgt1, ?_⟩
  nlinarith [norm_nonneg (W1p.value (constW1p hfin θ))]

end NormalizationObservation

end Papers.arxiv_2104_06877
