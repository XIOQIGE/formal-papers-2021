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

public import Papers.arxiv_2104_06877.InteriorObstacleAndSplitting
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import PaperLib.Analysis.PDE.HolderDomains
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Formal Refutation of `Proposition \ref{prop}` and Standing-Hypothesis Non-Vacuity

Constructive proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
`Proposition \ref{prop}` (`main.tex:338-355`) is literally false on
domains satisfying all standing and local hypotheses of `arXiv:2104.06877v1`:

1. **3D spherical shell setup (`AnnulusSetup`)**:
   `annulusDomain3` ($D = B_2(0) \setminus \overline{B_1(0)} \subseteq \mathbb{R}^3$) with separated
   $C^{1,\alpha}$ boundary partition $\Gamma = S_2(0)$, $\Sigma = S_1(0)$ ($\alpha \in (0, 1)$,
   including $\alpha = 3/4 \in (1/2, 1)$), elliptic field $\gamma \equiv I$, $\psi \equiv 0$,
   $\varphi \equiv 1$.
2. **Standing-hypothesis non-vacuity (`standingHypotheses_nonvacuous_annulus3`)**:
   Verifies jointly every standing hypothesis in Section 1 (`Prob1`, `(a1)`, `(a2)`, `eq:lo1`,
   `eq:df1`, $H^{-1}(D)$ and $(W^{1,2}(D))^*$ dual convergence of $\mu_\epsilon\, dx \to 0$, and
   nonemptiness of `obstacleAdmissibleSet` and `interiorObstacleAdmissibleSet`).
3. **Refutation of `Proposition \ref{prop}` (`refute_proposition_prop_annulus3` and
   `refute_proposition_prop_witness`)**:
   Via `TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq` (Weyl's lemma), real analyticity of
   harmonic functions (`HarmonicOnNhd.analyticOnNhd`), and the analytic identity principle on
   preconnected open sets (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`), `(pr1)`
   ($\omega_\epsilon = 1$ a.e. on nonempty open $T_\epsilon \subset D$) together with `(pr2)`
   ($\nabla \cdot (\gamma^T \gamma \nabla \omega_\epsilon) = 0$ weakly in $D$) forces
   $\omega_\epsilon \equiv 1$ in $W^{1,2}(D)$ when $\gamma \equiv I$, contradicting `(pr4)`
   ($\omega_\epsilon \rightharpoonup 0$ in $W^{1,2}(D)$).
4. **Discontinuity of the Section 3 fundamental-solution ansatz (`erratum_osf1_discontinuous`)**:
   For $\gamma \equiv I$ in $n = 3$, the ansatz `` (`main.tex:518-525`) with the
   Newtonian fundamental solution $\Phi(x, y) = (4\pi \|x - y\|)^{-1}$ is strictly negative near
   the inner side of $\partial B_\epsilon(x_0)$ and $0$ outside $B_\epsilon(x_0)$, hence agrees
   a.e. with no continuous function on $D$.

## Main declarations

* `Papers.arxiv_2104_06877.annulusDomain3`
* `Papers.arxiv_2104_06877.annulusDomain3_lipschitz`
* `Papers.arxiv_2104_06877.annulusDomain3_measure_lt_top`
* `Papers.arxiv_2104_06877.WeakDivEllipticZero`
* `Papers.arxiv_2104_06877.divMatrixField`
* `Papers.arxiv_2104_06877.standingHypotheses_nonvacuous_annulus3`
* `Papers.arxiv_2104_06877.weaklyHarmonic_eq_const_of_eq_on_nonempty_open`
* `Papers.arxiv_2104_06877.refute_proposition_prop_annulus3`
* `Papers.arxiv_2104_06877.refute_proposition_prop_witness`
* `Papers.arxiv_2104_06877.osf1Euclid3`
* `Papers.arxiv_2104_06877.erratum_osf1_discontinuous`

## Source correspondence

* `main.tex` (`arXiv:2104.06877v1`):
  standing hypotheses (`main.tex:266-310`), `Proposition \ref{prop}` (`main.tex:338-355`), and
  corrector construction `` (`main.tex:518-525`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. 3D Spherical Shell Domain and Canonical Helpers -/

section AnnulusSetup

/-- The preconnected bounded $C^{1,\alpha}$ open spherical shell
$D = B_2(0) \setminus \overline{B_1(0)} \subseteq \mathbb{R}^3$. -/
@[expose] def annulusDomain3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨ball 0 2 \ closedBall 0 1, isOpen_ball.sdiff isClosed_closedBall⟩

/-- Definitional unfolding of the underlying set of `annulusDomain3`. -/
theorem annulusDomain3_def :
    (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 2 \ closedBall 0 1 := rfl

/-- Separated boundary partition witness for `annulusDomain3` with exponent `α = 1 / 2`. -/
theorem annulusDomain3_partition :
    IsSeparatedBoundaryPartition 1 (1 / 2 : ℝ) (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
      (sphere 0 2) (sphere 0 1) :=
  isSeparatedBoundaryPartition_annulus (by decide) le_rfl (by norm_num) (by norm_num)
    0 zero_lt_one (by norm_num)

/-- Separated boundary partition witness for `annulusDomain3` with exponent `α = 3 / 4 ∈
(1/2, 1)`. -/
theorem annulusDomain3_partition_threeFourths :
    IsSeparatedBoundaryPartition 1 (3 / 4 : ℝ) (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
      (sphere 0 2) (sphere 0 1) :=
  isSeparatedBoundaryPartition_annulus (by decide) le_rfl (by norm_num) (by norm_num)
    0 zero_lt_one (by norm_num)

/-- Bounded Lipschitz domain witness for `annulusDomain3`. -/
theorem annulusDomain3_lipschitz :
    IsBoundedLipschitzDomain (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  annulusDomain3_partition.isBoundedLipschitzDomain

/-- Finite Lebesgue measure witness for `annulusDomain3`. -/
theorem annulusDomain3_measure_lt_top :
    volume (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ :=
  (isBoundedLipschitzDomain_iff.mp annulusDomain3_lipschitz).1.measure_lt_top

/-- Positive frontier surface measure on the outer Dirichlet sphere `Γ = S_2(0)`. -/
theorem annulusDomain3_outer_pos :
    0 < euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) (sphere 0 2) := by
  refine euclideanSurfaceMeasure_dirichlet_pos annulusDomain3_partition ?_
  refine ⟨(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1, ?_⟩
  simp [norm_smul]

/-- Positive frontier surface measure on the inner sphere `Σ = S_1(0)`. -/
theorem annulusDomain3_inner_pos :
    0 < euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) (sphere 0 1) := by
  have hpart := isSeparatedBoundaryPartition_annulus_inner (d := 3) (k := 1) (γ := (1 / 2 : ℝ))
    (by decide) le_rfl (by norm_num) (by norm_num) 0 (r₁ := 1) (r₂ := 2) zero_lt_one
    (by norm_num)
  refine euclideanSurfaceMeasure_dirichlet_pos hpart ?_
  refine ⟨EuclideanSpace.single (0 : Fin 3) 1, ?_⟩
  simp

/-- Uniform positivity and symmetry of the identity matrix field `γ ≡ I` on `annulusDomain3`. -/
theorem isUniformlyPositiveSymmetricOn_id3 :
    IsUniformlyPositiveSymmetricOn (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 := by
  refine isUniformlyPositiveSymmetricOn_iff.mpr ⟨zero_lt_one, le_rfl, fun _ _ ↦ ?_⟩
  refine ⟨Matrix.isSymm_one, fun ξ ↦ ?_⟩
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ = ξ := by
    rw [Matrix.toEuclideanCLM_apply]
    ext i
    simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_self_eq_norm_sq, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- `symMatrixEnergy γ D 0 = 0`. -/
theorem symMatrixEnergy_zero_eq {D : Opens (EuclideanSpace ℝ (Fin 3))}
    (γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    symMatrixEnergy γ D 0 = 0 := by
  rw [symMatrixEnergy_eq_integral]
  have hgrad : W1p.gradient (0 : W1p volume D 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
    (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
  rw [hgrad, hx]
  simp

/-- Constant Sobolev functions `constW1p hfin c` and `sobolevOfContDiff hD (fun _ ↦ c)` agree up
to an element of `scalarMixedDirichletSubmodule hd hD Γ`. -/
theorem boundaryTrace_constW1p_zero_sub_sobolev {D : Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin 3))))
    (hfin : volume (D : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    constW1p hfin c - sobolevOfContDiff hD (contDiff_const (c := c)) ∈
      scalarMixedDirichletSubmodule (by decide) hD Γ := by
  have heq : constW1p hfin c = sobolevOfContDiff hD (contDiff_const (c := c)) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [value_constW1p_ae hfin c,
      value_sobolevOfContDiff_ae hD (contDiff_const (c := c))] with x h1 h2
    exact h1.trans h2.symm
  rw [heq, sub_self]
  exact (scalarMixedDirichletSubmodule (by decide) hD Γ).zero_mem

end AnnulusSetup

/-! ### 2. Weak Divergence Form of `(pr2)` and Standing-Hypothesis Non-Vacuity -/

section WeakPDEAndNonVacuity

/-- Weak divergence-free condition $\nabla \cdot (\gamma^T \gamma \nabla \omega) = 0$ in $D$,
i.e., $\int_D \langle \gamma \nabla \omega, \gamma \nabla \phi \rangle \, dx = 0$ for every
compactly supported smooth test function $\phi \in \mathcal{D}(D, \mathbb{R})$. -/
@[expose] def WeakDivEllipticZero {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (w : W1p volume D 2) : Prop :=
  ∀ φ : 𝓓(D, ℝ),
    ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient w x),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)⟫_ℝ = 0

/-- Divergence $\nabla \cdot (\gamma^T \gamma x)$ of the elliptic matrix field applied to the
position vector. -/
def divMatrixField {n : ℕ} (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) ((γ y)ᵀ * γ y) y i) x
      (EuclideanSpace.single i 1)

/-- Definitional unfolding of `divMatrixField`. -/
theorem divMatrixField_def {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    divMatrixField γ x =
      ∑ i : Fin n,
        fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) ((γ y)ᵀ * γ y) y i) x
          (EuclideanSpace.single i 1) := by
  dsimp only [divMatrixField]

/-- For $\gamma \equiv I$ in $\mathbb{R}^3$, $\nabla \cdot (\gamma^T \gamma x) = 3$. -/
theorem divMatrixField_id3 (x : EuclideanSpace ℝ (Fin 3)) :
    divMatrixField (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x =
      3 := by
  dsimp only [divMatrixField]
  have hid : ∀ i : Fin 3,
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * (1 : Matrix (Fin 3) (Fin 3) ℝ)) y i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i ↦ by
    ext y
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) y = y := by
      rw [Matrix.toEuclideanCLM_apply]
      ext j
      simp [Matrix.toEuclideanLin]
    simp only [Matrix.transpose_one, mul_one, h1]
    rfl
  have hsum : (∑ i : Fin 3, fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * (1 : Matrix (Fin 3) (Fin 3) ℝ)) y i) x
          (EuclideanSpace.single i 1)) =
      ∑ _ : Fin 3, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hid i, ContinuousLinearMap.fderiv]
    change (EuclideanSpace.single i (1 : ℝ)) i = 1
    simp
  rw [hsum]
  norm_num

private lemma value_sub_sobolev_mem_scalarMixed_annulus (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {v_fun : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiff ℝ ∞ v_fun)
    (hvΓ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 2, v_fun x = ψ x) :
    sobolevOfContDiff annulusDomain3_lipschitz hv -
        sobolevOfContDiff annulusDomain3_lipschitz hψ ∈
      scalarMixedDirichletSubmodule (by decide) annulusDomain3_lipschitz (sphere 0 2) := by
  let D := annulusDomain3
  let hD := annulusDomain3_lipschitz
  let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  rw [mem_scalarMixedDirichletSubmodule_iff]
  refine Lp.ext ?_
  filter_upwards [partialBoundaryTraceL_ae_eq (by decide) hD Γ
      (sobolevOfContDiff hD hv - sobolevOfContDiff hD hψ),
    ae_restrict_of_ae (Lp.coeFn_sub (frontierTraceEuclidL (by decide) hD (sobolevOfContDiff hD hv))
      (frontierTraceEuclidL (by decide) hD (sobolevOfContDiff hD hψ))),
    ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hv),
    ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hψ),
    ae_restrict_mem (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 2)).measurableSet,
    Lp.coeFn_zero ℝ 2 (σ.restrict Γ)] with x hpa hsub hv_tr hψ_tr hxΓ hz
  rw [hpa, map_sub, hsub, Pi.sub_apply, hv_tr, hψ_tr, hvΓ x hxΓ, sub_self, hz, Pi.zero_apply]

private lemma nonempty_ball_inter_annulus (c : EuclideanSpace ℝ (Fin 3))
    (hc : c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball c r ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), True := by
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hc_norm : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  let y : EuclideanSpace ℝ (Fin 3) := (1 + δ) • c
  refine ⟨y, ⟨?_, ?_⟩, trivial⟩
  · rw [mem_ball, dist_eq_norm]
    have hsub : y - c = δ • c := by
      dsimp only [y]
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ0.le, hc_norm, mul_one]
    exact hδ_lt
  · simp only [annulusDomain3, Opens.coe_mk, Set.mem_sdiff, mem_ball, mem_closedBall, not_le,
      dist_zero_right, y, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ), hc_norm,
      mul_one]
    exact ⟨by linarith, by linarith⟩

/-- **Standing-hypothesis non-vacuity on `annulusDomain3`**:
With $\Gamma = S_2(0)$, $\Sigma = S_1(0)$, $\alpha = 3/4 \in (0, 1)$, $\gamma \equiv I$,
$\psi \equiv 0$, $\varphi \equiv 1$, $\varepsilon_m = 1/(m+2)$, single center $x_{m,()} = e_0 \in
\Sigma$, $\tilde{r} \equiv 1$, $c_1 = c_2 = 1$, $\tilde{C}_1 = 1$, $\tilde{C}_{i+1} = 0$
($i \ge 1$), and $\mu \equiv 0$, every standing assumption ($C^{1,\alpha}$ separated boundary
partition, preconnectedness, positive surface measures, uniform ellipticity and smoothness,
scale/separation bounds, series and divergence-based density, $H^{-1}(D)$ and $(W^{1,2}(D))^*$
dual convergence of $\mu_m\, dx \to 0$, and admissibility set nonemptiness) holds jointly. -/
theorem standingHypotheses_nonvacuous_annulus3 :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    let Sigma : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let hψ : ContDiff ℝ ∞ ψ := contDiff_const
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    let ι : ℕ → Type := fun _ ↦ Unit
    let x₀ : ∀ m, ι m → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ EuclideanSpace.single 0 1
    let rTilde : ∀ m, ι m → ℝ := fun _ _ ↦ 1
    let Ctilde : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    let cSeries : ∀ m, ι m → ℝ := fun m _ ↦ ∑' i : ℕ, Ctilde i * (ε m) ^ i
    let divTerm : EuclideanSpace ℝ (Fin 3) → ℝ := divMatrixField γ
    let r : ∀ m, ι m → ℝ := fun m k ↦ perforatedRadius 3 (ε m) (rTilde m k)
    let T : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun m ↦ interiorPerforationSet D (x₀ m) (r m)
    let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun m ↦ boundaryPerforationSet Sigma (x₀ m) (r m)
    let μ_eps : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun m ↦ perforationDensity (ε m) (x₀ m) (rTilde m) (cSeries m) divTerm
    let μ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    IsSeparatedBoundaryPartition 1 (3 / 4 : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) Γ Sigma ∧
    IsPreconnected (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Γ ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Sigma ∧
    IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin 3))) γ 1 1 ∧
    (∀ i j, ContDiff ℝ ∞ (fun x ↦ γ x i j)) ∧
    ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ φ ∧
    (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ m k, x₀ m k ∈ Sigma) ∧
    (∀ m ⦃k₁ k₂ : ι m⦄, k₁ ≠ k₂ → 2 * ε m ≤ dist (x₀ m k₁) (x₀ m k₂)) ∧
    (∀ m k, (1 : ℝ) ≤ rTilde m k ∧ rTilde m k ≤ 1) ∧
    (∀ i, |Ctilde i| ≤ 1) ∧
    (∀ m, (T m).Nonempty ∧ (S m).Nonempty) ∧
    (∀ m, (interiorObstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (T m)).Nonempty) ∧
    (∀ m, (obstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (S m)).Nonempty) ∧
    (∃ f : ℕ → StrongDual ℝ (W1p volume D 2),
      (∀ m u, f m u = ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
        μ_eps m x * W1p.value u x) ∧
      Tendsto (fun m ↦ ‖f m‖) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ‖(f m).comp (w1p0Submodule volume D 2).subtypeL‖) atTop (𝓝 0)) ∧
    AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma) ∧
    (∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma,
      0 ≤ μ x ∧ |μ x| ≤ 0) := by
  intro D hD Γ Sigma γ ψ φ hψ ε ι x₀ rTilde Ctilde cSeries divTerm r T S μ_eps μ
  refine ⟨annulusDomain3_partition_threeFourths,
    isPreconnected_annulus (by decide) 0 zero_lt_one (by norm_num),
    annulusDomain3_outer_pos, annulusDomain3_inner_pos, isUniformlyPositiveSymmetricOn_id3,
    fun _ _ ↦ contDiff_const, contDiff_const, contDiff_const,
    fun m ↦ by dsimp only [ε]; positivity, ?_,
    fun m _ ↦ by simp [x₀, Sigma],
    fun _ _ _ hne ↦ absurd rfl hne,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun i ↦ by dsimp only [Ctilde]; split_ifs <;> norm_num,
    ?_, ?_, ?_, ?_, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ ⟨le_rfl, abs_zero.le⟩⟩
  · have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      dsimp only [Function.comp_def, ε]; push_cast; ring
  · intro m
    have hr_pos : 0 < r m () := by
      dsimp only [r, rTilde, ε]
      exact perforatedRadius_pos (by positivity) zero_lt_one
    obtain ⟨y, hy, _⟩ := nonempty_ball_inter_annulus (x₀ m ()) (by simp [x₀]) hr_pos
    refine ⟨⟨y, ?_⟩, ⟨x₀ m (), ?_⟩⟩
    · dsimp only [T]
      rw [interiorPerforationSet_def, mem_inter_iff]
      exact ⟨mem_iUnion.mpr ⟨(), hy.1⟩, hy.2⟩
    · dsimp only [S]
      rw [boundaryPerforationSet_def, mem_inter_iff]
      exact ⟨mem_iUnion.mpr ⟨(), mem_ball_self hr_pos⟩, by simp [x₀, Sigma]⟩
  · intro m
    let w_fun : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 4 - ‖x‖ ^ 2
    have hw_cd : ContDiff ℝ ∞ w_fun := contDiff_const.sub (contDiff_norm_sq ℝ)
    let w : W1p volume D 2 := sobolevOfContDiff hD hw_cd
    refine ⟨w, ?_⟩
    rw [mem_interiorObstacleAdmissibleSet_iff, mem_homogenizedAdmissibleSet_iff]
    refine ⟨value_sub_sobolev_mem_scalarMixed_annulus ψ hψ hw_cd fun x hx ↦ ?_, ?_⟩
    · have hnx : ‖x‖ = 2 := mem_sphere_zero_iff_norm.mp hx
      dsimp only [w_fun, ψ]
      rw [hnx]
      norm_num
    · filter_upwards [value_sobolevOfContDiff_ae hD hw_cd] with x hx hxT
      rw [hx]
      dsimp only [T] at hxT
      rw [interiorPerforationSet_def, mem_inter_iff, mem_iUnion] at hxT
      rcases hxT.1 with ⟨_, hxball⟩
      rw [mem_ball, dist_eq_norm] at hxball
      have hr_le : r m () ≤ 1 / 4 := by
        dsimp only [r, rTilde, ε]
        rw [perforatedRadius_def, one_mul]
        have hexp : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
        rw [hexp, Real.rpow_two, div_pow, one_pow]
        exact one_div_le_one_div_of_le (by norm_num)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hx0_norm : ‖x₀ m ()‖ = 1 := by simp [x₀]
      have hnx : ‖x‖ ≤ 5 / 4 := by
        calc ‖x‖ = ‖(x - x₀ m ()) + x₀ m ()‖ := by abel_nf
          _ ≤ ‖x - x₀ m ()‖ + ‖x₀ m ()‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 := add_le_add (hxball.le.trans hr_le) hx0_norm.le
          _ = 5 / 4 := by norm_num
      dsimp only [w_fun, φ]
      nlinarith [norm_nonneg x]
  · intro m
    let w_fun : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 4 - ‖x‖ ^ 2
    have hw_cd : ContDiff ℝ ∞ w_fun := contDiff_const.sub (contDiff_norm_sq ℝ)
    let w : W1p volume D 2 := sobolevOfContDiff hD hw_cd
    refine ⟨w, ?_⟩
    rw [mem_obstacleAdmissibleSet_iff, mem_homogenizedAdmissibleSet_iff]
    refine ⟨value_sub_sobolev_mem_scalarMixed_annulus ψ hψ hw_cd fun x hx ↦ ?_, ?_⟩
    · have hnx : ‖x‖ = 2 := mem_sphere_zero_iff_norm.mp hx
      dsimp only [w_fun, ψ]
      rw [hnx]
      norm_num
    · filter_upwards [frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD hw_cd]
        with x hx hxS
      rw [hx]
      dsimp only [S] at hxS
      rw [boundaryPerforationSet_def, mem_inter_iff] at hxS
      have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxS.2
      dsimp only [w_fun, φ]
      rw [hnx]
      norm_num
  · have hc_eq : ∀ m, cSeries m () = 1 := fun m ↦ by
      dsimp only [cSeries]
      rw [tsum_eq_single 0]
      · simp [Ctilde]
      · intro i hi
        simp [Ctilde, hi]
    have hdiv_eq : divTerm = fun _ ↦ (3 : ℝ) := funext fun x ↦ divMatrixField_id3 x
    let c_fac : ℕ → ℝ := fun m ↦ (3 : ℝ) / (ε m * (ε m - 1))
    have hμ_eq : ∀ m x, μ_eps m x =
        c_fac m * (ball (EuclideanSpace.single (0 : Fin 3) 1) (ε m)).indicator (fun _ ↦ 1) x :=
      fun m x ↦ by
        dsimp only [μ_eps, c_fac, rTilde, x₀, ι]
        rw [perforationDensity_def, Fintype.sum_unique]
        change (cSeries m () * (1 : ℝ) ^ (3 - 2)) / (ε m * (1 : ℝ) ^ (3 - 2) - 1) * divTerm x *
            (1 / ε m) * (ball (EuclideanSpace.single (0 : Fin 3) 1) (ε m)).indicator (fun _ ↦ 1)
              x = _
        rw [hc_eq m, hdiv_eq]
        have hpow : ((1 : ℝ) ^ ((3 : ℕ) - 2)) = 1 := by norm_num
        have hε_ne : ε m ≠ 0 := by dsimp only [ε]; positivity
        have hε_sub : ε m - 1 ≠ 0 := by
          dsimp only [ε]
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        rw [hpow, mul_one, mul_one]
        field_simp [hε_ne, hε_sub]
    let μD := volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3)))
    have _ : IsFiniteMeasure μD := ⟨by
      rw [Measure.restrict_apply_univ]
      exact annulusDomain3_measure_lt_top⟩
    have h_memLp : ∀ m, MemLp (μ_eps m) 2 μD := fun m ↦ by
      let B : Set (EuclideanSpace ℝ (Fin 3)) :=
        ball (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (ε m)
      have hmeas : AEStronglyMeasurable (μ_eps m) μD := by
        have hind : Measurable (B.indicator (fun _ ↦ (1 : ℝ))) :=
          measurable_const.indicator isOpen_ball.measurableSet
        have hfun : μ_eps m = fun x ↦ c_fac m * B.indicator (fun _ ↦ (1 : ℝ)) x :=
          funext (hμ_eq m)
        rw [hfun]
        exact (hind.const_mul (c_fac m)).aestronglyMeasurable
      have h_bd : ∀ᵐ x ∂μD, ‖μ_eps m x‖ ≤ |c_fac m| := ae_of_all _ fun x ↦ by
        rw [hμ_eq m x, Real.norm_eq_abs, abs_mul]
        by_cases hx : x ∈ ball (EuclideanSpace.single (0 : Fin 3) 1) (ε m)
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
      exact MemLp.of_bound hmeas |c_fac m| h_bd
    let fLp : ℕ → Lp ℝ 2 μD := fun m ↦ (h_memLp m).toLp (μ_eps m)
    let f : ℕ → StrongDual ℝ (W1p volume D 2) := fun m ↦
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μD) (fLp m)).comp
        (W1p.valueL (mu := volume) (Omega := D) (p := 2))
    have hc_abs_le : ∀ m, |c_fac m| ≤ 6 / ε m := fun m ↦ by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
      have hε_le : ε m ≤ 1 / 2 := by
        dsimp only [ε]
        exact one_div_le_one_div_of_le (by norm_num) hm2
      have h1e : 1 / 2 ≤ 1 - ε m := by linarith
      have hden : |ε m * (ε m - 1)| = ε m * (1 - ε m) := by
        rw [abs_mul, abs_of_pos hε_pos, abs_of_nonpos (by linarith), neg_sub]
      dsimp only [c_fac]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), hden]
      have hlow : (1 / 2 : ℝ) * ε m ≤ ε m * (1 - ε m) := by
        rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left h1e hε_pos.le
      calc (3 : ℝ) / (ε m * (1 - ε m)) ≤ 3 / ((1 / 2 : ℝ) * ε m) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
        _ = 6 / ε m := by ring
    have hfLp_norm_sq : ∀ m, ‖fLp m‖ ^ 2 ≤ 48 * Real.pi * ε m := fun m ↦ by
      have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
      let B : Set (EuclideanSpace ℝ (Fin 3)) :=
        ball (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (ε m)
      have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
      have h1 : ‖fLp m‖ ^ 2 = ∫ x, (μ_eps m x) ^ 2 ∂μD := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(h_memLp m).coeFn_toLp] with x hx
        change (fLp m x) * (fLp m x) = μ_eps m x ^ 2
        rw [hx, sq]
      have h_int_B : Integrable (fun x ↦ (6 / ε m) ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) x)
          volume :=
        Integrable.const_mul
          ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).integrable_indicator
            hB_meas)
          _
      have h2 : ∫ x, (μ_eps m x) ^ 2 ∂μD ≤
          ∫ x, (6 / ε m) ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) x ∂volume := by
        have hset : ∫ x, (μ_eps m x) ^ 2 ∂μD ≤
            ∫ x, (6 / ε m) ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) x ∂μD := by
          refine integral_mono_ae ((h_memLp m).integrable_sq) h_int_B.restrict
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [hμ_eq m x, mul_pow]
          by_cases hx : x ∈ B
          · have hx' : x ∈ ball (EuclideanSpace.single (0 : Fin 3) 1) (ε m) := hx
            simp only [indicator_of_mem hx, indicator_of_mem hx', one_pow, mul_one]
            rw [← sq_abs (c_fac m)]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hc_abs_le m)
          · have hx' : x ∉ ball (EuclideanSpace.single (0 : Fin 3) 1) (ε m) := hx
            simp only [indicator_of_notMem hx, indicator_of_notMem hx',
              zero_pow (by decide : 2 ≠ 0), mul_zero, le_rfl]
        refine hset.trans ?_
        exact setIntegral_le_integral h_int_B (ae_of_all _ fun x ↦
          mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
      have h3 : ∫ x, (6 / ε m) ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) x ∂volume =
          48 * Real.pi * ε m := by
        rw [integral_const_mul, integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, EuclideanSpace.volume_ball_fin_three,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε_pos.le,
          ENNReal.toReal_ofReal (by positivity)]
        have hne : ε m ≠ 0 := hε_pos.ne'
        field_simp [hne]
        ring
      exact h1.le.trans (h2.trans_eq h3)
    have h_f_norm_le : ∀ m, ‖f m‖ ≤ ‖fLp m‖ := fun m ↦ by
      refine ContinuousLinearMap.opNorm_le_bound (f m) (norm_nonneg _) fun u ↦ ?_
      dsimp only [f, ContinuousLinearMap.comp_apply]
      rw [InnerProductSpace.toDual_apply_apply, W1p.valueL_apply, Real.norm_eq_abs]
      calc |⟪fLp m, W1p.value u⟫_ℝ| ≤ ‖fLp m‖ * ‖W1p.value u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖fLp m‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left (W1p.norm_value_le u) (norm_nonneg _)
    have h_ε_lim : Tendsto (fun m : ℕ ↦ 48 * Real.pi * ε m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hε : Tendsto ε atTop (𝓝 0) :=
        (h1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          dsimp only [Function.comp_def, ε]; push_cast; ring
      simpa [mul_zero] using hε.const_mul (48 * Real.pi)
    have h_sq_lim : Tendsto (fun m ↦ ‖fLp m‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hfLp_norm_sq h_ε_lim
    have h_norm_lim : Tendsto (fun m ↦ ‖fLp m‖) atTop (𝓝 0) := by
      have hrt := (Continuous.tendsto Real.continuous_sqrt 0).comp h_sq_lim
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg (fLp m))
    have hf_tendsto : Tendsto (fun m ↦ ‖f m‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) h_f_norm_le h_norm_lim
    refine ⟨f, ?_, hf_tendsto, ?_⟩
    · intro m u
      dsimp only [f, ContinuousLinearMap.comp_apply]
      rw [InnerProductSpace.toDual_apply_apply, W1p.valueL_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(h_memLp m).coeFn_toLp] with x hx
      change (W1p.value u x) * (fLp m x) = μ_eps m x * W1p.value u x
      rw [hx, mul_comm]
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hf_tendsto
      intro m
      calc ‖(f m).comp (w1p0Submodule volume D 2).subtypeL‖
          ≤ ‖f m‖ * ‖(w1p0Submodule volume D 2).subtypeL‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖f m‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _
            zero_le_one fun x ↦ by simp) (norm_nonneg _)
        _ = ‖f m‖ := mul_one _

end WeakPDEAndNonVacuity

/-! ### 3. Refutation of `Proposition \ref{prop}` via Weyl's Lemma and Analytic Continuation -/

section PropositionRefutation

/-- **Weyl-rigidity lemma on `annulusDomain3`**:
If $u \in W^{1,2}(D)$ is weakly harmonic on the connected 3D spherical shell `annulusDomain3`
(`WeakDivEllipticZero (fun _ ↦ 1) annulusDomain3 u`) and agrees a.e. with $1$ on a nonempty
open subset $U \subseteq D$, then $u = 1$ in $W^{1,2}(D)$. -/
theorem weaklyHarmonic_eq_const_of_eq_on_nonempty_open (u : W1p volume annulusDomain3 2)
    (hw : WeakDivEllipticZero (fun _ ↦ 1) annulusDomain3 u)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUD : U ⊆ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))
    (hu1 : ∀ᵐ x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
      x ∈ U → W1p.value u x = 1) :
    u = constW1p annulusDomain3_measure_lt_top 1 := by
  let D := annulusDomain3
  have hweak_harm : WeaklyHarmonicOn volume D (W1p.value u) := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨(W1p.hasWeakFDerivOn u).locallyIntegrableOn, fun φ ↦ ?_⟩
    rw [(W1p.hasWeakFDerivOn u).integral_laplacian_smul_eq_neg_integral_inner φ]
    have hcomm :
        (∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x, W1p.gradient u x⟫_ℝ) =
          ∫ x, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    rw [hcomm, ← TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
      φ (W1p.gradient u) φ.tsupport_subset]
    have hmat :
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
            ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
          ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) (W1p.gradient u x),
              Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
                (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)⟫_ℝ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hid (ξ : EuclideanSpace ℝ (Fin 3)) :
          Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ = ξ := by
        rw [Matrix.toEuclideanCLM_apply]
        ext i
        simp [Matrix.toEuclideanLin]
      dsimp only
      rw [hid (W1p.gradient u x), hid (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)]
    rw [hmat, hw φ, neg_zero]
  obtain ⟨v, hv_harm, huv⟩ := hweak_harm.exists_harmonicOnNhd_ae_eq
  have hvU_ae : v =ᵐ[volume.restrict U] fun _ ↦ (1 : ℝ) := by
    have hle : volume.restrict U ≤ volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))) :=
      Measure.restrict_mono hUD le_rfl
    have hu1_U : ∀ᵐ x ∂volume.restrict U, W1p.value u x = 1 := by
      filter_upwards [ae_restrict_mem hU.measurableSet, hu1.filter_mono (ae_mono hle)]
        with x hxU hfun
      exact hfun hxU
    exact (huv.filter_mono (ae_mono hle)).symm.trans hu1_U
  have hv_an : AnalyticOnNhd ℝ v (D : Set (EuclideanSpace ℝ (Fin 3))) := hv_harm.analyticOnNhd
  have hv_cont : ContinuousOn v U := hv_an.continuousOn.mono hUD
  have hv_eq_U : EqOn v (fun _ ↦ (1 : ℝ)) U :=
    Measure.eqOn_open_of_ae_eq hvU_ae hU hv_cont continuous_const.continuousOn
  obtain ⟨z₀, hz₀⟩ := hUne
  have hv_eq_D : EqOn v (fun _ ↦ (1 : ℝ)) (D : Set (EuclideanSpace ℝ (Fin 3))) :=
    hv_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isPreconnected_annulus (by decide) 0 zero_lt_one (by norm_num)) (hUD hz₀)
      (eventually_of_mem (hU.mem_nhds hz₀) hv_eq_U)
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [huv, value_constW1p_ae annulusDomain3_measure_lt_top 1,
    ae_restrict_mem D.isOpen.measurableSet] with x hx_uv hx_c hxD
  rw [hx_uv, hv_eq_D hxD, hx_c]

/-- **Literal refutation of the global corrector claim on `annulusDomain3` for arbitrary
perforations**:
For ANY positive scale sequence `ε m > 0`, ANY nonempty index types `ι m`, ANY centers
`x₀ m k ∈ Σ = S_1(0)`, and ANY positive coefficients `rTilde m k > 0`, there exists NO sequence
`w : ℕ → W1p volume annulusDomain3 2` satisfying `w m = 1` a.e. on `T_m`,
`WeakDivEllipticZero (fun _ ↦ 1) annulusDomain3 (w m)`, and weak convergence `w m ⇀ 0` in
`W^{1,2}(annulusDomain3)`. -/
theorem refute_proposition_prop_annulus3
    (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (ι : ℕ → Type*) (hι : ∀ m, Nonempty (ι m))
    (x₀ : ∀ m, ι m → EuclideanSpace ℝ (Fin 3)) (hx₀ : ∀ m k, x₀ m k ∈ sphere 0 1)
    (rTilde : ∀ m, ι m → ℝ) (hr : ∀ m k, 0 < rTilde m k) :
    ¬ ∃ w : ℕ → W1p volume annulusDomain3 2,
      (∀ m, ∀ᵐ x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
        x ∈ interiorPerforationSet annulusDomain3 (x₀ m)
            (fun k ↦ perforatedRadius 3 (ε m) (rTilde m k)) →
          W1p.value (w m) x = 1) ∧
      (∀ m, WeakDivEllipticZero (fun _ ↦ 1) annulusDomain3 (w m)) ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume annulusDomain3 2) (w m)) atTop (𝓝 0) := by
  rintro ⟨w, hpr1, hpr2, hpr4⟩
  have hw_const : ∀ m, w m = constW1p annulusDomain3_measure_lt_top 1 := fun m ↦ by
    obtain ⟨k⟩ := hι m
    let r_mk : ℝ := perforatedRadius 3 (ε m) (rTilde m k)
    have hr_pos : 0 < r_mk := perforatedRadius_pos (hε m) (hr m k)
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      ball (x₀ m k) r_mk ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
    have hU_open : IsOpen U := isOpen_ball.inter annulusDomain3.isOpen
    obtain ⟨y, hy, _⟩ := nonempty_ball_inter_annulus (x₀ m k) (hx₀ m k) hr_pos
    have hU_sub_T : U ⊆ interiorPerforationSet annulusDomain3 (x₀ m)
        (fun j ↦ perforatedRadius 3 (ε m) (rTilde m j)) := fun z hz ↦ by
      rw [interiorPerforationSet_def, mem_inter_iff]
      exact ⟨mem_iUnion.mpr ⟨k, hz.1⟩, hz.2⟩
    exact weaklyHarmonic_eq_const_of_eq_on_nonempty_open (w m) (hpr2 m) hU_open ⟨y, hy⟩
      Set.inter_subset_right ((hpr1 m).mono fun _ hz hxU ↦ hz (hU_sub_T hxU))
  let c1 : W1p volume annulusDomain3 2 := constW1p annulusDomain3_measure_lt_top 1
  have hlim_c : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ (W1p volume annulusDomain3 2) c1) atTop
      (𝓝 0) := hpr4.congr fun m ↦ congrArg _ (hw_const m)
  have hc_weak0 : toWeakSpace ℝ (W1p volume annulusDomain3 2) c1 = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds (x := toWeakSpace ℝ (W1p volume annulusDomain3 2) c1)) hlim_c
  have hc_zero : c1 = 0 := by
    have h0 : toWeakSpace ℝ (W1p volume annulusDomain3 2) c1 =
        toWeakSpace ℝ (W1p volume annulusDomain3 2) 0 := by simpa only [map_zero] using hc_weak0
    exact (toWeakSpace ℝ (W1p volume annulusDomain3 2)).injective h0
  have hvol_zero :
      (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) univ = 0 := by
    have hae : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) =ᵐ[
        volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      have hval0 : W1p.value (0 : W1p volume annulusDomain3 2) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      filter_upwards [value_constW1p_ae annulusDomain3_measure_lt_top 1,
        Lp.coeFn_zero ℝ 2 (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))]
        with x hx1 hz
      have hx0 : W1p.value (constW1p annulusDomain3_measure_lt_top 1) x = 0 := by
        change W1p.value c1 x = 0
        rw [hc_zero, hval0, hz, Pi.zero_apply]
      rw [← hx1, hx0, Pi.zero_apply]
    have hneq : ∀ᵐ _x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), False :=
      hae.mono fun _ h ↦ one_ne_zero h
    have h_empty := ae_iff.mp hneq
    simpa only [not_false_eq_true, Set.ofPred_true] using h_empty
  obtain ⟨y, hy, _⟩ := nonempty_ball_inter_annulus (EuclideanSpace.single 0 1) (by simp) zero_lt_one
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp annulusDomain3.isOpen y hy.2
  have hball_pos : 0 < volume (ball y ρ) := Metric.measure_ball_pos volume y hρ_pos
  have hle0 : volume (ball y ρ) ≤ 0 := by
    have h1 : (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) (ball y ρ) ≤ 0 :=
      (measure_mono (subset_univ _)).trans_eq hvol_zero
    rwa [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hρ_sub] at h1
  exact hball_pos.not_ge hle0

/-- **Full refutation witness on `annulusDomain3`**:
There exists a concrete configuration `(D, Γ, Sigma, γ, ψ, φ, ε, ι, x₀, rTilde, Ctilde, μ)`
satisfying all standing hypotheses ($C^{1,\alpha}$ separated boundary partition, preconnectedness,
positive surface measures, uniform ellipticity and smoothness, scale/separation bounds, series and
divergence-based density, $H^{-1}(D)$ and $(W^{1,2}(D))^*$ convergence $\mu_m\, dx \to \mu\, dS_x$,
and admissibility nonemptiness) for which NO corrector sequence `w : ℕ → W1p volume D 2` satisfies
`w_m = 1` on $T_m$, `WeakDivEllipticZero γ D (w m)`, uniform $L^\infty$ bound, weak convergence
`w_m ⇀ 0` in $W^{1,2}(D)$, and the asymptotic upper/lower test-function pairings. -/
theorem refute_proposition_prop_witness :
    ∃ (D : Opens (EuclideanSpace ℝ (Fin 3)))
      (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin 3))))
      (Γ Sigma : Set (EuclideanSpace ℝ (Fin 3)))
      (γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hψ : ContDiff ℝ ∞ ψ)
      (ε : ℕ → ℝ)
      (ι : ℕ → Type)
      (hι_fin : ∀ m, Fintype (ι m))
      (x₀ : ∀ m, ι m → EuclideanSpace ℝ (Fin 3))
      (rTilde : ∀ m, ι m → ℝ)
      (Ctilde : ℕ → ℝ)
      (μ : EuclideanSpace ℝ (Fin 3) → ℝ),
      let r := fun m k ↦ perforatedRadius 3 (ε m) (rTilde m k)
      let T := fun m ↦ interiorPerforationSet D (x₀ m) (r m)
      let S := fun m ↦ boundaryPerforationSet Sigma (x₀ m) (r m)
      let cSeries := fun m (_ : ι m) ↦ ∑' i : ℕ, Ctilde i * (ε m) ^ i
      let μ_eps := fun m ↦
        @perforationDensity 3 (ι m) (hι_fin m) (ε m) (x₀ m) (rTilde m) (cSeries m)
          (divMatrixField γ)
      IsSeparatedBoundaryPartition 1 (3 / 4 : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) Γ Sigma ∧
      IsPreconnected (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
      0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Γ ∧
      0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Sigma ∧
      IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin 3))) γ 1 1 ∧
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ γ x i j)) ∧ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ φ ∧
      (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ m, Nonempty (ι m)) ∧
      (∀ m k, x₀ m k ∈ Sigma) ∧
      (∀ m ⦃k₁ k₂ : ι m⦄, k₁ ≠ k₂ → 2 * ε m ≤ dist (x₀ m k₁) (x₀ m k₂)) ∧
      (∀ m k, (1 : ℝ) ≤ rTilde m k ∧ rTilde m k ≤ 1) ∧
      (∀ i, |Ctilde i| ≤ 1) ∧
      (∀ m, (T m).Nonempty ∧ (S m).Nonempty) ∧
      (∀ m, (interiorObstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (T m)).Nonempty) ∧
      (∀ m, (obstacleAdmissibleSet (by decide) hD Γ ψ φ hψ (S m)).Nonempty) ∧
      (∃ f : ℕ → StrongDual ℝ (W1p volume D 2),
        (∀ m u, f m u = ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
          μ_eps m x * W1p.value u x) ∧
        Tendsto (fun m ↦ ‖f m‖) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ‖(f m).comp (w1p0Submodule volume D 2).subtypeL‖) atTop (𝓝 0)) ∧
      AEStronglyMeasurable μ
        ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma) ∧
      (∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))).restrict Sigma,
        0 ≤ μ x ∧ |μ x| ≤ 0) ∧
      ¬ ∃ w : ℕ → W1p volume D 2,
        (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
          x ∈ T m → W1p.value (w m) x = 1) ∧
        (∀ m, WeakDivEllipticZero γ D (w m)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
          |W1p.value (w m) x| ≤ C) ∧
        Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (w m)) atTop (𝓝 0) ∧
        (∀ (v : ℕ → W1p volume D 2) (v_lim : W1p volume D 2) (C_v : ℝ),
          (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
            x ∈ T m → 0 ≤ W1p.value (v m) x) →
          (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
            |W1p.value (v m) x| ≤ C_v) →
          Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (v m)) atTop
            (𝓝 (toWeakSpace ℝ (W1p volume D 2) v_lim)) →
          ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
            (∀ x ∈ Γ, η x = 0) →
            ((-∫ x in Sigma, frontierTraceEuclidL (by decide) hD v_lim x * η x * μ x
                ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ) : EReal) ≤
              Filter.liminf (fun m ↦
                ((∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
                    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient (w m) x),
                      Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient (v m) x)⟫_ℝ * η x :
                        ℝ) : EReal)) atTop) ∧
        (∀ (v : ℕ → W1p volume D 2) (v_lim : W1p volume D 2) (C_v : ℝ),
          (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
            x ∈ T m → W1p.value (v m) x = 0) →
          (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))),
            |W1p.value (v m) x| ≤ C_v) →
          Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (v m)) atTop
            (𝓝 (toWeakSpace ℝ (W1p volume D 2) v_lim)) →
          ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
            (∀ x ∈ Γ, η x = 0) →
            Tendsto (fun m ↦
              ∫ x in (D : Set (EuclideanSpace ℝ (Fin 3))),
                ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient (w m) x),
                  Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient (v m) x)⟫_ℝ * η x)
              atTop
              (𝓝 (-∫ x in Sigma, frontierTraceEuclidL (by decide) hD v_lim x * η x * μ x
                ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))))) := by
  have hnv := standingHypotheses_nonvacuous_annulus3
  refine ⟨annulusDomain3, annulusDomain3_lipschitz, sphere 0 2, sphere 0 1,
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, contDiff_const,
    fun m ↦ 1 / ((m : ℝ) + 2), fun _ ↦ Unit, fun _ ↦ inferInstance,
    fun _ _ ↦ EuclideanSpace.single 0 1, fun _ _ ↦ 1,
    fun i ↦ if i = 0 then 1 else 0, fun _ ↦ 0, ?_⟩
  refine ⟨hnv.1, hnv.2.1, hnv.2.2.1, hnv.2.2.2.1, hnv.2.2.2.2.1, hnv.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.1,
    fun _ ↦ ⟨()⟩, hnv.2.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  rintro ⟨w, h1, h2, _, h4, _, _⟩
  exact refute_proposition_prop_annulus3
    (fun m ↦ 1 / ((m : ℝ) + 2)) (fun m ↦ by positivity)
    (fun _ ↦ Unit) (fun _ ↦ ⟨()⟩)
    (fun _ _ ↦ EuclideanSpace.single 0 1) (fun _ _ ↦ by simp)
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    ⟨w, h1, h2, h4⟩

end PropositionRefutation

/-! ### 4. Discontinuity of the Section 3 Ansatz `` -/

section Osf1Discontinuity

/-- Corrector cell ansatz for $\gamma \equiv I$ in dimension $n = 3$, using the Euclidean
fundamental solution `newtonianKernel 3 (x - p₀) = (4 * π * ‖x - p₀‖)⁻¹` of $-\Delta$. -/
def osf1Euclid3 (p₀ : EuclideanSpace ℝ (Fin 3)) (r ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x - p₀‖ ≤ r then 1
  else if ‖x - p₀‖ < ε then
    (newtonianKernel 3 (x - p₀) - ε⁻¹) / (r⁻¹ - ε⁻¹)
  else 0

/-- Definitional unfolding of `osf1Euclid3`. -/
theorem osf1Euclid3_def (p₀ : EuclideanSpace ℝ (Fin 3)) (r ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    osf1Euclid3 p₀ r ε x =
      if ‖x - p₀‖ ≤ r then 1
      else if ‖x - p₀‖ < ε then
        (newtonianKernel 3 (x - p₀) - ε⁻¹) / (r⁻¹ - ε⁻¹)
      else 0 := by
  dsimp only [osf1Euclid3]

/-- With $p_0 = (1, 0, 0) \in \Sigma$, $r = 1/4$, and $\varepsilon = 1/2$, `osf1Euclid3 p₀ r ε`
jumps across the interior sphere $\partial B_\varepsilon(p_0) \cap D$ (taking values $< -1/2$ on
the inner side and $0$ on the outer side), and agrees a.e. on `annulusDomain3` with NO continuous
function. -/
theorem erratum_osf1_discontinuous :
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let r : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    ¬ ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (osf1Euclid3 p₀ r ε) =ᵐ[
        volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))] f := by
  intro p₀ r ε ⟨f, hf_cont, hf_ae⟩
  let y : EuclideanSpace ℝ (Fin 3) := (3 / 2 : ℝ) • p₀
  have hp0_norm : ‖p₀‖ = 1 := by simp [p₀]
  have hyD : y ∈ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp only [annulusDomain3, Opens.coe_mk, Set.mem_sdiff, mem_ball, mem_closedBall, not_le,
      dist_zero_right, y, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      hp0_norm, mul_one]
    norm_num
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp annulusDomain3.isOpen y hyD
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ :=
    Metric.continuousOn_iff.mp hf_cont y hyD (1 / 4) (by norm_num)
  let δ : ℝ := min (min δ₀ δ₁) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by norm_num)
  have hδ_le₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_eig : δ ≤ 1 / 8 := min_le_right _ _
  let η : ℝ := δ / 2
  let ρ : ℝ := η / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hρ_pos : 0 < ρ := half_pos hη_pos
  have hη_le : η ≤ 1 / 16 := by dsimp only [η]; linarith
  have hρ_le : ρ ≤ 1 / 32 := by dsimp only [ρ]; linarith
  have hηρ_lt : η + ρ < δ := by dsimp only [η, ρ]; linarith
  have exists_eq_on_ball :
      ∀ c, ball c ρ ⊆ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) →
        ∃ z ∈ ball c ρ, osf1Euclid3 p₀ r ε z = f z := by
    intro c hcD
    by_contra! hne
    have hbad : (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))
        (ball c ρ) = 0 := by
      have hae : ∀ᵐ z ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
          z ∉ ball c ρ := by
        filter_upwards [hf_ae] with z hfz hz
        exact hne z hz hfz
      rw [ae_iff] at hae
      simpa only [not_not, Set.ofPred_mem_eq] using hae
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hcD] at hbad
    exact (Metric.measure_ball_pos volume c hρ_pos).ne' hbad
  let y_in : EuclideanSpace ℝ (Fin 3) := (3 / 2 - η) • p₀
  let y_out : EuclideanSpace ℝ (Fin 3) := (3 / 2 + η) • p₀
  have hy_in_dist : dist y_in y = η := by
    rw [dist_eq_norm]
    have hsub : y_in - y = (-η) • p₀ := by dsimp only [y_in, y]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos, hp0_norm, mul_one]
  have hy_out_dist : dist y_out y = η := by
    rw [dist_eq_norm]
    have hsub : y_out - y = η • p₀ := by dsimp only [y_out, y]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le, hp0_norm, mul_one]
  have hy_in_p0 : ‖y_in - p₀‖ = 1 / 2 - η := by
    have hsub : y_in - p₀ = (1 / 2 - η) • p₀ := by dsimp only [y_in]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), hp0_norm, mul_one]
  have hy_out_p0 : ‖y_out - p₀‖ = 1 / 2 + η := by
    have hsub : y_out - p₀ = (1 / 2 + η) • p₀ := by dsimp only [y_out]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), hp0_norm, mul_one]
  have hin_ball : ball y_in ρ ⊆ ball y δ₀ := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    exact (dist_triangle z y_in y).trans_lt (by linarith)
  have hout_ball : ball y_out ρ ⊆ ball y δ₀ := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    exact (dist_triangle z y_out y).trans_lt (by linarith)
  obtain ⟨z₁, hz₁_ball, hz₁_eq⟩ := exists_eq_on_ball y_in (hin_ball.trans hδ₀_ball)
  obtain ⟨z₂, hz₂_ball, hz₂_eq⟩ := exists_eq_on_ball y_out (hout_ball.trans hδ₀_ball)
  have hz₁_dist : dist z₁ y < δ₁ := by
    rw [mem_ball] at hz₁_ball
    exact (dist_triangle z₁ y_in y).trans_lt (by linarith)
  have hz₂_dist : dist z₂ y < δ₁ := by
    rw [mem_ball] at hz₂_ball
    exact (dist_triangle z₂ y_out y).trans_lt (by linarith)
  have hz₁_cont : dist (f z₁) (f y) < 1 / 4 :=
    hδ₁_cont z₁ (hδ₀_ball (hin_ball hz₁_ball)) hz₁_dist
  have hz₂_cont : dist (f z₂) (f y) < 1 / 4 :=
    hδ₁_cont z₂ (hδ₀_ball (hout_ball hz₂_ball)) hz₂_dist
  have hz₁_norm_lt : ‖z₁ - p₀‖ < ε := by
    rw [mem_ball, dist_eq_norm] at hz₁_ball
    calc ‖z₁ - p₀‖ = ‖(z₁ - y_in) + (y_in - p₀)‖ := by abel_nf
      _ ≤ ‖z₁ - y_in‖ + ‖y_in - p₀‖ := norm_add_le _ _
      _ < ρ + (1 / 2 - η) := by linarith
      _ < ε := by dsimp only [ε, ρ]; linarith
  have hz₁_norm_gt : r < ‖z₁ - p₀‖ := by
    rw [mem_ball, dist_eq_norm] at hz₁_ball
    have htri : ‖y_in - p₀‖ ≤ ‖z₁ - p₀‖ + ‖z₁ - y_in‖ := by
      have heq : y_in - p₀ = (z₁ - p₀) - (z₁ - y_in) := by abel
      calc ‖y_in - p₀‖ = ‖(z₁ - p₀) - (z₁ - y_in)‖ := congrArg norm heq
        _ ≤ ‖z₁ - p₀‖ + ‖z₁ - y_in‖ := norm_sub_le _ _
    dsimp only [r]
    linarith [hy_in_p0]
  have hz₁_val : f z₁ < -1 / 2 := by
    rw [← hz₁_eq]
    dsimp only [osf1Euclid3]
    split_ifs
    · linarith [hz₁_norm_gt]
    · rw [TauCeti.newtonianKernel_three]
      have hpi : (3 : ℝ) < 4 * Real.pi * ‖z₁ - p₀‖ := by
        have h1' : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h2' : (1 / 4 : ℝ) < ‖z₁ - p₀‖ := hz₁_norm_gt
        nlinarith
      have hinv : (4 * Real.pi * ‖z₁ - p₀‖)⁻¹ < 1 / 3 := by
        simpa only [one_div] using inv_strictAnti₀ (by norm_num) hpi
      dsimp only [r, ε] at hinv ⊢
      linarith
  have hz₂_norm_gt : ε < ‖z₂ - p₀‖ := by
    rw [mem_ball, dist_eq_norm] at hz₂_ball
    have htri : ‖y_out - p₀‖ ≤ ‖z₂ - p₀‖ + ‖z₂ - y_out‖ := by
      have heq : y_out - p₀ = (z₂ - p₀) - (z₂ - y_out) := by abel
      calc ‖y_out - p₀‖ = ‖(z₂ - p₀) - (z₂ - y_out)‖ := congrArg norm heq
        _ ≤ ‖z₂ - p₀‖ + ‖z₂ - y_out‖ := norm_sub_le _ _
    dsimp only [ε, ρ] at hz₂_ball ⊢
    linarith [hy_out_p0]
  have hz₂_val : f z₂ = 0 := by
    rw [← hz₂_eq]
    dsimp only [osf1Euclid3]
    have hrε : r < ε := by dsimp only [r, ε]; norm_num
    split_ifs <;> first | rfl | linarith [hz₂_norm_gt, hrε]
  rw [Real.dist_eq] at hz₁_cont hz₂_cont
  linarith [(abs_lt.mp hz₁_cont).1, (abs_lt.mp hz₂_cont).2]

end Osf1Discontinuity

end Papers.arxiv_2104_06877
