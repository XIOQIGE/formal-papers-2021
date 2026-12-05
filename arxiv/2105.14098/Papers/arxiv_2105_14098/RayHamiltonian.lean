module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098, https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Ray Tracing and Fermat's Variational Principle (`arXiv:2105.14098`)

Formalization of Section 5.1 (``) of Ashkan Javaherian and Ben Cox,
*Ray-based inversion accounting for scattering for biomedical ultrasound tomography*
(`RayToWave_v3.tex`), establishing the coupled ray equations along eikonal characteristics,
Fermat's acoustic-length minimization principle (both globally in homogeneous media and via the
first variation / Euler–Lagrange equation in heterogeneous $C^1$ media), the ray kinetic/potential
energies and Lagrangian/Hamiltonian Legendre duality, and conservation and equivalence of the
Hamiltonian bicharacteristic system on the zero-energy shell $H(\mathbf{x}, \mathbf{k}) = 0$.

The companion module `Papers.arxiv_2105_14098.RayTransport` develops Section 3.4 (WKB lossy
Helmholtz decomposition, dispersive eikonal, phase/absorption integrals, transport equation, and
Green's law).

## Main declarations

- **Coupled Ray Equations & Characteristics (``)**:
  `Papers.arxiv_2105_14098.SatisfiesRayEquationsOn`,
  `Papers.arxiv_2105_14098.satisfiesRayEquationsOn_gradient_of_eikonal`.
- **Fermat's Principle & First Variation (``,
  ``)**:
  `Papers.arxiv_2105_14098.acousticLength`, `Papers.arxiv_2105_14098.straightSegment`,
  `Papers.arxiv_2105_14098.homog_acousticLength_ge_norm_sub`,
  `Papers.arxiv_2105_14098.homog_acousticLength_straightSegment`,
  `Papers.arxiv_2105_14098.hasDerivAt_acousticLength`,
  `Papers.arxiv_2105_14098.hasDerivAt_acousticLength_of_contDiff`,
  `Papers.arxiv_2105_14098.firstVariation_acousticLength_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2105_14098.eulerLagrange_iff_satisfiesRayEquationsOn`.
- **Ray Lagrangian, Legendre Duality & Hamiltonian Bicharacteristics**:
  `Papers.arxiv_2105_14098.rayKineticEnergy`, `Papers.arxiv_2105_14098.rayPotentialEnergy`,
  `Papers.arxiv_2105_14098.rayLagrangian`,
  `Papers.arxiv_2105_14098.rayLagrangian_eq_half_mul`,
  `Papers.arxiv_2105_14098.rayHamiltonian`,
  `Papers.arxiv_2105_14098.legendre_rayLagrangian_eq_rayHamiltonian`,
  `Papers.arxiv_2105_14098.rayHamiltonian_smul_eq_add_energies`,
  `Papers.arxiv_2105_14098.gradient_rayHamiltonian_momentum`,
  `Papers.arxiv_2105_14098.neg_gradient_rayHamiltonian_position`,
  `Papers.arxiv_2105_14098.mul_norm_le_rayLagrangian`,
  `Papers.arxiv_2105_14098.rayLagrangian_eq_mul_norm_iff`,
  `Papers.arxiv_2105_14098.integral_rayLagrangian_eq_acousticLength`,
  `Papers.arxiv_2105_14098.SatisfiesHamiltonEquationsOn`,
  `Papers.arxiv_2105_14098.hasDerivAt_rayHamiltonian_zero`,
  `Papers.arxiv_2105_14098.rayHamiltonian_const_of_satisfiesHamiltonEquationsOn`,
  `Papers.arxiv_2105_14098.rayHamiltonian_eq_zero_iff`,
  `Papers.arxiv_2105_14098.norm_kRay_eq_of_satisfiesHamiltonEquationsOn`,
  `Papers.arxiv_2105_14098.satisfiesHamiltonEquationsOn_iff_satisfiesRayEquationsOn`.

## Source correspondence

- ``, `` (`RayToWave_v3.tex` lines 548–556):
  `SatisfiesRayEquationsOn`, `satisfiesRayEquationsOn_gradient_of_eikonal`.
- ``, `` (`RayToWave_v3.tex` lines 557–563):
  `acousticLength`, `straightSegment`, `homog_acousticLength_ge_norm_sub`,
  `homog_acousticLength_straightSegment`, `hasDerivAt_acousticLength`,
  `firstVariation_acousticLength_eq_zero_of_isLocalMin`,
  `eulerLagrange_iff_satisfiesRayEquationsOn`.
- Ray Lagrangian/Hamiltonian system and zero-energy shell equivalence
  (`RayToWave_v3.tex` lines 564–571):
  `rayKineticEnergy`, `rayPotentialEnergy`, `rayLagrangian`, `rayHamiltonian`,
  `legendre_rayLagrangian_eq_rayHamiltonian`, `rayHamiltonian_smul_eq_add_energies`,
  `gradient_rayHamiltonian_momentum`, `neg_gradient_rayHamiltonian_position`,
  `mul_norm_le_rayLagrangian`, `rayLagrangian_eq_mul_norm_iff`,
  `integral_rayLagrangian_eq_acousticLength`, `SatisfiesHamiltonEquationsOn`,
  `hasDerivAt_rayHamiltonian_zero`, `rayHamiltonian_const_of_satisfiesHamiltonEquationsOn`,
  `rayHamiltonian_eq_zero_iff`, `norm_kRay_eq_of_satisfiesHamiltonEquationsOn`,
  `satisfiesHamiltonEquationsOn_iff_satisfiesRayEquationsOn`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14098

/-! ### Private calculus helpers -/

section PrivateHelpers

variable {d : ℕ}

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma gradient_comp_scalar {F : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F (q x))
    (hq : DifferentiableAt ℝ q x) :
    gradient (F ∘ q) x = deriv F (q x) • gradient q x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hfd : fderiv ℝ (F ∘ q) x = deriv F (q x) • fderiv ℝ q x :=
    (hF.hasDerivAt.comp_hasFDerivAt x hq.hasFDerivAt).fderiv
  rw [inner_gradient_left, hfd, smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

private lemma integral_inner_deriv_eq_neg {a b : ℝ}
    {u u' v v' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ s ∈ [[a, b]], HasDerivAt u (u' s) s)
    (hv : ∀ s ∈ [[a, b]], HasDerivAt v (v' s) s)
    (hu' : ContinuousOn u' [[a, b]]) (hv' : ContinuousOn v' [[a, b]])
    (hva : v a = 0) (hvb : v b = 0) :
    ∫ s in a..b, ⟪u s, v' s⟫ = -∫ s in a..b, ⟪u' s, v s⟫ := by
  have hu_cont : ContinuousOn u [[a, b]] := fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v [[a, b]] := fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun s ↦ ⟪u' s, v s⟫) volume a b :=
    (hu'.inner hv_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ ⟪u s, v' s⟫) volume a b :=
    (hu_cont.inner hv').intervalIntegrable
  have hftc : ∫ s in a..b, (⟪u' s, v s⟫ + ⟪u s, v' s⟫) = ⟪u b, v b⟫ - ⟪u a, v a⟫ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by simpa only [add_comm] using (hu s hs).inner ℝ (hv s hs))
      (hint1.add hint2)
  rw [hva, hvb, inner_zero_right, inner_zero_right, sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

end PrivateHelpers

/-! ### Section 5.1: Ray Equations, Fermat's Principle, Lagrangian & Hamiltonian Equivalence -/

section RayHamiltonian

variable {d : ℕ}

/-- Coupled first-order ray equations $d\mathbf{x}/ds = \mathbf{k}/k(\mathbf{x})$,
$d\mathbf{k}/ds = \nabla k(\mathbf{x})$ along a parameter set $I \subseteq \mathbb{R}$. -/
def SatisfiesRayEquationsOn (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
    HasDerivAt kRay (gradient k (xRay s)) s

lemma satisfiesRayEquationsOn_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    SatisfiesRayEquationsOn k xRay kRay I =
      (∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
        HasDerivAt kRay (gradient k (xRay s)) s) := rfl

@[simp, grind =]
lemma satisfiesRayEquationsOn_iff {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} :
    SatisfiesRayEquationsOn k xRay kRay I ↔
      ∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
        HasDerivAt kRay (gradient k (xRay s)) s := Iff.rfl

/-- **Eikonal Characteristic Ray Theorem**: if $\varphi$ is $C^2$ on an open set $U$, $k > 0$ is
differentiable on $U$ with $\|\nabla\varphi(x)\| = k(x)$ on $U$, and $\mathbf{x}(s) \in U$ solves
$d\mathbf{x}/ds = \nabla\varphi(\mathbf{x}(s)) / k(\mathbf{x}(s))$ on $I$, then $\mathbf{x}$ has
unit speed $\|\mathbf{x}'(s)\| = 1$ and $(\mathbf{x}(s), \nabla\varphi(\mathbf{x}(s)))$ satisfies
the coupled ray equations `SatisfiesRayEquationsOn`. -/
theorem satisfiesRayEquationsOn_gradient_of_eikonal {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {φ k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hk_diff : DifferentiableOn ℝ k U)
    (hk_pos : ∀ x ∈ U, 0 < k x) (heik : ∀ x ∈ U, ‖gradient φ x‖ = k x)
    {xRay : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hxRay : ∀ s ∈ I, xRay s ∈ U ∧ HasDerivAt xRay ((k (xRay s))⁻¹ • gradient φ (xRay s)) s) :
    (∀ s ∈ I, ‖deriv xRay s‖ = 1) ∧
      SatisfiesRayEquationsOn k xRay (fun s ↦ gradient φ (xRay s)) I := by
  refine ⟨fun s hs ↦ ?_, satisfiesRayEquationsOn_iff.mpr fun s hs ↦ ⟨(hxRay s hs).2, ?_⟩⟩
  · obtain ⟨hxU, hxD⟩ := hxRay s hs
    have hk0 : 0 < k (xRay s) := hk_pos (xRay s) hxU
    rw [hxD.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk0),
      heik (xRay s) hxU, inv_mul_cancel₀ hk0.ne']
  · obtain ⟨hxU, hxD⟩ := hxRay s hs
    set x := xRay s
    have hnhds : U ∈ 𝓝 x := hU.mem_nhds hxU
    have hφ2 : ContDiffAt ℝ 2 φ x := (hφ x hxU).contDiffAt hnhds
    have hg_diff : DifferentiableAt ℝ (gradient φ) x :=
      differentiableAt_gradient_of_contDiffAt_two hφ2
    have hk_at : DifferentiableAt ℝ k x := hk_diff.differentiableAt hnhds
    have hk0 : 0 < k x := hk_pos x hxU
    have hchain : HasDerivAt (fun t ↦ gradient φ (xRay t))
        (fderiv ℝ (gradient φ) x ((k x)⁻¹ • gradient φ x)) s :=
      hg_diff.hasFDerivAt.comp_hasDerivAt s hxD
    have hvec : fderiv ℝ (gradient φ) x ((k x)⁻¹ • gradient φ x) = gradient k x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hev : (fun y ↦ ‖gradient φ y‖ ^ 2) =ᶠ[𝓝 x] fun y ↦ k y ^ 2 := by
        filter_upwards [hnhds] with y hy
        rw [heik y hy]
      have hfd_eq : fderiv ℝ (fun y ↦ ‖gradient φ y‖ ^ 2) x v =
          fderiv ℝ (fun y ↦ k y ^ 2) x v := by
        rw [hev.fderiv_eq]
      have hlhs : fderiv ℝ (fun y ↦ ‖gradient φ y‖ ^ 2) x v =
          2 * ⟪gradient φ x, fderiv ℝ (gradient φ) x v⟫ := by
        rw [hg_diff.hasFDerivAt.norm_sq.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat]
      have hrhs : fderiv ℝ (fun y ↦ k y ^ 2) x v = 2 * k x * ⟪gradient k x, v⟫ := by
        have hsq : (fun y ↦ k y ^ 2) = fun y ↦ k y * k y := funext fun y ↦ sq (k y)
        rw [hsq, fderiv_fun_mul hk_at hk_at]
        simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left]
        ring
      rw [hlhs, hrhs] at hfd_eq
      rw [map_smul, real_inner_smul_left, EuclideanGeometry.inner_fderiv_gradient_symm hφ2,
        real_inner_comm]
      have hinner : ⟪gradient φ x, fderiv ℝ (gradient φ) x v⟫ = k x * ⟪gradient k x, v⟫ := by
        linarith
      rw [hinner, inv_mul_cancel_left₀ hk0.ne']
    rwa [hvec] at hchain

/-- Acoustic length functional $L(\gamma) = \int_a^b k(\gamma(s)) \|\gamma'(s)\|\,ds$ (Fermat's
variational integral). -/
noncomputable def acousticLength (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  ∫ s in a..b, k (γ s) * ‖deriv γ s‖

lemma acousticLength_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    acousticLength k γ a b = ∫ s in a..b, k (γ s) * ‖deriv γ s‖ := rfl

@[grind =]
lemma acousticLength_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    acousticLength k γ a b = ∫ s in a..b, k (γ s) * ‖deriv γ s‖ := rfl

@[simp]
lemma acousticLength_same (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    acousticLength k γ a a = 0 := by
  simp [acousticLength_apply]

/-- Affine straight-line path connecting $p_1$ at $s = a$ to $p_2$ at $s = b$. -/
noncomputable def straightSegment (p₁ p₂ : EuclideanSpace ℝ (Fin d)) (a b s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  p₁ + ((s - a) / (b - a)) • (p₂ - p₁)

lemma straightSegment_def (p₁ p₂ : EuclideanSpace ℝ (Fin d)) (a b s : ℝ) :
    straightSegment p₁ p₂ a b s = p₁ + ((s - a) / (b - a)) • (p₂ - p₁) := rfl

@[grind =]
lemma straightSegment_apply (p₁ p₂ : EuclideanSpace ℝ (Fin d)) (a b s : ℝ) :
    straightSegment p₁ p₂ a b s = p₁ + ((s - a) / (b - a)) • (p₂ - p₁) := rfl

@[simp]
lemma straightSegment_left (p₁ p₂ : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    straightSegment p₁ p₂ a b a = p₁ := by
  simp [straightSegment_apply]

/-- Right-endpoint evaluation `straightSegment p₁ p₂ a b b = p₂` whenever `a ≠ b`. -/
lemma straightSegment_right (p₁ p₂ : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≠ b) :
    straightSegment p₁ p₂ a b b = p₂ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [straightSegment_apply, div_self hba]

/-- **Fermat's Principle in a Homogeneous Medium (Lower Bound)**: for $k_0 \ge 0$, $a \le b$, and
every $C^1$ path $\gamma$, $k_0 \|\gamma(b) - \gamma(a)\| \le \mathrm{acousticLength}(k_0, \gamma,
a, b)$. -/
theorem homog_acousticLength_ge_norm_sub {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_diff : ∀ s ∈ Icc a b, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Icc a b)) :
    k₀ * ‖γ b - γ a‖ ≤ acousticLength (fun _ ↦ k₀) γ a b := by
  have hderiv : ∀ s ∈ [[a, b]], HasDerivAt γ (deriv γ s) s := fun s hs ↦
    (hγ_diff s (by rwa [uIcc_of_le hab] at hs)).hasDerivAt
  have hint : IntervalIntegrable (deriv γ) volume a b :=
    (by rwa [uIcc_of_le hab] : ContinuousOn (deriv γ) [[a, b]]).intervalIntegrable
  have hftc : ∫ s in a..b, deriv γ s = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [acousticLength_def, intervalIntegral.integral_const_mul, ← hftc]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) hk₀

/-- **Fermat's Principle in a Homogeneous Medium (Straight-Line Attainment)**: for $a < b$,
`straightSegment p₁ p₂ a b` achieves the minimum homogeneous acoustic length $k_0 \|p_2 - p_1\|$. -/
theorem homog_acousticLength_straightSegment (k₀ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a < b) :
    acousticLength (fun _ ↦ k₀) (straightSegment p₁ p₂ a b) a b = k₀ * ‖p₂ - p₁‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hder : ∀ s, deriv (straightSegment p₁ p₂ a b) s = (b - a)⁻¹ • (p₂ - p₁) := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) / (b - a)) (b - a)⁻¹ s := by
      simpa using ((hasDerivAt_id s).sub_const a).div_const (b - a)
    exact ((h1.smul_const (p₂ - p₁)).const_add p₁).deriv
  rw [acousticLength_def]
  simp_rw [hder, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hba)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hba.ne']

/-- **First Variation of Acoustic Length (Fermat's Variational Principle)**: for a $C^1$ wavenumber
field $k$ on an open set $U$, a unit-speed $C^2$ curve $\gamma \colon \mathbb{R} \to \mathbb{R}^d$
with $\gamma([a, b]) \subseteq U$ ($a \le b$), and any $C^2$ endpoint-fixing perturbation $\eta$
($\eta(a) = \eta(b) = 0$),
$$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0}
  \mathrm{acousticLength}(k, \gamma + \varepsilon\eta, a, b)
  = \int_a^b \left\langle \nabla k(\gamma(s)) -
    \frac{d}{ds}\bigl(k(\gamma(s))\,\gamma'(s)\bigr),\, \eta(s) \right\rangle ds.$$ -/
theorem hasDerivAt_acousticLength {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiffOn ℝ 1 k U)
    {γ η : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ) (hη : ContDiff ℝ 2 η)
    {a b : ℝ} (hab : a ≤ b) (hγU : ∀ s ∈ Icc a b, γ s ∈ U)
    (hunit : ∀ s ∈ Icc a b, ‖deriv γ s‖ = 1) (hηa : η a = 0) (hηb : η b = 0) :
    HasDerivAt (fun ε : ℝ ↦ acousticLength k (fun s ↦ γ s + ε • η s) a b)
      (∫ s in a..b, ⟪gradient k (γ s) - deriv (fun t ↦ k (γ t) • deriv γ t) s, η s⟫) 0 := by
  have hγ_C1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hη_C1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hdγ_C1 : ContDiff ℝ 1 (deriv γ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) γ from hγ)).2.2
  have hdη_C1 : ContDiff ℝ 1 (deriv η) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) η from hη)).2.2
  have hderiv_pert :
      ∀ (ε s : ℝ), deriv (fun t ↦ γ t + ε • η t) s = deriv γ s + ε • deriv η s :=
    fun ε s ↦ by
      have h1 : HasDerivAt γ (deriv γ s) s := (hγ_C1.differentiable one_ne_zero s).hasDerivAt
      have h2 : HasDerivAt (fun t ↦ ε • η t) (ε • deriv η s) s :=
        ((hη_C1.differentiable one_ne_zero s).hasDerivAt).const_smul ε
      have h3 : HasDerivAt (fun t ↦ γ t + ε • η t) (deriv γ s + ε • deriv η s) s :=
        h1.add h2
      exact h3.deriv
  let F : ℝ → ℝ → ℝ := fun ε s ↦ k (γ s + ε • η s) * ‖deriv γ s + ε • deriv η s‖
  have hac_eq : (fun ε : ℝ ↦ acousticLength k (fun s ↦ γ s + ε • η s) a b) =
      fun ε ↦ ∫ s in a..b, F ε s := by
    ext ε; simp only [acousticLength_def, hderiv_pert, F]
  rw [hac_eq]
  let gMap : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ γ p.2 + p.1 • η p.2
  let vMap : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ deriv γ p.2 + p.1 • deriv η p.2
  have hg_C1 : ContDiff ℝ 1 gMap :=
    (hγ_C1.comp contDiff_snd).add (contDiff_fst.smul (hη_C1.comp contDiff_snd))
  have hv_C1 : ContDiff ℝ 1 vMap :=
    (hdγ_C1.comp contDiff_snd).add (contDiff_fst.smul (hdη_C1.comp contDiff_snd))
  have htube1 : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc a b ⊆ gMap ⁻¹' U := by
    rintro ⟨ε, s⟩ ⟨hε, hs⟩
    have hε0 : ε = 0 := mem_singleton_iff.mp hε
    subst hε0
    simpa [gMap] using hγU s hs
  obtain ⟨N₁, _, hN₁_open, _, h0N₁, hIcc₁, hsub₁⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hg_C1.continuous) htube1
  have htube2 : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc a b ⊆ vMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
    rintro ⟨ε, s⟩ ⟨hε, hs⟩
    have hε0 : ε = 0 := mem_singleton_iff.mp hε
    subst hε0
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, vMap, zero_smul, add_zero]
    intro hzero
    have h1 := hunit s hs
    rw [hzero, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨N₂, _, hN₂_open, _, h0N₂, hIcc₂, hsub₂⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc
      (isOpen_compl_singleton.preimage hv_C1.continuous) htube2
  let N : Set ℝ := N₁ ∩ N₂
  have hN_nhds : N ∈ 𝓝 (0 : ℝ) :=
    (hN₁_open.inter hN₂_open).mem_nhds ⟨h0N₁ (mem_singleton 0), h0N₂ (mem_singleton 0)⟩
  have hF_C1 : ContDiffOn ℝ 1 F.uncurry (N ×ˢ [[a, b]]) := by
    rw [uIcc_of_le hab]
    have hk_comp : ContDiffOn ℝ 1 (k ∘ gMap) (N ×ˢ Icc a b) :=
      hk.comp hg_C1.contDiffOn fun p hp ↦ hsub₁ ⟨hp.1.1, hIcc₁ hp.2⟩
    have hv_norm : ContDiffOn ℝ 1 (fun p ↦ ‖vMap p‖) (N ×ˢ Icc a b) :=
      hv_C1.contDiffOn.norm ℝ fun p hp ↦ hsub₂ ⟨hp.1.2, hIcc₂ hp.2⟩
    exact hk_comp.mul hv_norm
  have hparam : HasDerivAt (fun x : ℝ ↦ ∫ t in a..b, F x t)
      ((∫ t in a..b, fderiv ℝ (fun x : ℝ ↦ F x t) 0) 1) 0 :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hN_nhds hF_C1).hasDerivAt
  let G : ℝ → ℝ := fun s ↦ ⟪gradient k (γ s), η s⟫ + ⟪k (γ s) • deriv γ s, deriv η s⟫
  have hF_deriv : ∀ s ∈ [[a, b]], HasDerivAt (fun ε : ℝ ↦ F ε s) (G s) 0 := fun s hs ↦ by
    have hs' : s ∈ Icc a b := by rwa [uIcc_of_le hab] at hs
    have hk_at : DifferentiableAt ℝ k (γ s) :=
      (hk.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hγU s hs'))
    have hg_step : HasDerivAt (fun ε : ℝ ↦ γ s + ε • η s) (η s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η s)).const_add (γ s)
    have hk_step : HasDerivAt (fun ε : ℝ ↦ k (γ s + ε • η s)) ⟪gradient k (γ s), η s⟫ 0 := by
      have hk_fd : HasFDerivAt k (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient k (γ s))) (γ s + (0 : ℝ) • η s) := by
        simpa only [zero_smul, add_zero] using hk_at.hasGradientAt.hasFDerivAt
      have hcomp := hk_fd.comp_hasDerivAt (0 : ℝ) hg_step
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hv_step : HasDerivAt (fun ε : ℝ ↦ deriv γ s + ε • deriv η s) (deriv η s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv η s)).const_add (deriv γ s)
    have hnorm_sq_step : HasDerivAt (fun ε : ℝ ↦ ‖deriv γ s + ε • deriv η s‖ ^ 2)
        (2 * ⟪deriv γ s, deriv η s⟫) 0 := by
      simpa only [zero_smul, add_zero] using hv_step.norm_sq
    have hnorm_eq : (fun ε : ℝ ↦ ‖deriv γ s + ε • deriv η s‖) =
        fun ε ↦ Real.sqrt (‖deriv γ s + ε • deriv η s‖ ^ 2) :=
      funext fun ε ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    have hsq0_ne : ‖deriv γ s + (0 : ℝ) • deriv η s‖ ^ 2 ≠ 0 := by
      simp [hunit s hs']
    have hnorm_step : HasDerivAt (fun ε : ℝ ↦ ‖deriv γ s + ε • deriv η s‖)
        ⟪deriv γ s, deriv η s⟫ 0 := by
      rw [hnorm_eq]
      convert hnorm_sq_step.sqrt hsq0_ne using 1
      simp [hunit s hs']
    have hprod := hk_step.mul hnorm_step
    simpa only [F, G, zero_smul, add_zero, hunit s hs', mul_one, real_inner_smul_left] using
      (show HasDerivAt (fun ε : ℝ ↦ k (γ s + ε • η s) * ‖deriv γ s + ε • deriv η s‖)
        (⟪gradient k (γ s), η s⟫ * ‖deriv γ s + (0 : ℝ) • deriv η s‖ +
          k (γ s + (0 : ℝ) • η s) * ⟪deriv γ s, deriv η s⟫) 0 from hprod)
  have hfd_congr : ∫ s in a..b, fderiv ℝ (fun ε : ℝ ↦ F ε s) 0 =
      ∫ s in a..b, ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G s) :=
    intervalIntegral.integral_congr fun s hs ↦ (hF_deriv s hs).hasFDerivAt.fderiv
  have hk_fd_cont : ContinuousOn (fderiv ℝ k) U :=
    (hk.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  have hk_grad_cont : ContinuousOn (gradient k) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hk_fd_cont
  have hγU' : ∀ s ∈ [[a, b]], γ s ∈ U := fun s hs ↦ hγU s (by rwa [uIcc_of_le hab] at hs)
  have hG1_cont : ContinuousOn (fun s ↦ ⟪gradient k (γ s), η s⟫) [[a, b]] :=
    (hk_grad_cont.comp hγ_C1.continuous.continuousOn hγU').inner hη_C1.continuous.continuousOn
  have hk_cont : ContinuousOn (fun s ↦ k (γ s)) [[a, b]] :=
    hk.continuousOn.comp hγ_C1.continuous.continuousOn hγU'
  have hG2_cont : ContinuousOn (fun s ↦ ⟪k (γ s) • deriv γ s, deriv η s⟫) [[a, b]] :=
    (hk_cont.smul hdγ_C1.continuous.continuousOn).inner hdη_C1.continuous.continuousOn
  have hG_cont : ContinuousOn G [[a, b]] := hG1_cont.add hG2_cont
  let smulCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hsmul_int : IntervalIntegrable (fun s ↦ smulCLM (G s)) volume a b :=
    (smulCLM.continuous.comp_continuousOn hG_cont).intervalIntegrable
  have heval : (∫ s in a..b, fderiv ℝ (fun ε : ℝ ↦ F ε s) 0) 1 = ∫ s in a..b, G s := by
    rw [hfd_congr]
    have hcomm :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hsmul_int
    simpa [smulCLM] using hcomm.symm
  have hparam' : HasDerivAt (fun x : ℝ ↦ ∫ t in a..b, F x t) (∫ s in a..b, G s) 0 := by
    simpa only [heval] using hparam
  let u : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ k (γ t) • deriv γ t
  have hV_open : IsOpen (γ ⁻¹' U) := hU.preimage hγ_C1.continuous
  have hu_C1 : ContDiffOn ℝ 1 u (γ ⁻¹' U) :=
    (hk.comp hγ_C1.contDiffOn fun _ ht ↦ ht).smul hdγ_C1.contDiffOn
  have hdu_cont_V : ContinuousOn (deriv u) (γ ⁻¹' U) :=
    hu_C1.continuousOn_deriv_of_isOpen hV_open le_rfl
  have hu_hasDeriv : ∀ s ∈ [[a, b]], HasDerivAt u (deriv u s) s := fun s hs ↦
    ((hu_C1.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds (hγU' s hs))).hasDerivAt
  have hdu_cont : ContinuousOn (deriv u) [[a, b]] := hdu_cont_V.mono hγU'
  have hη_hasDeriv : ∀ s ∈ [[a, b]], HasDerivAt η (deriv η s) s := fun s _ ↦
    (hη_C1.differentiable one_ne_zero s).hasDerivAt
  have hibp : ∫ s in a..b, ⟪u s, deriv η s⟫ = -∫ s in a..b, ⟪deriv u s, η s⟫ :=
    integral_inner_deriv_eq_neg hu_hasDeriv hη_hasDeriv hdu_cont
      hdη_C1.continuous.continuousOn hηa hηb
  have hint_u : IntervalIntegrable (fun s ↦ ⟪deriv u s, η s⟫) volume a b :=
    (hdu_cont.inner hη_C1.continuous.continuousOn).intervalIntegrable
  have hint_g1 : IntervalIntegrable (fun s ↦ ⟪gradient k (γ s), η s⟫) volume a b :=
    hG1_cont.intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun s ↦ ⟪u s, deriv η s⟫) volume a b :=
    hG2_cont.intervalIntegrable
  have hInt_eq : ∫ s in a..b, G s =
      ∫ s in a..b, ⟪gradient k (γ s) - deriv u s, η s⟫ := by
    change ∫ s in a..b, (⟪gradient k (γ s), η s⟫ + ⟪u s, deriv η s⟫) = _
    rw [intervalIntegral.integral_add hint_g1 hint_g2, hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint_g1 hint_u]
    exact intervalIntegral.integral_congr fun s _ ↦ (inner_sub_left _ _ _).symm
  rwa [hInt_eq] at hparam'

/-- Global $C^1$ specialization of `hasDerivAt_acousticLength` when $k$ is $C^1$ on all of
$\mathbb{R}^d$. -/
theorem hasDerivAt_acousticLength_of_contDiff {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ 1 k) {γ η : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 2 γ) (hη : ContDiff ℝ 2 η) {a b : ℝ} (hab : a ≤ b)
    (hunit : ∀ s ∈ Icc a b, ‖deriv γ s‖ = 1) (hηa : η a = 0) (hηb : η b = 0) :
    HasDerivAt (fun ε : ℝ ↦ acousticLength k (fun s ↦ γ s + ε • η s) a b)
      (∫ s in a..b, ⟪gradient k (γ s) - deriv (fun t ↦ k (γ t) • deriv γ t) s, η s⟫) 0 :=
  hasDerivAt_acousticLength isOpen_univ hk.contDiffOn hγ hη hab (fun _ _ ↦ mem_univ _) hunit hηa
    hηb

/-- **Stationarity of Local Minimizers of Acoustic Length**: if $\varepsilon = 0$ locally minimizes
`acousticLength k (γ + ε • η) a b` along a $C^2$ endpoint-fixing perturbation $\eta$, then the
Euler–Lagrange first variation vanishes. -/
theorem firstVariation_acousticLength_eq_zero_of_isLocalMin
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiffOn ℝ 1 k U)
    {γ η : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ) (hη : ContDiff ℝ 2 η)
    {a b : ℝ} (hab : a ≤ b) (hγU : ∀ s ∈ Icc a b, γ s ∈ U)
    (hunit : ∀ s ∈ Icc a b, ‖deriv γ s‖ = 1) (hηa : η a = 0) (hηb : η b = 0)
    (hmin : IsLocalMin (fun ε : ℝ ↦ acousticLength k (fun s ↦ γ s + ε • η s) a b) 0) :
    (∫ s in a..b, ⟪gradient k (γ s) - deriv (fun t ↦ k (γ t) • deriv γ t) s, η s⟫) = 0 := by
  have hd := hasDerivAt_acousticLength hU hk hγ hη hab hγU hunit hηa hηb
  rw [← hd.deriv, hmin.deriv_eq_zero]

/-- **Euler–Lagrange Ray Equivalence**: along any differentiable curve $\gamma$ on $I$ such that
$t \mapsto k(\gamma(t))\,\gamma'(t)$ is differentiable on $I$ and $k(\gamma(s)) \ne 0$, vanishing
of the Euler–Lagrange residual $\frac{d}{ds}(k(\gamma(s))\,\gamma'(s)) = \nabla k(\gamma(s))$ is
equivalent to `SatisfiesRayEquationsOn k γ (fun s ↦ k (γ s) • deriv γ s) I`. -/
theorem eulerLagrange_iff_satisfiesRayEquationsOn {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hγ : ∀ s ∈ I, DifferentiableAt ℝ γ s)
    (hkγ : ∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ k (γ t) • deriv γ t) s)
    (hk_ne : ∀ s ∈ I, k (γ s) ≠ 0) :
    (∀ s ∈ I, deriv (fun t ↦ k (γ t) • deriv γ t) s = gradient k (γ s)) ↔
      SatisfiesRayEquationsOn k γ (fun s ↦ k (γ s) • deriv γ s) I := by
  rw [satisfiesRayEquationsOn_iff]
  refine forall₂_congr fun s hs ↦ ?_
  have hfirst : HasDerivAt γ ((k (γ s))⁻¹ • (k (γ s) • deriv γ s)) s := by
    rw [inv_smul_smul₀ (hk_ne s hs)]
    exact (hγ s hs).hasDerivAt
  constructor
  · intro hel
    refine ⟨hfirst, ?_⟩
    rw [← hel]
    exact (hkγ s hs).hasDerivAt
  · rintro ⟨-, hsec⟩
    exact hsec.deriv

/-- Ray-particle kinetic energy $T(\mathbf{x}, \mathbf{v}) = \frac{1}{2} k(\mathbf{x})
\|\mathbf{v}\|^2$ for a particle of spatially varying mass $k(\mathbf{x})$. -/
noncomputable def rayKineticEnergy (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * k x * ‖v‖ ^ 2

lemma rayKineticEnergy_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    rayKineticEnergy k x v = (1 / 2 : ℝ) * k x * ‖v‖ ^ 2 := rfl

@[simp, grind =]
lemma rayKineticEnergy_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    rayKineticEnergy k x v = (1 / 2 : ℝ) * k x * ‖v‖ ^ 2 := rfl

/-- Ray-particle potential energy $V(\mathbf{x}) = -\frac{1}{2} k(\mathbf{x})$. -/
noncomputable def rayPotentialEnergy (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * k x

lemma rayPotentialEnergy_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayPotentialEnergy k x = -(1 / 2 : ℝ) * k x := rfl

@[simp, grind =]
lemma rayPotentialEnergy_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayPotentialEnergy k x = -(1 / 2 : ℝ) * k x := rfl

/-- Ray Lagrangian $\mathcal{L}(\mathbf{x}, \mathbf{v}) = T(\mathbf{x}, \mathbf{v}) - V(\mathbf{x})
= \frac{1}{2} k(\mathbf{x}) (\|\mathbf{v}\|^2 + 1)$. -/
noncomputable def rayLagrangian (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rayKineticEnergy k x v - rayPotentialEnergy k x

lemma rayLagrangian_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    rayLagrangian k x v = rayKineticEnergy k x v - rayPotentialEnergy k x := rfl

@[simp, grind =]
lemma rayLagrangian_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    rayLagrangian k x v = rayKineticEnergy k x v - rayPotentialEnergy k x := rfl

/-- Explicit quadratic expansion $\mathcal{L}(\mathbf{x}, \mathbf{v}) = \frac{1}{2} k(\mathbf{x})
(\|\mathbf{v}\|^2 + 1)$. -/
theorem rayLagrangian_eq_half_mul (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    rayLagrangian k x v = (1 / 2 : ℝ) * k x * (‖v‖ ^ 2 + 1) := by
  rw [rayLagrangian_def, rayKineticEnergy_def, rayPotentialEnergy_def]
  ring

/-- Ray Hamiltonian $H(\mathbf{x}, \mathbf{p}) = \frac{\|\mathbf{p}\|^2}{2 k(\mathbf{x})} -
\frac{k(\mathbf{x})}{2}$ in canonical position-momentum variables $(\mathbf{x}, \mathbf{p})$. -/
noncomputable def rayHamiltonian (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p‖ ^ 2 / (2 * k x) - k x / 2

lemma rayHamiltonian_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) :
    rayHamiltonian k x p = ‖p‖ ^ 2 / (2 * k x) - k x / 2 := rfl

@[simp, grind =]
lemma rayHamiltonian_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) :
    rayHamiltonian k x p = ‖p‖ ^ 2 / (2 * k x) - k x / 2 := rfl

/-- **Legendre Transform Identity**: for canonical momentum $\mathbf{p} = k(\mathbf{x})\,\mathbf{v}$
with $k(\mathbf{x}) \ne 0$, $\langle \mathbf{p}, \mathbf{v}\rangle - \mathcal{L}(\mathbf{x},
\mathbf{v}) = H(\mathbf{x}, \mathbf{p})$. -/
theorem legendre_rayLagrangian_eq_rayHamiltonian {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hk : k x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪k x • v, v⟫ - rayLagrangian k x v = rayHamiltonian k x (k x • v) := by
  rw [rayLagrangian_def, rayKineticEnergy_def, rayPotentialEnergy_def, rayHamiltonian_def,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hk]
  ring

/-- **Total Energy Identity ($H = T + V$)**: at canonical momentum
$\mathbf{p} = k(\mathbf{x})\,\mathbf{v}$ ($k(\mathbf{x}) \ne 0$), `rayHamiltonian` equals the sum
of `rayKineticEnergy` and `rayPotentialEnergy`. -/
theorem rayHamiltonian_smul_eq_add_energies {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hk : k x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    rayHamiltonian k x (k x • v) = rayKineticEnergy k x v + rayPotentialEnergy k x := by
  rw [rayHamiltonian_def, rayKineticEnergy_def, rayPotentialEnergy_def, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hk]
  ring

/-- Canonical momentum gradient $\nabla_{\mathbf{p}} H(\mathbf{x}, \mathbf{p}) =
k(\mathbf{x})^{-1}\,\mathbf{p}$. -/
theorem gradient_rayHamiltonian_momentum (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) :
    gradient (fun q ↦ rayHamiltonian k x q) p = (k x)⁻¹ • p := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hfd : HasFDerivAt (fun q ↦ (2 * k x)⁻¹ * ‖q‖ ^ 2 - k x / 2)
      ((2 * k x)⁻¹ • (2 • innerSL ℝ p)) p :=
    ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (2 * k x)⁻¹).sub_const (k x / 2)
  have hfun : (fun q ↦ rayHamiltonian k x q) = fun q ↦ (2 * k x)⁻¹ * ‖q‖ ^ 2 - k x / 2 :=
    funext fun q ↦ by simp [div_eq_inv_mul]
  rw [inner_gradient_left, hfun, hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, real_inner_smul_left]
  ring

/-- Negative canonical position gradient $-\nabla_{\mathbf{x}} H(\mathbf{x}, \mathbf{p}) =
\frac{1}{2}\left(\frac{\|\mathbf{p}\|^2}{k(\mathbf{x})^2} + 1\right)\nabla k(\mathbf{x})$ when $k$
is differentiable at $\mathbf{x}$ with $k(\mathbf{x}) \ne 0$. -/
theorem neg_gradient_rayHamiltonian_position {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hk_diff : DifferentiableAt ℝ k x) (hk_ne : k x ≠ 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    -gradient (fun y ↦ rayHamiltonian k y p) x =
      ((1 / 2 : ℝ) * (‖p‖ ^ 2 / k x ^ 2 + 1)) • gradient k x := by
  let F : ℝ → ℝ := fun t ↦ ‖p‖ ^ 2 * (2 * t)⁻¹ - t / 2
  have hcomp : (fun y ↦ rayHamiltonian k y p) = F ∘ k :=
    funext fun y ↦ by simp [F, div_eq_mul_inv]
  have hF_deriv : HasDerivAt F (-(1 / 2 : ℝ) * (‖p‖ ^ 2 / k x ^ 2 + 1)) (k x) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-(2 / (2 * k x) ^ 2)) (k x) := by
      have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (k x) := by
        simpa using (hasDerivAt_id (k x)).const_mul (2 : ℝ)
      have hinv := hmul.inv (mul_ne_zero two_ne_zero hk_ne)
      change HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-2 / (2 * k x) ^ 2) (k x) at hinv
      simpa only [neg_div] using hinv
    have h2 : HasDerivAt F (‖p‖ ^ 2 * (-(2 / (2 * k x) ^ 2)) - 1 / 2) (k x) :=
      (h1.const_mul (‖p‖ ^ 2)).sub ((hasDerivAt_id (k x)).div_const 2)
    convert h2 using 1
    field_simp [hk_ne]
    ring
  rw [hcomp, gradient_comp_scalar hF_deriv.differentiableAt hk_diff, hF_deriv.deriv, neg_mul,
    neg_smul, neg_neg]

/-- **AM-GM Inequality for the Ray Lagrangian**: for $k(\mathbf{x}) \ge 0$,
$k(\mathbf{x})\,\|\mathbf{v}\| \le \mathcal{L}(\mathbf{x}, \mathbf{v})$. -/
theorem mul_norm_le_rayLagrangian {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hk : 0 ≤ k x) (v : EuclideanSpace ℝ (Fin d)) :
    k x * ‖v‖ ≤ rayLagrangian k x v := by
  rw [rayLagrangian_eq_half_mul]
  nlinarith [sq_nonneg (‖v‖ - 1)]

/-- For $k(\mathbf{x}) > 0$, equality $\mathcal{L}(\mathbf{x}, \mathbf{v}) =
k(\mathbf{x})\,\|\mathbf{v}\|$ holds if and only if $\|\mathbf{v}\| = 1$. -/
theorem rayLagrangian_eq_mul_norm_iff {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hk : 0 < k x) {v : EuclideanSpace ℝ (Fin d)} :
    rayLagrangian k x v = k x * ‖v‖ ↔ ‖v‖ = 1 := by
  rw [rayLagrangian_eq_half_mul]
  constructor
  · intro h
    have hsq : k x * (‖v‖ - 1) ^ 2 = 0 := by linarith
    have h0 : (‖v‖ - 1) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hk.ne'
    linarith [sq_eq_zero_iff.mp h0]
  · intro hv
    rw [hv]
    ring

/-- Along any unit-speed curve $\gamma$ on $[[a, b]]$, the Lagrangian action integral
$\int_a^b \mathcal{L}(\gamma(s), \gamma'(s))\,ds$ coincides with `acousticLength k γ a b`. -/
theorem integral_rayLagrangian_eq_acousticLength {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hunit : ∀ s ∈ [[a, b]], ‖deriv γ s‖ = 1) :
    (∫ s in a..b, rayLagrangian k (γ s) (deriv γ s)) = acousticLength k γ a b := by
  rw [acousticLength_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [rayLagrangian_eq_half_mul, hunit s hs]
  ring

/-- Canonical Hamilton bicharacteristic equations $d\mathbf{x}/ds = \nabla_{\mathbf{p}} H =
\mathbf{k}/k(\mathbf{x})$ and $d\mathbf{k}/ds = -\nabla_{\mathbf{x}} H =
\frac{1}{2}(\|\mathbf{k}\|^2 / k(\mathbf{x})^2 + 1)\nabla k(\mathbf{x})$ along $I \subseteq
\mathbb{R}$. -/
def SatisfiesHamiltonEquationsOn (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
    HasDerivAt kRay
      (((1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1)) • gradient k (xRay s)) s

lemma satisfiesHamiltonEquationsOn_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    SatisfiesHamiltonEquationsOn k xRay kRay I =
      (∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
        HasDerivAt kRay
          (((1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1)) • gradient k (xRay s)) s) := rfl

@[simp, grind =]
lemma satisfiesHamiltonEquationsOn_iff {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} :
    SatisfiesHamiltonEquationsOn k xRay kRay I ↔
      ∀ s ∈ I, HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s ∧
        HasDerivAt kRay
          (((1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1)) • gradient k (xRay s)) s := Iff.rfl

/-- **Conservation of the Ray Hamiltonian**: along Hamilton's bicharacteristic equations at $s$,
$\frac{d}{ds} H(\mathbf{x}(s), \mathbf{k}(s)) = 0$. -/
theorem hasDerivAt_rayHamiltonian_zero {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hk_diff : DifferentiableAt ℝ k (xRay s)) (hk_ne : k (xRay s) ≠ 0)
    (hx : HasDerivAt xRay ((k (xRay s))⁻¹ • kRay s) s)
    (hp : HasDerivAt kRay
      (((1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1)) • gradient k (xRay s)) s) :
    HasDerivAt (fun t ↦ rayHamiltonian k (xRay t) (kRay t)) 0 s := by
  have hk_comp : HasDerivAt (fun t ↦ k (xRay t))
      ⟪gradient k (xRay s), (k (xRay s))⁻¹ • kRay s⟫ s := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hk_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hx
  set dk := ⟪gradient k (xRay s), (k (xRay s))⁻¹ • kRay s⟫
  have h2k_inv : HasDerivAt (fun t ↦ (2 * k (xRay t))⁻¹)
      (-(2 * dk) / (2 * k (xRay s)) ^ 2) s := by
    have h2k : HasDerivAt (fun t ↦ 2 * k (xRay t)) (2 * dk) s := by
      simpa using hk_comp.const_mul (2 : ℝ)
    exact h2k.inv (mul_ne_zero two_ne_zero hk_ne)
  have hp_norm_sq : HasDerivAt (fun t ↦ ‖kRay t‖ ^ 2)
      (2 * ⟪kRay s, ((1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1)) •
        gradient k (xRay s)⟫) s :=
    hp.norm_sq
  have hterm1 := hp_norm_sq.mul h2k_inv
  have hterm2 := hk_comp.div_const 2
  have hH_eq : (fun t ↦ rayHamiltonian k (xRay t) (kRay t)) =
      fun t ↦ ‖kRay t‖ ^ 2 * (2 * k (xRay t))⁻¹ - k (xRay t) / 2 :=
    funext fun t ↦ by simp [div_eq_mul_inv]
  rw [hH_eq]
  convert hterm1.sub hterm2 using 1
  simp only [dk, real_inner_smul_right]
  rw [real_inner_comm (kRay s) (gradient k (xRay s))]
  field_simp [hk_ne]
  ring

/-- Global constancy of `rayHamiltonian` along any Hamilton bicharacteristic on $[[a, b]]$. -/
theorem rayHamiltonian_const_of_satisfiesHamiltonEquationsOn
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hham : SatisfiesHamiltonEquationsOn k xRay kRay [[a, b]])
    (hk_diff : ∀ s ∈ [[a, b]], DifferentiableAt ℝ k (xRay s))
    (hk_ne : ∀ s ∈ [[a, b]], k (xRay s) ≠ 0) :
    rayHamiltonian k (xRay b) (kRay b) = rayHamiltonian k (xRay a) (kRay a) := by
  let H : ℝ → ℝ := fun t ↦ rayHamiltonian k (xRay t) (kRay t)
  have hH_deriv : ∀ s ∈ [[a, b]], HasDerivAt H 0 s := fun s hs ↦
    hasDerivAt_rayHamiltonian_zero (hk_diff s hs) (hk_ne s hs) (hham s hs).1 (hham s hs).2
  have hmono : MonotoneOn H [[a, b]] :=
    monotoneOn_of_deriv_nonneg (convex_uIcc a b)
      (fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hH_deriv s (interior_subset hs)).deriv])
  have hanti : AntitoneOn H [[a, b]] :=
    antitoneOn_of_deriv_nonpos (convex_uIcc a b)
      (fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hH_deriv s (interior_subset hs)).deriv])
  rcases le_total a b with hab | hba
  · exact le_antisymm (hanti left_mem_uIcc right_mem_uIcc hab)
      (hmono left_mem_uIcc right_mem_uIcc hab)
  · exact le_antisymm (hmono right_mem_uIcc left_mem_uIcc hba)
      (hanti right_mem_uIcc left_mem_uIcc hba)

/-- **Null Energy Shell Characterization**: for $k(\mathbf{x}) > 0$,
$H(\mathbf{x}, \mathbf{p}) = 0 \iff \|\mathbf{p}\| = k(\mathbf{x})$. -/
theorem rayHamiltonian_eq_zero_iff {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {x p : EuclideanSpace ℝ (Fin d)} (hk : 0 < k x) :
    rayHamiltonian k x p = 0 ↔ ‖p‖ = k x := by
  rw [rayHamiltonian_def]
  have h2k : (2 * k x : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hk.ne'
  constructor
  · intro h
    have hsq : ‖p‖ ^ 2 = k x ^ 2 := by
      have hdiv : ‖p‖ ^ 2 / (2 * k x) = k x / 2 := sub_eq_zero.mp h
      rw [div_eq_div_iff h2k two_ne_zero] at hdiv
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hk.le).mp hsq
  · intro hp
    rw [hp]
    field_simp [hk.ne']
    ring

/-- **Null Energy Shell Invariance**: if a Hamilton bicharacteristic starts on the eikonal shell
$\|\mathbf{k}(a)\| = k(\mathbf{x}(a))$ ($k > 0$), it remains on $\|\mathbf{k}(s)\| =
k(\mathbf{x}(s))$ across the entire interval $[[a, b]]$. -/
theorem norm_kRay_eq_of_satisfiesHamiltonEquationsOn
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hham : SatisfiesHamiltonEquationsOn k xRay kRay [[a, b]])
    (hk_diff : ∀ s ∈ [[a, b]], DifferentiableAt ℝ k (xRay s))
    (hk_pos : ∀ s ∈ [[a, b]], 0 < k (xRay s))
    (hinit : ‖kRay a‖ = k (xRay a)) {s : ℝ} (hs : s ∈ [[a, b]]) :
    ‖kRay s‖ = k (xRay s) := by
  have hsub : [[a, s]] ⊆ [[a, b]] := uIcc_subset_uIcc_left hs
  have hconst := rayHamiltonian_const_of_satisfiesHamiltonEquationsOn
    (fun t ht ↦ hham t (hsub ht)) (fun t ht ↦ hk_diff t (hsub ht))
    (fun t ht ↦ (hk_pos t (hsub ht)).ne')
  have h0 : rayHamiltonian k (xRay a) (kRay a) = 0 :=
    (rayHamiltonian_eq_zero_iff (hk_pos a left_mem_uIcc)).mpr hinit
  exact (rayHamiltonian_eq_zero_iff (hk_pos s hs)).mp (hconst.trans h0)

/-- **Hamiltonian–Ray Equivalence on the Null Energy Shell**: whenever $k(\mathbf{x}(s)) > 0$ and
$H(\mathbf{x}(s), \mathbf{k}(s)) = 0$ along $I$, Hamilton's bicharacteristic equations
`SatisfiesHamiltonEquationsOn` coincide identically with the coupled ray equations
`SatisfiesRayEquationsOn`. -/
theorem satisfiesHamiltonEquationsOn_iff_satisfiesRayEquationsOn
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {xRay kRay : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hk_pos : ∀ s ∈ I, 0 < k (xRay s))
    (hnull : ∀ s ∈ I, rayHamiltonian k (xRay s) (kRay s) = 0) :
    SatisfiesHamiltonEquationsOn k xRay kRay I ↔ SatisfiesRayEquationsOn k xRay kRay I := by
  rw [satisfiesHamiltonEquationsOn_iff, satisfiesRayEquationsOn_iff]
  refine forall₂_congr fun s hs ↦ and_congr_right' ?_
  have hnorm : ‖kRay s‖ = k (xRay s) :=
    (rayHamiltonian_eq_zero_iff (hk_pos s hs)).mp (hnull s hs)
  have hk_ne : k (xRay s) ≠ 0 := (hk_pos s hs).ne'
  have hcoeff : (1 / 2 : ℝ) * (‖kRay s‖ ^ 2 / k (xRay s) ^ 2 + 1) = 1 := by
    rw [hnorm, div_self (pow_ne_zero 2 hk_ne)]
    norm_num
  rw [hcoeff, one_smul]

end RayHamiltonian

end Papers.arxiv_2105_14098

