

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Bobo Hua, Wendi Xu (https://arxiv.org/abs/2108.00711); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.Nehari
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Szulkin--Weth Nehari Manifold Framework on Real Hilbert Spaces
Abstract Hilbert-space Nehari manifold theory of Szulkin and Weth for semilinear functionals
$\Phi(u) = \frac{1}{2}\|u\|^2 - I(u)$, formalizing Section 3, the Section 4 Ekeland step, and the
Appendix of Bobo Hua and Wendi Xu, *Existence of ground state solutions to some Nonlinear
Schrödinger equations on lattice graphs* (`NLS.tex`):
1. **Action functional & Szulkin--Weth class** (`actionFunctional`, `IsSzulkinWethFunctional`):
   $C^1$ regularity of $\Phi$, positivity of $I$ and $I'(u)u$ away from $0$, and
   $I(u) \le \frac{1}{2} I'(u)u$.
2. **Radial fiber geometry & uniform bounds** (`rayProfile`, `nehariScale`): unique radial scale
   $s_w > 0$ on $\mathcal{N}$, sign of $\frac{d}{ds}\Phi(sw)$, strict ray maximization, uniform
   lower bounds on $s_w$, $\|u\|$, and $\Phi(u)$, and compact upper bounds on $s_w$.
3. **Continuity & sphere homeomorphism** (`radialNehariProj`, `nehariHomeo`): closedness of
   $\mathcal{N}$, continuity of $s_w$ and $\widehat{m}(w) = s_w w$ on $H \setminus \{0\}$, and
   $m : S \simeqₜ \mathcal{N}$ with $m^{-1}(u) = \|u\|^{-1}u$.
4. **Reduced $C^1$ calculus & Palais--Smale transfer** (`reducedFunctionalHat`, `sphereTangent`,
   `reducedFunctional`, `sphereDeriv`, `IsSpherePalaisSmaleSeqAt`): $C^1$ regularity of
   $\widehat{\Psi}$ without $C^2$ assumptions on $I$, $\|\Psi'(w)\| = \|m(w)\| \|\Phi'(m(w))\|$,
   Palais--Smale and critical-point equivalence, and Ekeland $(PS)_c$-sequences at
   $c = \inf_S \Psi = \inf_{\mathcal{N}} \Phi > 0$.
5. **Witnesses & sharpness counterexample** (`anisotropicQuarticI`,
   `exists_bounded_palaisSmale_not_spherePalaisSmale`).
## Main declarations
- `GraphSchrodinger.actionFunctional`, `GraphSchrodinger.IsSzulkinWethFunctional`,
  `GraphSchrodinger.isSzulkinWethFunctional_iff`, `GraphSchrodinger.contDiff_actionFunctional`,
  `GraphSchrodinger.fderiv_actionFunctional_apply`, `GraphSchrodinger.I_nonneg`,
  `GraphSchrodinger.I_pos_of_ne_zero`, `GraphSchrodinger.I_le_half_fderiv_self`.
- `GraphSchrodinger.rayProfile`, `GraphSchrodinger.hasDerivAt_rayProfile`,
  `GraphSchrodinger.nehariScale`, `GraphSchrodinger.nehariScale_pos`,
  `GraphSchrodinger.nehariScale_smul_mem_nehariManifold`,
  `GraphSchrodinger.smul_mem_nehariManifold_iff`, `GraphSchrodinger.deriv_rayProfile_pos`,
  `GraphSchrodinger.deriv_rayProfile_neg`, `GraphSchrodinger.deriv_rayProfile_nehariScale`,
  `GraphSchrodinger.actionFunctional_smul_lt_nehariScale`,
  `GraphSchrodinger.exists_sphere_lower_bound`,
  `GraphSchrodinger.exists_nehariManifold_norm_lower_bound`,
  `GraphSchrodinger.exists_nehariManifold_energy_lower_bound`,
  `GraphSchrodinger.nehariInfimum_pos`, `GraphSchrodinger.exists_compact_upper_bound`.
- `GraphSchrodinger.radialNehariProj`, `GraphSchrodinger.continuousOn_nehariScale`,
  `GraphSchrodinger.continuousOn_radialNehariProj`, `GraphSchrodinger.nehariHomeo`.
- `GraphSchrodinger.reducedFunctionalHat`, `GraphSchrodinger.hasFDerivAt_reducedFunctionalHat`,
  `GraphSchrodinger.contDiffOn_reducedFunctionalHat`, `GraphSchrodinger.sphereTangent`,
  `GraphSchrodinger.reducedFunctional`, `GraphSchrodinger.sphereDeriv`,
  `GraphSchrodinger.hasDerivAt_reducedFunctional_sphere_curve`,
  `GraphSchrodinger.norm_sphereDeriv_eq`, `GraphSchrodinger.sphereDeriv_eq_zero_iff`,
  `GraphSchrodinger.IsSpherePalaisSmaleSeqAt`, `GraphSchrodinger.IsSpherePalaisSmaleSeq`,
  `GraphSchrodinger.IsPalaisSmaleSeq`,
  `GraphSchrodinger.isPalaisSmaleSeqAt_nehariHomeo_of_sphere`,
  `GraphSchrodinger.isSpherePalaisSmaleSeqAt_nehariHomeo_symm`,
  `GraphSchrodinger.iInf_reducedFunctional_eq_nehariInfimum`,
  `GraphSchrodinger.exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum`.
- `GraphSchrodinger.anisotropicQuarticI`,
  `GraphSchrodinger.instIsSzulkinWethFunctionalAnisotropicQuarticI`,
  `GraphSchrodinger.not_isSzulkinWethFunctional_zero`,
  `GraphSchrodinger.exists_bounded_palaisSmale_not_spherePalaisSmale`.
## Source correspondence
Read against `NLS.tex`:
- `\label{prop1}` & setup (lines 250--266): `GraphSchrodinger.actionFunctional`,
  `GraphSchrodinger.IsSzulkinWethFunctional`, `GraphSchrodinger.I_le_half_fderiv_self`.
- `\label{prop2}` (lines 270--275, 578--604): `GraphSchrodinger.nehariScale`,
  `GraphSchrodinger.actionFunctional_smul_lt_nehariScale`,
  `GraphSchrodinger.exists_sphere_lower_bound`, `GraphSchrodinger.exists_compact_upper_bound`.
- `\label{prop3}` (lines 277--290, 606--611): `GraphSchrodinger.radialNehariProj`,
  `GraphSchrodinger.continuousOn_nehariScale`, `GraphSchrodinger.nehariHomeo`.
- `\label{prop4}` & Cor. 3.5 (lines 293--308, 614--629): `GraphSchrodinger.reducedFunctionalHat`,
  `GraphSchrodinger.hasFDerivAt_reducedFunctionalHat`, `GraphSchrodinger.sphereDeriv`,
  `GraphSchrodinger.hasDerivAt_reducedFunctional_sphere_curve`.
- `\label{prop5}` & Sec. 4 Ekeland step (lines 309--326, 633--733):
  `GraphSchrodinger.norm_sphereDeriv_eq`, `GraphSchrodinger.sphereDeriv_eq_zero_iff`,
  `GraphSchrodinger.isPalaisSmaleSeqAt_nehariHomeo_of_sphere`,
  `GraphSchrodinger.isSpherePalaisSmaleSeqAt_nehariHomeo_symm`,
  `GraphSchrodinger.exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum`.
## Formalization notes

1. In `NLS.tex` lines 618--628 (`\label{prop4}`), differentiating $t \mapsto s_{w+tz}(w+tz)$ via
   the chain rule implicitly assumes differentiability of $w \mapsto s_w$ ($C^2$ regularity of $I$).
   `hasFDerivAt_reducedFunctionalHat` proves the $C^1$ result purely from $C^1$
   regularity of $I$ via Szulkin--Weth's ray-maximization sandwich and the Mean Value Theorem.
2. In `NLS.tex` line 312 (`\label{prop5}`(i)), "$m^{-1}(u_n)$ is a Palais-Smale sequence for $\Psi$"
   requires $u_n \in \mathcal{N}$ (used at line 729 via $\|u_n\| \ge \delta$). Reading $m^{-1}(u_n)$
   literally as $u_n / \|u_n\|$ for arbitrary bounded nonzero $u_n \notin \mathcal{N}$ is false, as
   proved by `Papers.arxiv_2108_00711.exists_bounded_palaisSmale_not_spherePalaisSmale`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_00711

noncomputable section

/-! ### Action functional and Szulkin--Weth nonlinearity class -/

section ActionFunctional

variable {H : Type*} [NormedAddCommGroup H]

/-- The semilinear *action functional* `(1 / 2) * ‖u‖ ^ 2 - I u` associated with `I : H → ℝ`. -/
def actionFunctional (I : H → ℝ) (u : H) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2 - I u

/-- Function-level definitional equality for `GraphSchrodinger.actionFunctional`. -/
theorem actionFunctional_def (I : H → ℝ) :
    actionFunctional I = fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - I u := rfl

/-- Pointwise evaluation of `GraphSchrodinger.actionFunctional`. -/
@[simp, grind =] theorem actionFunctional_apply (I : H → ℝ) (u : H) :
    actionFunctional I u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - I u := rfl

private lemma norm_smul_inv_mem_unit_sphere [NormedSpace ℝ H] {u : H} (hu : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ Metric.sphere (0 : H) 1 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
    inv_mul_cancel₀ hu_pos.ne']

private lemma ne_zero_of_mem_unit_sphere (w : Metric.sphere (0 : H) 1) : (w : H) ≠ 0 := by
  intro h0; have h := mem_sphere_zero_iff_norm.mp w.2; simp [h0] at h

end ActionFunctional

section SzulkinWeth

/-- Abstract *Szulkin--Weth nonlinearity interface* on a real inner product space `H`: `I : H → ℝ`
is $C^1$ with `I 0 = 0`, `fderiv ℝ I = o(‖u‖)` at `0`, strict radial monotonicity of
`s ↦ fderiv ℝ I (s • u) u / s` on `(0, ∞)` for `u ≠ 0`, and uniform superquadratic growth
`I (s • u) / s ^ 2 → ∞` as `s → ∞` on weakly compact subsets of `H \ {0}`. -/
class IsSzulkinWethFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : H → ℝ) : Prop where
  /-- `I` is continuously Fréchet differentiable of class $C^1$. -/
  contDiff : ContDiff ℝ 1 I
  /-- `I` vanishes at the origin. -/
  map_zero : I 0 = 0
  /-- `fderiv ℝ I u = o(‖u‖)` as `u → 0`. -/
  fderiv_littleO : (fderiv ℝ I) =o[𝓝 (0 : H)] id
  /-- Along every nonzero ray, `s ↦ fderiv ℝ I (s • u) u / s` is strictly increasing on `(0, ∞)`. -/
  strictMonoOn_ray : ∀ u : H, u ≠ 0 → StrictMonoOn (fun s : ℝ ↦ fderiv ℝ I (s • u) u / s) (Ioi 0)
  /-- On every `W ⊆ H \ {0}` with weakly compact image, `I (s • u) / s ^ 2 → ∞` uniformly in `W`. -/
  superquadratic_weakCompact : ∀ W : Set H, (0 : H) ∉ W → IsCompact (toWeakSpace ℝ H '' W) →
    ∀ M : ℝ, ∃ K > 0, ∀ s > K, ∀ u ∈ W, M < I (s • u) / s ^ 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit conjunction characterization of `GraphSchrodinger.IsSzulkinWethFunctional`. -/
theorem isSzulkinWethFunctional_iff {I : H → ℝ} :
    IsSzulkinWethFunctional I ↔
      ContDiff ℝ 1 I ∧ I 0 = 0 ∧ (fderiv ℝ I) =o[𝓝 (0 : H)] id ∧
      (∀ u : H, u ≠ 0 → StrictMonoOn (fun s : ℝ ↦ fderiv ℝ I (s • u) u / s) (Ioi 0)) ∧
      (∀ W : Set H, (0 : H) ∉ W → IsCompact (toWeakSpace ℝ H '' W) →
        ∀ M : ℝ, ∃ K > 0, ∀ s > K, ∀ u ∈ W, M < I (s • u) / s ^ 2) :=
  ⟨fun h ↦ ⟨h.contDiff, h.map_zero, h.fderiv_littleO, h.strictMonoOn_ray,
    h.superquadratic_weakCompact⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

variable {I : H → ℝ} [IsSzulkinWethFunctional I]

/-- If `I` satisfies `IsSzulkinWethFunctional I`, then `actionFunctional I` is of class $C^1$. -/
theorem contDiff_actionFunctional : ContDiff ℝ 1 (actionFunctional I) := by
  rw [actionFunctional_def]
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub IsSzulkinWethFunctional.contDiff

/-- Explicit Fréchet derivative of `actionFunctional I` at `u : H`. -/
theorem hasFDerivAt_actionFunctional (u : H) :
    HasFDerivAt (actionFunctional I) (innerSL ℝ u - fderiv ℝ I u) u := by
  have hquad : HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1; ext v; simp
  exact hquad.sub
    (((IsSzulkinWethFunctional.contDiff (I := I)).differentiable one_ne_zero u).hasFDerivAt)

/-- Pointwise formula `fderiv ℝ (actionFunctional I) u v = ⟪u, v⟫_ℝ - fderiv ℝ I u v`. -/
@[simp, grind =] theorem fderiv_actionFunctional_apply (u v : H) :
    fderiv ℝ (actionFunctional I) u v = ⟪u, v⟫_ℝ - fderiv ℝ I u v := by
  rw [(hasFDerivAt_actionFunctional (I := I) u).fderiv]; simp

/-- At the origin, `fderiv ℝ I 0 = 0`. -/
@[simp, grind =] theorem fderiv_zero_of_isSzulkinWethFunctional : fderiv ℝ I (0 : H) = 0 :=
  norm_le_zero_iff.mp (by
    simpa using ((IsSzulkinWethFunctional.fderiv_littleO (I := I)).bound one_pos).self_of_nhds)

private lemma tendsto_ray_fderiv_div_zero (u : H) :
    Tendsto (fun s : ℝ ↦ fderiv ℝ I (s • u) u / s) (𝓝[>] 0) (𝓝 0) := by
  by_cases hu : u = 0; · subst hu; simp
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      ((IsSzulkinWethFunctional.fderiv_littleO (I := I)).bound
        (div_pos (half_pos hε) (sq_pos_of_pos hu_pos)))
    refine ⟨r / ‖u‖, div_pos hr_pos hu_pos, fun s hs_gt hs_dist ↦ ?_⟩
    have hs_pos : 0 < s := hs_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos, lt_div_iff₀ hu_pos] at hs_dist
    have hbound := @hr (s • u) (by
      rwa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos])
    simp only [id_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at hbound
    have h1 : |fderiv ℝ I (s • u) u| ≤ ‖fderiv ℝ I (s • u)‖ * ‖u‖ := by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ I (s • u)).le_opNorm u
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg u))
    have hcalc : (ε / 2) / ‖u‖ ^ 2 * (s * ‖u‖) * ‖u‖ = (ε / 2) * s := by field_simp [hu_pos.ne']
    rw [hcalc] at h2; rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
    nlinarith

/-- For every nonzero `u : H`, `0 < fderiv ℝ I u u`. -/
theorem fderiv_self_pos_of_ne_zero {u : H} (hu : u ≠ 0) : 0 < fderiv ℝ I u u := by
  have hmono := IsSzulkinWethFunctional.strictMonoOn_ray (I := I) u hu
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      fderiv ℝ I (s • u) u / s ≤ fderiv ℝ I ((1 / 2 : ℝ) • u) u / (1 / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (hmono hs.1 (by norm_num : (0 : ℝ) < 1 / 2) hs.2).le
  have hge := le_of_tendsto (tendsto_ray_fderiv_div_zero (I := I) u) hev
  simpa using hge.trans_lt (hmono (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (by norm_num))

private lemma hasDerivAt_I_smul (u : H) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ I (t • u)) (fderiv ℝ I (s • u) u) s := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • u) u s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const u
  exact (((IsSzulkinWethFunctional.contDiff (I := I)).differentiable one_ne_zero)
    (s • u)).hasFDerivAt.comp_hasDerivAt s hray

/-- For every nonzero `u : H`, `0 < I u`. -/
theorem I_pos_of_ne_zero {u : H} (hu : u ≠ 0) : 0 < I u := by
  let g : ℝ → ℝ := fun t ↦ I (t • u)
  have hg_diff : Differentiable ℝ g := fun t ↦ (hasDerivAt_I_smul u t).differentiableAt
  have hinc : StrictMonoOn g (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_diff.continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_I_smul u t).deriv]
      have hpos := fderiv_self_pos_of_ne_zero (I := I) (smul_ne_zero ht.1.ne' hu)
      rw [map_smul, smul_eq_mul] at hpos; exact (mul_pos_iff_of_pos_left ht.1).mp hpos
  simpa [g, IsSzulkinWethFunctional.map_zero] using
    hinc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- Under `IsSzulkinWethFunctional I`, `I` is nonnegative on `H`. -/
theorem I_nonneg (u : H) : 0 ≤ I u := by
  rcases eq_or_ne u 0 with rfl | hu; · simp [IsSzulkinWethFunctional.map_zero]
  · exact (I_pos_of_ne_zero hu).le

/-- Every nonzero `u : H` satisfies `I u < (1 / 2) * fderiv ℝ I u u`. -/
theorem I_lt_half_fderiv_self {u : H} (hu : u ≠ 0) :
    I u < (1 / 2 : ℝ) * fderiv ℝ I u u := by
  let h : ℝ → ℝ := fun t ↦ I (t • u) - (1 / 2 : ℝ) * fderiv ℝ I u u * t ^ 2
  have hh_deriv (t : ℝ) : HasDerivAt h (fderiv ℝ I (t • u) u - fderiv ℝ I u u * t) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * fderiv ℝ I u u * s ^ 2)
        (fderiv ℝ I u u * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * fderiv ℝ I u u) using 1; ring
    exact (hasDerivAt_I_smul u t).sub hsq
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hanti : StrictAntiOn h (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hh_diff.continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hh_deriv t).deriv]
      have hlt := IsSzulkinWethFunctional.strictMonoOn_ray (I := I) u hu ht.1 zero_lt_one ht.2
      simp only [one_smul, div_one] at hlt; rw [div_lt_iff₀ ht.1] at hlt; linarith
  have hcmp := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp only [h, zero_smul, IsSzulkinWethFunctional.map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, one_smul, one_pow, mul_one] at hcmp
  linarith

/-- Under `IsSzulkinWethFunctional I`, `I u ≤ (1 / 2) * fderiv ℝ I u u` for all `u : H`. -/
theorem I_le_half_fderiv_self (u : H) : I u ≤ (1 / 2 : ℝ) * fderiv ℝ I u u := by
  rcases eq_or_ne u 0 with rfl | hu; · simp [IsSzulkinWethFunctional.map_zero]
  · exact (I_lt_half_fderiv_self hu).le

end SzulkinWeth

/-! ### Radial fiber geometry and uniform Nehari bounds -/

section RadialFiber

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scalar *ray profile* `s ↦ actionFunctional I (s • w)` along `w : H`. -/
def rayProfile (I : H → ℝ) (w : H) (s : ℝ) : ℝ := actionFunctional I (s • w)

/-- Definitional equality for `GraphSchrodinger.rayProfile`. -/
theorem rayProfile_def (I : H → ℝ) (w : H) (s : ℝ) :
    rayProfile I w s = actionFunctional I (s • w) := rfl

/-- Evaluation of `GraphSchrodinger.rayProfile` at `s = 1`. -/
@[simp, grind =] theorem rayProfile_one (I : H → ℝ) (w : H) :
    rayProfile I w 1 = actionFunctional I w := by simp [rayProfile_def]

/-- Unique positive radial Nehari scale `s > 0` for `w ≠ 0` (and `0` at `w = 0`). -/
def nehariScale (I : H → ℝ) (w : H) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ s • w ∈ TauCeti.nehariManifold (actionFunctional I)}

/-- Definitional equality for `GraphSchrodinger.nehariScale`. -/
theorem nehariScale_def {I : H → ℝ} (w : H) : nehariScale I w =
    sInf {s : ℝ | 0 < s ∧ s • w ∈ TauCeti.nehariManifold (actionFunctional I)} := rfl

/-- Definitional value `nehariScale I 0 = 0`. -/
@[simp, grind =] theorem nehariScale_zero (I : H → ℝ) : nehariScale I (0 : H) = 0 := by
  have hemp : {s : ℝ | 0 < s ∧ s • (0 : H) ∈ TauCeti.nehariManifold (actionFunctional I)} = ∅ := by
    ext s; simp [TauCeti.mem_nehariManifold_iff]
  rw [nehariScale_def, hemp, Real.sInf_empty]

variable {I : H → ℝ} [IsSzulkinWethFunctional I]

/-- Evaluation of `GraphSchrodinger.rayProfile` at `s = 0`. -/
@[simp, grind =] theorem rayProfile_zero_right (w : H) : rayProfile I w 0 = 0 := by
  simp [rayProfile_def, IsSzulkinWethFunctional.map_zero]

/-- Evaluation of `GraphSchrodinger.rayProfile` along `w = 0`. -/
@[simp, grind =] theorem rayProfile_zero_left (s : ℝ) : rayProfile I (0 : H) s = 0 := by
  simp [rayProfile_def, IsSzulkinWethFunctional.map_zero]

/-- Derivative of `rayProfile I w` at any scalar `s : ℝ`. -/
theorem hasDerivAt_rayProfile (w : H) (s : ℝ) :
    HasDerivAt (rayProfile I w) (s * ‖w‖ ^ 2 - fderiv ℝ I (s • w) w) s := by
  have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t • w‖ ^ 2) (s * ‖w‖ ^ 2) s := by
    have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t • w‖ ^ 2) =
        fun t : ℝ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2) * t ^ 2 := by
      ext t; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [heq]; convert (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * ‖w‖ ^ 2) using 1; ring
  exact hquad.sub (hasDerivAt_I_smul w s)

/-- Explicit `deriv` formula for `rayProfile I w`. -/
theorem deriv_rayProfile (w : H) (s : ℝ) :
    deriv (rayProfile I w) s = s * ‖w‖ ^ 2 - fderiv ℝ I (s • w) w :=
  (hasDerivAt_rayProfile w s).deriv

private lemma strictAntiOn_action_ray_div {w : H} (hw : w ≠ 0) :
    StrictAntiOn (fun s : ℝ ↦ fderiv ℝ (actionFunctional I) (s • w) w / s) (Ioi 0) := by
  intro a ha b hb hab
  have heq (s : ℝ) (hs : 0 < s) :
      fderiv ℝ (actionFunctional I) (s • w) w / s = ‖w‖ ^ 2 - fderiv ℝ I (s • w) w / s := by
    rw [fderiv_actionFunctional_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_div,
      mul_div_cancel_left₀ _ hs.ne']
  change fderiv ℝ (actionFunctional I) (b • w) w / b < fderiv ℝ (actionFunctional I) (a • w) w / a
  rw [heq a ha, heq b hb]
  linarith [IsSzulkinWethFunctional.strictMonoOn_ray (I := I) w hw ha hb hab]

private lemma exists_smul_mem_nehariManifold {w : H} (hw : w ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s • w ∈ TauCeti.nehariManifold (actionFunctional I) := by
  have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), fderiv ℝ I (s • w) w / s < ‖w‖ ^ 2 :=
    (tendsto_ray_fderiv_div_zero (I := I) w).eventually (gt_mem_nhds hw_sq)
  obtain ⟨s₁, hs₁_lt, hs₁_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs₁_fderiv : 0 < fderiv ℝ (actionFunctional I) (s₁ • w) w := by
    rw [fderiv_actionFunctional_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [div_lt_iff₀ hs₁_pos] at hs₁_lt; linarith
  obtain ⟨K, hK_pos, hK⟩ := IsSzulkinWethFunctional.superquadratic_weakCompact (I := I)
    {w} (fun h0 ↦ hw (mem_singleton_iff.mp h0).symm) (by simp) (‖w‖ ^ 2)
  let s₂ : ℝ := max s₁ (K + 1)
  have hs₂_gt_K : K < s₂ := lt_of_lt_of_le (by linarith) (le_max_right s₁ (K + 1))
  have hs₂_pos : 0 < s₂ := hK_pos.trans hs₂_gt_K
  have hsuper : ‖w‖ ^ 2 < I (s₂ • w) / s₂ ^ 2 := hK s₂ hs₂_gt_K w (mem_singleton w)
  have hcomp_I := I_le_half_fderiv_self (I := I) (s₂ • w); rw [map_smul, smul_eq_mul] at hcomp_I
  have hs₂_fderiv : fderiv ℝ (actionFunctional I) (s₂ • w) w ≤ 0 := by
    rw [fderiv_actionFunctional_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [lt_div_iff₀ (sq_pos_of_pos hs₂_pos)] at hsuper; nlinarith
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (actionFunctional I) (t • w) w) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((((contDiff_actionFunctional (I := I)).continuous_fderiv one_ne_zero).comp
        (continuous_id.smul continuous_const)).prodMk continuous_const)
  obtain ⟨s, hs_pos, -, hs_mem⟩ := TauCeti.exists_mem_nehariManifold_of_ray hw hs₁_pos
    (le_max_left _ _) hcont.continuousOn hs₁_fderiv hs₂_fderiv
  exact ⟨s, hs_pos, hs_mem⟩

private lemma setOf_smul_mem_nehariManifold_eq_singleton {w : H} (hw : w ≠ 0) :
    ∃ s₀ > 0, s₀ • w ∈ TauCeti.nehariManifold (actionFunctional I) ∧
      {s : ℝ | 0 < s ∧ s • w ∈ TauCeti.nehariManifold (actionFunctional I)} = {s₀} := by
  obtain ⟨s₀, hs₀_pos, hs₀_mem⟩ := exists_smul_mem_nehariManifold (I := I) hw
  refine ⟨s₀, hs₀_pos, hs₀_mem, ?_⟩; ext s; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨hs_pos, hs_mem⟩ ↦ TauCeti.eq_of_smul_mem_nehariManifold_of_strictAntiOn
    (strictAntiOn_action_ray_div hw) hs_pos hs₀_pos hs_mem hs₀_mem, fun h ↦ h ▸ ⟨hs₀_pos, hs₀_mem⟩⟩

/-- For every nonzero `w : H`, `0 < nehariScale I w`. -/
theorem nehariScale_pos {w : H} (hw : w ≠ 0) : 0 < nehariScale I w := by
  obtain ⟨s₀, hs₀_pos, -, hset⟩ := setOf_smul_mem_nehariManifold_eq_singleton (I := I) hw
  rwa [nehariScale_def, hset, csInf_singleton]

/-- For every nonzero `w : H`, `nehariScale I w • w` lies on the Nehari manifold. -/
theorem nehariScale_smul_mem_nehariManifold {w : H} (hw : w ≠ 0) :
    nehariScale I w • w ∈ TauCeti.nehariManifold (actionFunctional I) := by
  obtain ⟨s₀, -, hs₀_mem, hset⟩ := setOf_smul_mem_nehariManifold_eq_singleton (I := I) hw
  rwa [nehariScale_def, hset, csInf_singleton]

/-- Along `w ≠ 0`, `s • w` (`0 < s`) lies on the Nehari manifold iff `s = nehariScale I w`. -/
theorem smul_mem_nehariManifold_iff {w : H} (hw : w ≠ 0) {s : ℝ} (hs : 0 < s) :
    s • w ∈ TauCeti.nehariManifold (actionFunctional I) ↔ s = nehariScale I w := by
  obtain ⟨s₀, -, -, hset⟩ := setOf_smul_mem_nehariManifold_eq_singleton (I := I) hw
  have heq : nehariScale I w = s₀ := by rw [nehariScale_def, hset, csInf_singleton]
  rw [heq]; exact ⟨fun hm ↦ mem_singleton_iff.mp (hset ▸ ⟨hs, hm⟩),
    fun h ↦ h ▸ heq ▸ nehariScale_smul_mem_nehariManifold hw⟩

/-- Elements of `TauCeti.nehariManifold (actionFunctional I)` have unit `nehariScale`. -/
@[simp, grind =] theorem nehariScale_eq_one_of_mem_nehariManifold {u : H}
    (hu : u ∈ TauCeti.nehariManifold (actionFunctional I)) : nehariScale I u = 1 :=
  ((smul_mem_nehariManifold_iff (TauCeti.mem_nehariManifold_iff.mp hu).1 zero_lt_one).mp
    (by rwa [one_smul])).symm

/-- Positive homogeneity of degree `-1` for `nehariScale I`. -/
theorem nehariScale_smul (w : H) {t : ℝ} (ht : 0 < t) :
    nehariScale I (t • w) = nehariScale I w / t := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  · symm
    rw [← smul_mem_nehariManifold_iff (smul_ne_zero ht.ne' hw) (div_pos (nehariScale_pos hw) ht),
      smul_smul, div_mul_cancel₀ _ ht.ne']
    exact nehariScale_smul_mem_nehariManifold hw

/-- At `s = nehariScale I w`, the radial derivative `deriv (rayProfile I w)` vanishes. -/
@[simp, grind =] theorem deriv_rayProfile_nehariScale (w : H) :
    deriv (rayProfile I w) (nehariScale I w) = 0 := by
  rcases eq_or_ne w 0 with rfl | hw; · simp [deriv_rayProfile]
  · have hm := (TauCeti.mem_nehariManifold_iff.mp
      (nehariScale_smul_mem_nehariManifold (I := I) hw)).2
    rw [map_smul, smul_eq_mul, fderiv_actionFunctional_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hm
    rw [deriv_rayProfile]; exact (mul_eq_zero.mp hm).resolve_left (nehariScale_pos hw).ne'

/-- For `w ≠ 0` and `0 < s < nehariScale I w`, `0 < deriv (rayProfile I w) s`. -/
theorem deriv_rayProfile_pos {w : H} (hw : w ≠ 0) {s : ℝ} (hs₀ : 0 < s)
    (hs : s < nehariScale I w) : 0 < deriv (rayProfile I w) s := by
  have hgt := strictAntiOn_action_ray_div (I := I) hw hs₀ (nehariScale_pos hw) hs
  have hzero : fderiv ℝ (actionFunctional I) (nehariScale I w • w) w = 0 := by
    have h := deriv_rayProfile_nehariScale (I := I) w
    rwa [deriv_rayProfile, ← real_inner_self_eq_norm_sq, ← real_inner_smul_left,
      ← fderiv_actionFunctional_apply (I := I)] at h
  change fderiv ℝ (actionFunctional I) (nehariScale I w • w) w / nehariScale I w <
    fderiv ℝ (actionFunctional I) (s • w) w / s at hgt
  rw [hzero, zero_div, div_pos_iff_of_pos_right hs₀, fderiv_actionFunctional_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hgt
  rwa [deriv_rayProfile]

/-- For `w ≠ 0` and `nehariScale I w < s`, `deriv (rayProfile I w) s < 0`. -/
theorem deriv_rayProfile_neg {w : H} (hw : w ≠ 0) {s : ℝ} (hs : nehariScale I w < s) :
    deriv (rayProfile I w) s < 0 := by
  have hs₀ : 0 < s := (nehariScale_pos hw).trans hs
  have hlt := strictAntiOn_action_ray_div (I := I) hw (nehariScale_pos hw) hs₀ hs
  have hzero : fderiv ℝ (actionFunctional I) (nehariScale I w • w) w = 0 := by
    have h := deriv_rayProfile_nehariScale (I := I) w
    rwa [deriv_rayProfile, ← real_inner_self_eq_norm_sq, ← real_inner_smul_left,
      ← fderiv_actionFunctional_apply (I := I)] at h
  change fderiv ℝ (actionFunctional I) (s • w) w / s <
    fderiv ℝ (actionFunctional I) (nehariScale I w • w) w / nehariScale I w at hlt
  rw [hzero, zero_div, div_neg_iff, fderiv_actionFunctional_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hlt
  rw [deriv_rayProfile]; exact (hlt.resolve_left fun h ↦ by linarith [h.2]).1

/-- **Strict global ray maximization** along `[0, ∞)` for `w ≠ 0`. -/
theorem actionFunctional_smul_lt_nehariScale {w : H} (hw : w ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hne : s ≠ nehariScale I w) :
    actionFunctional I (s • w) < actionFunctional I (nehariScale I w • w) := by
  let sw : ℝ := nehariScale I w
  have hdiff : Differentiable ℝ (rayProfile I w) :=
    fun t ↦ (hasDerivAt_rayProfile w t).differentiableAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_of_deriv_pos (convex_Icc 0 sw) hdiff.continuous.continuousOn
      (fun t ht ↦ by rw [interior_Icc] at ht; exact deriv_rayProfile_pos hw ht.1 ht.2)
      ⟨hs, hlt.le⟩ (right_mem_Icc.mpr (nehariScale_pos hw).le) hlt
  · exact strictAntiOn_of_deriv_neg (convex_Ici sw) hdiff.continuous.continuousOn
      (fun t ht ↦ by rw [interior_Ici] at ht; exact deriv_rayProfile_neg hw ht)
      self_mem_Ici hgt.le hgt

/-- Global ray maximization inequality along `[0, ∞)` for any `w : H`. -/
theorem actionFunctional_smul_le_nehariScale (w : H) {s : ℝ} (hs : 0 ≤ s) :
    actionFunctional I (s • w) ≤ actionFunctional I (nehariScale I w • w) := by
  rcases eq_or_ne w 0 with rfl | hw; · simp [IsSzulkinWethFunctional.map_zero]
  · rcases eq_or_ne s (nehariScale I w) with rfl | hne; · exact le_rfl
    · exact (actionFunctional_smul_lt_nehariScale hw hs hne).le

/-- Every `u ∈ nehariManifold (actionFunctional I)` maximizes `actionFunctional I` on `[0, ∞)`. -/
theorem actionFunctional_smul_le_of_mem_nehariManifold {u : H}
    (hu : u ∈ TauCeti.nehariManifold (actionFunctional I)) {s : ℝ} (hs : 0 ≤ s) :
    actionFunctional I (s • u) ≤ actionFunctional I u := by
  simpa [nehariScale_eq_one_of_mem_nehariManifold hu] using
    actionFunctional_smul_le_nehariScale (I := I) u hs

/-- Uniform positive lower bound on `nehariScale I` over the unit sphere in `H`. -/
theorem exists_sphere_lower_bound :
    ∃ δ > 0, ∀ w ∈ Metric.sphere (0 : H) 1, δ ≤ nehariScale I w := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((IsSzulkinWethFunctional.fderiv_littleO (I := I)).bound (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  by_contra! hlt
  let s : ℝ := nehariScale I w
  have hs_pos : 0 < s := nehariScale_pos (ne_zero_of_mem_unit_sphere ⟨w, hw⟩)
  have hbound := @hδ (s • w) (by
    rwa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw_norm, mul_one])
  simp only [id_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw_norm, mul_one] at hbound
  have hzero := deriv_rayProfile_nehariScale (I := I) w
  rw [deriv_rayProfile, hw_norm, one_pow, mul_one] at hzero
  have h1 : |fderiv ℝ I (s • w) w| ≤ ‖fderiv ℝ I (s • w)‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ I (s • w)).le_opNorm w
  rw [hw_norm, mul_one] at h1
  linarith [le_abs_self (fderiv ℝ I (s • w) w), h1.trans hbound]

/-- Uniform positive norm lower bound on `TauCeti.nehariManifold (actionFunctional I)`. -/
theorem exists_nehariManifold_norm_lower_bound :
    ∃ δ > 0, ∀ u ∈ TauCeti.nehariManifold (actionFunctional I), δ ≤ ‖u‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_sphere_lower_bound (I := I)
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  have hu_ne : u ≠ 0 := (TauCeti.mem_nehariManifold_iff.mp hu).1
  have hscale : nehariScale I (‖u‖⁻¹ • u) = ‖u‖ := by
    rw [nehariScale_smul u (inv_pos.mpr (norm_pos_iff.mpr hu_ne)),
      nehariScale_eq_one_of_mem_nehariManifold hu, div_inv_eq_mul, one_mul]
  exact hscale ▸ hδ _ (norm_smul_inv_mem_unit_sphere hu_ne)

private lemma exists_small_sphere_energy_barrier :
    ∃ ρ > 0, ∃ α > 0, ∀ v : H, ‖v‖ = ρ → α ≤ actionFunctional I v := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((IsSzulkinWethFunctional.fderiv_littleO (I := I)).bound (by norm_num : (0 : ℝ) < 1 / 2))
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  refine ⟨ρ, hρ_pos, (1 / 4 : ℝ) * ρ ^ 2, by positivity, fun v hv ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ I (t • v) - (1 / 4 : ℝ) * ρ ^ 2 * t ^ 2
  have hg_deriv (t : ℝ) : HasDerivAt g (fderiv ℝ I (t • v) v - (1 / 2 : ℝ) * ρ ^ 2 * t) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * ρ ^ 2 * s ^ 2)
        ((1 / 2 : ℝ) * ρ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul ((1 / 4 : ℝ) * ρ ^ 2) using 1; ring
    exact (hasDerivAt_I_smul v t).sub hsq
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  have hanti : AntitoneOn g (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
        have hbound := @hr (t • v) (by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hv]
          dsimp [ρ]; nlinarith [ht.2])
        simp only [id_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hv] at hbound
        have h1 : |fderiv ℝ I (t • v) v| ≤ ‖fderiv ℝ I (t • v)‖ * ρ := by
          rw [← hv]; simpa only [Real.norm_eq_abs] using (fderiv ℝ I (t • v)).le_opNorm v
        have hmul := mul_le_mul_of_nonneg_right hbound hρ_pos.le
        nlinarith [le_abs_self (fderiv ℝ I (t • v) v)]
  have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g, zero_smul, IsSzulkinWethFunctional.map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, one_smul, one_pow, mul_one] at hle
  rw [actionFunctional_apply, hv]; linarith

/-- Uniform positive energy lower bound on `TauCeti.nehariManifold (actionFunctional I)`. -/
theorem exists_nehariManifold_energy_lower_bound :
    ∃ α > 0, ∀ u ∈ TauCeti.nehariManifold (actionFunctional I), α ≤ actionFunctional I u := by
  obtain ⟨ρ, hρ_pos, α, hα_pos, hsphere⟩ := exists_small_sphere_energy_barrier (I := I)
  exact ⟨α, hα_pos, fun u hu ↦ TauCeti.alpha_le_of_mem_nehariManifold hρ_pos hsphere hu
    fun t ht ↦ actionFunctional_smul_le_of_mem_nehariManifold hu ht⟩

/-- `actionFunctional I '' TauCeti.nehariManifold (actionFunctional I)` is bounded below. -/
theorem bddBelow_image_nehariManifold_actionFunctional :
    BddBelow (actionFunctional I '' TauCeti.nehariManifold (actionFunctional I)) := by
  obtain ⟨α, -, hα⟩ := exists_nehariManifold_energy_lower_bound (I := I)
  exact ⟨α, by rintro _ ⟨u, hu, rfl⟩; exact hα u hu⟩

/-- On nontrivial `H`, `TauCeti.nehariManifold (actionFunctional I)` is nonempty. -/
theorem nonempty_nehariManifold_actionFunctional [Nontrivial H] :
    (TauCeti.nehariManifold (actionFunctional I)).Nonempty := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  exact ⟨nehariScale I w • w, nehariScale_smul_mem_nehariManifold hw⟩

/-- On nontrivial `H`, `TauCeti.nehariInfimum (actionFunctional I)` is strictly positive. -/
theorem nehariInfimum_pos [Nontrivial H] : 0 < TauCeti.nehariInfimum (actionFunctional I) := by
  obtain ⟨α, hα_pos, hα⟩ := exists_nehariManifold_energy_lower_bound (I := I)
  exact hα_pos.trans_le (TauCeti.le_nehariInfimum nonempty_nehariManifold_actionFunctional hα)

/-- Uniform upper bound on `nehariScale I` over any norm-compact subset of the unit sphere. -/
theorem exists_compact_upper_bound (K : Set H) (hK_sub : K ⊆ Metric.sphere (0 : H) 1)
    (hK_comp : IsCompact K) : ∃ C > 0, ∀ w ∈ K, nehariScale I w ≤ C := by
  have h0K : (0 : H) ∉ K := fun h0 ↦ ne_zero_of_mem_unit_sphere ⟨0, hK_sub h0⟩ rfl
  have hweak : IsCompact (toWeakSpace ℝ H '' K) := by
    simpa only [toWeakSpaceCLM_eq_toWeakSpace] using hK_comp.image (toWeakSpaceCLM ℝ H).continuous
  obtain ⟨C, hC_pos, hC⟩ :=
    IsSzulkinWethFunctional.superquadratic_weakCompact (I := I) K h0K hweak (1 / 2)
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩; by_contra! hgt
  let s : ℝ := nehariScale I w; have hs_pos : 0 < s := hC_pos.trans hgt
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub hw)
  have hsuper : (1 / 2 : ℝ) < I (s • w) / s ^ 2 := hC s hgt w hw
  rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)] at hsuper
  have hnonneg : 0 ≤ actionFunctional I (s • w) := by
    simpa [IsSzulkinWethFunctional.map_zero, s] using
      actionFunctional_smul_le_nehariScale (I := I) w le_rfl
  rw [actionFunctional_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw_norm,
    mul_one] at hnonneg
  linarith

end RadialFiber

/-! ### Continuity of the radial Nehari projection and sphere homeomorphism -/

section NehariHomeo
/-- Normalization of `u ∈ nehariManifold (actionFunctional I)` lies on the unit sphere. -/
theorem inv_norm_smul_mem_unit_sphere_of_mem_nehariManifold {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {I : H → ℝ} {u : H}
    (hu : u ∈ TauCeti.nehariManifold (actionFunctional I)) : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : H) 1 :=
  norm_smul_inv_mem_unit_sphere (TauCeti.mem_nehariManifold_iff.mp hu).1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *radial Nehari projection* `w ↦ nehariScale I w • w`. -/
def radialNehariProj (I : H → ℝ) (w : H) : H := nehariScale I w • w

/-- Definitional equality for `GraphSchrodinger.radialNehariProj`. -/
theorem radialNehariProj_def {I : H → ℝ} (w : H) : radialNehariProj I w = nehariScale I w • w := rfl

/-- The radial Nehari projection fixes `0`. -/
@[simp, grind =] theorem radialNehariProj_zero (I : H → ℝ) : radialNehariProj I (0 : H) = 0 := by
  simp [radialNehariProj_def]

variable {I : H → ℝ} [IsSzulkinWethFunctional I]

/-- For `w ≠ 0`, `radialNehariProj I w ∈ TauCeti.nehariManifold (actionFunctional I)`. -/
theorem radialNehariProj_mem_nehariManifold {w : H} (hw : w ≠ 0) :
    radialNehariProj I w ∈ TauCeti.nehariManifold (actionFunctional I) :=
  nehariScale_smul_mem_nehariManifold hw

/-- Positive scale invariance: for `0 < t`, `radialNehariProj I (t • w) = radialNehariProj I w`. -/
theorem radialNehariProj_smul (w : H) {t : ℝ} (ht : 0 < t) :
    radialNehariProj I (t • w) = radialNehariProj I w := by
  rw [radialNehariProj_def, radialNehariProj_def, nehariScale_smul w ht, smul_smul,
    div_mul_cancel₀ _ ht.ne']

/-- Every `u ∈ TauCeti.nehariManifold (actionFunctional I)` is fixed by `radialNehariProj I`. -/
theorem radialNehariProj_eq_self {u : H}
    (hu : u ∈ TauCeti.nehariManifold (actionFunctional I)) : radialNehariProj I u = u := by
  rw [radialNehariProj_def, nehariScale_eq_one_of_mem_nehariManifold hu, one_smul]

/-- For `w ≠ 0`, `‖radialNehariProj I w‖ / ‖w‖ = nehariScale I w`. -/
theorem norm_radialNehariProj_div_norm {w : H} (hw : w ≠ 0) :
    ‖radialNehariProj I w‖ / ‖w‖ = nehariScale I w := by
  rw [radialNehariProj_def, norm_smul, Real.norm_eq_abs, abs_of_pos (nehariScale_pos hw),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]

/-- Under `IsSzulkinWethFunctional I`, `TauCeti.nehariManifold (actionFunctional I)` is closed. -/
theorem isClosed_nehariManifold_actionFunctional :
    IsClosed (TauCeti.nehariManifold (actionFunctional I)) := by
  refine isSeqClosed_iff_isClosed.mp fun u x hu hlim ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_nehariManifold_norm_lower_bound (I := I)
  have hx_norm : δ ≤ ‖x‖ :=
    ge_of_tendsto hlim.norm (Eventually.of_forall fun n ↦ hδ (u n) (hu n))
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hδ_pos.trans_le hx_norm).ne'
  have hdf : Continuous (fun y : H ↦ fderiv ℝ (actionFunctional I) y y) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((contDiff_actionFunctional (I := I)).continuous_fderiv one_ne_zero).prodMk continuous_id)
  have hzero : fderiv ℝ (actionFunctional I) x x = 0 :=
    tendsto_nhds_unique ((hdf.tendsto x).comp hlim)
      (tendsto_const_nhds.congr fun n ↦ ((TauCeti.mem_nehariManifold_iff.mp (hu n)).2).symm)
  exact TauCeti.mem_nehariManifold_iff.mpr ⟨hx_ne, hzero⟩

private lemma tendsto_nehariScale_unit_sphere {v : ℕ → H} {v₀ : H}
    (hv : ∀ n, v n ∈ Metric.sphere (0 : H) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : H) 1)
    (hlim : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ nehariScale I (v n)) atTop (𝓝 (nehariScale I v₀)) := by
  have hv₀_ne : v₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩
  have hv_ne (n : ℕ) : v n ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v n, hv n⟩
  let K : Set H := insert v₀ (range v)
  have hK_sub : K ⊆ Metric.sphere (0 : H) 1 := by
    rintro z (rfl | ⟨n, rfl⟩); exacts [hv₀, hv n]
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_sphere_lower_bound (I := I)
  obtain ⟨C, -, hC⟩ := exists_compact_upper_bound (I := I) K hK_sub hlim.isCompact_insert_range
  have hmem_Icc (n : ℕ) : nehariScale I (v n) ∈ Icc δ C :=
    ⟨hδ (v n) (hv n), hC (v n) (Or.inr (mem_range_self n))⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨s_star, hs_mem, φ, hφ, hs_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hmem_Icc (ns k)
  have hsmul_lim : Tendsto (fun k ↦ nehariScale I (v (ns (φ k))) • v (ns (φ k)))
      atTop (𝓝 (s_star • v₀)) := hs_lim.smul (hlim.comp (hns.comp hφ.tendsto_atTop))
  have hneh_mem : s_star • v₀ ∈ TauCeti.nehariManifold (actionFunctional I) :=
    isClosed_nehariManifold_actionFunctional.mem_of_tendsto hsmul_lim
      (Eventually.of_forall fun k ↦ nehariScale_smul_mem_nehariManifold (hv_ne (ns (φ k))))
  exact ⟨φ, ((smul_mem_nehariManifold_iff hv₀_ne (hδ_pos.trans_le hs_mem.1)).mp hneh_mem) ▸ hs_lim⟩

/-- The radial scale `nehariScale I` is continuous on `H \ {0}`. -/
theorem continuousOn_nehariScale : ContinuousOn (nehariScale I) {(0 : H)}ᶜ := by
  rw [isOpen_compl_singleton.continuousOn_iff]; intro w hw; rw [mem_compl_singleton_iff] at hw
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro u hu; classical
  let u' : ℕ → H := fun n ↦ if u n = 0 then w else u n
  have hu'_eq : u' =ᶠ[atTop] u := by
    filter_upwards [hu.eventually (isOpen_compl_singleton.mem_nhds hw)] with n hn
    have hne : u n ≠ 0 := fun h0 ↦ hn (mem_singleton_iff.mpr h0); simp [u', hne]
  have hu'_lim : Tendsto u' atTop (𝓝 w) := hu.congr' hu'_eq.symm
  have hu'_ne (n : ℕ) : u' n ≠ 0 := by dsimp [u']; split_ifs with h; exacts [hw, h]
  have hv_lim : Tendsto (fun n ↦ ‖u' n‖⁻¹ • u' n) atTop (𝓝 (‖w‖⁻¹ • w)) :=
    (hu'_lim.norm.inv₀ (norm_ne_zero_iff.mpr hw)).smul hu'_lim
  have hdiv := (tendsto_nehariScale_unit_sphere (I := I)
    (fun n ↦ norm_smul_inv_mem_unit_sphere (hu'_ne n))
    (norm_smul_inv_mem_unit_sphere hw) hv_lim).div hu'_lim.norm (norm_ne_zero_iff.mpr hw)
  have hident (z : H) (hz : z ≠ 0) : nehariScale I (‖z‖⁻¹ • z) / ‖z‖ = nehariScale I z := by
    rw [nehariScale_smul z (inv_pos.mpr (norm_pos_iff.mpr hz)), div_inv_eq_mul,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  have hu'_scale : Tendsto (fun n ↦ nehariScale I (u' n)) atTop (𝓝 (nehariScale I w)) := by
    rw [← hident w hw]; exact hdiv.congr fun n ↦ hident (u' n) (hu'_ne n)
  exact hu'_scale.congr' (hu'_eq.mono fun n hn ↦ congrArg (nehariScale I) hn)

/-- The radial Nehari projection `radialNehariProj I` is continuous on `H \ {0}`. -/
theorem continuousOn_radialNehariProj : ContinuousOn (radialNehariProj I) {(0 : H)}ᶜ :=
  continuousOn_nehariScale.smul continuousOn_id

variable (I) in
/-- **Nehari sphere homeomorphism** `m : Metric.sphere (0 : H) 1 ≃ₜ nehariManifold`. -/
def nehariHomeo : Metric.sphere (0 : H) 1 ≃ₜ TauCeti.nehariManifold (actionFunctional I) where
  toFun w := ⟨radialNehariProj I (w : H), radialNehariProj_mem_nehariManifold
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp w.2).symm ▸ one_ne_zero))⟩
  invFun u := ⟨‖(u : H)‖⁻¹ • (u : H), inv_norm_smul_mem_unit_sphere_of_mem_nehariManifold u.2⟩
  left_inv w := by
    ext; have hw_norm : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hs_pos : 0 < nehariScale I (w : H) :=
      nehariScale_pos (norm_ne_zero_iff.mp (hw_norm.symm ▸ one_ne_zero))
    simp only [radialNehariProj_def, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw_norm,
      mul_one, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  right_inv u := by
    ext; have hu_pos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr (TauCeti.mem_nehariManifold_iff.mp u.2).1
    simp only [radialNehariProj_smul (u : H) (inv_pos.mpr hu_pos), radialNehariProj_eq_self u.2]
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_radialNehariProj.comp_continuous continuous_subtype_val fun w ↦
      mem_compl_singleton_iff.mpr
        (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp w.2).symm ▸ one_ne_zero))) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val.norm.inv₀ fun u ↦
      norm_ne_zero_iff.mpr (TauCeti.mem_nehariManifold_iff.mp u.2).1).smul continuous_subtype_val) _

/-- Coercion of `GraphSchrodinger.nehariHomeo` to `H`. -/
@[simp, grind =] theorem coe_nehariHomeo (w : Metric.sphere (0 : H) 1) :
    ((nehariHomeo I w : TauCeti.nehariManifold (actionFunctional I)) : H) =
      radialNehariProj I (w : H) := rfl

/-- Coercion of `(GraphSchrodinger.nehariHomeo I).symm` to `H`. -/
@[simp, grind =] theorem coe_nehariHomeo_symm (u : TauCeti.nehariManifold (actionFunctional I)) :
    ((nehariHomeo I).symm u : H) = ‖(u : H)‖⁻¹ • (u : H) := rfl

end NehariHomeo

/-! ### $C^1$ regularity of the reduced functional, sphere derivative, and Palais--Smale transfer -/

section ReducedCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The homogeneous *reduced action functional* `w ↦ actionFunctional I (radialNehariProj I w)`. -/
def reducedFunctionalHat (I : H → ℝ) (w : H) : ℝ := actionFunctional I (radialNehariProj I w)

/-- Definitional equality for `GraphSchrodinger.reducedFunctionalHat`. -/
theorem reducedFunctionalHat_def {I : H → ℝ} (w : H) :
    reducedFunctionalHat I w = actionFunctional I (radialNehariProj I w) := rfl

variable {I : H → ℝ} [IsSzulkinWethFunctional I]

/-- Value of `reducedFunctionalHat I` at `0`. -/
@[simp, grind =] theorem reducedFunctionalHat_zero : reducedFunctionalHat I (0 : H) = 0 := by
  simp [reducedFunctionalHat_def, IsSzulkinWethFunctional.map_zero]

/-- Positive scale invariance of `reducedFunctionalHat I`. -/
theorem reducedFunctionalHat_smul (w : H) {t : ℝ} (ht : 0 < t) :
    reducedFunctionalHat I (t • w) = reducedFunctionalHat I w := by
  rw [reducedFunctionalHat_def, reducedFunctionalHat_def, radialNehariProj_smul w ht]

private lemma exists_mvt_actionFunctional (x y : H) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      actionFunctional I (x + y) - actionFunctional I x =
        fderiv ℝ (actionFunctional I) (x + θ • y) y := by
  have hg_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ actionFunctional I (x + s • y))
      (fderiv ℝ (actionFunctional I) (x + t • y) y) t := by
    have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x + s • y‖ ^ 2) ⟪x + t • y, y⟫_ℝ t := by
      have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x + s • y‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ * s + ((1 / 2 : ℝ) * ‖y‖ ^ 2) * s ^ 2 := by
        ext s
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [heq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ * s) ⟪x, y⟫_ℝ t := by
        simpa using ((hasDerivAt_id' t).const_mul ⟪x, y⟫_ℝ).const_add ((1 / 2 : ℝ) * ‖x‖ ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖y‖ ^ 2) * s ^ 2) (t * ‖y‖ ^ 2) t := by
        convert (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * ‖y‖ ^ 2) using 1; ring
      exact h1.add h2
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • y) y t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
    have hI : HasDerivAt (fun s : ℝ ↦ I (x + s • y)) (fderiv ℝ I (x + t • y) y) t :=
      (((IsSzulkinWethFunctional.contDiff (I := I)).differentiable one_ne_zero)
        (x + t • y)).hasFDerivAt.comp_hasDerivAt t hlin
    rw [fderiv_actionFunctional_apply]
    exact hquad.sub hI
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ ↦ actionFunctional I (x + s • y))
    (fun t ↦ fderiv ℝ (actionFunctional I) (x + t • y) y) zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  refine ⟨θ, Ioo_subset_Icc_self hθ, ?_⟩
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hslope
  exact hslope.symm

/-- **Fréchet differentiability of `reducedFunctionalHat I` without $C^2$ regularity.** -/
theorem hasFDerivAt_reducedFunctionalHat {w : H} (hw : w ≠ 0) :
    HasFDerivAt (reducedFunctionalHat I)
      ((‖radialNehariProj I w‖ / ‖w‖) •
        fderiv ℝ (actionFunctional I) (radialNehariProj I w)) w := by
  rw [norm_radialNehariProj_div_norm hw, radialNehariProj_def, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε; let sw : ℝ := nehariScale I w; have hsw_pos : 0 < sw := nehariScale_pos hw
  let G : ℝ × H → (H →L[ℝ] ℝ) := fun p ↦ p.1 • fderiv ℝ (actionFunctional I) (p.1 • p.2)
  have hG_cont : Continuous G :=
    continuous_fst.smul (((contDiff_actionFunctional (I := I)).continuous_fderiv one_ne_zero).comp
      (continuous_fst.smul continuous_snd))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_nehariScale (I := I)).continuousAt (isOpen_compl_singleton.mem_nhds hw))
    δ₁ hδ₁_pos
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  filter_upwards [Metric.ball_mem_nhds (0 : H)
    (lt_min (half_pos hw_pos) (lt_min hδ₁_pos hδ₂_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_w : ‖h‖ < ‖w‖ / 2 := hh.trans_le (min_le_left _ _)
  have hh_lt_δ₁ : ‖h‖ < δ₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt_δ₂ : ‖h‖ < δ₂ := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwh_ne : w + h ≠ 0 := fun hzero ↦ by
    have hn : ‖h‖ = ‖w‖ := by rw [eq_neg_of_add_eq_zero_right hzero, norm_neg]
    linarith
  let swh : ℝ := nehariScale I (w + h)
  have hswh_dist : dist swh sw < δ₁ := hδ₂ (by simpa [dist_eq_norm] using hh_lt_δ₂)
  have hlow_ray : actionFunctional I (sw • w + sw • h) - actionFunctional I (sw • w) ≤
      reducedFunctionalHat I (w + h) - reducedFunctionalHat I w := by
    rw [reducedFunctionalHat_def, reducedFunctionalHat_def, radialNehariProj_def,
      radialNehariProj_def, ← smul_add]
    exact sub_le_sub_right (actionFunctional_smul_le_nehariScale (w + h) hsw_pos.le) _
  obtain ⟨θ₁, hθ₁, hmvt₁⟩ := exists_mvt_actionFunctional (I := I) (sw • w) (sw • h)
  have herr₁ : ‖G (sw, w + θ₁ • h) - G (sw, w)‖ ≤ ε := by
    rw [← dist_eq_norm]; refine (hδ₁ ?_).le; rw [Prod.dist_eq, dist_self]; refine max_lt hδ₁_pos ?_
    simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₁.1] using
      (mul_le_of_le_one_left (norm_nonneg h) hθ₁.2).trans_lt hh_lt_δ₁
  have hlow_err : -(ε * ‖h‖) ≤
      reducedFunctionalHat I (w + h) - reducedFunctionalHat I w - (G (sw, w)) h := by
    have hpt₁ : sw • w + θ₁ • (sw • h) = sw • (w + θ₁ • h) := by rw [smul_add, smul_comm θ₁ sw h]
    have hdiff₁ : fderiv ℝ (actionFunctional I) (sw • w + θ₁ • (sw • h)) (sw • h) - (G (sw, w)) h =
        (G (sw, w + θ₁ • h) - G (sw, w)) h := by simp [G, hpt₁]
    have habs : |(G (sw, w + θ₁ • h) - G (sw, w)) h| ≤
        ‖G (sw, w + θ₁ • h) - G (sw, w)‖ * ‖h‖ := by
      simpa only [Real.norm_eq_abs] using (G (sw, w + θ₁ • h) - G (sw, w)).le_opNorm h
    nlinarith [hlow_ray, hmvt₁, hdiff₁, neg_abs_le ((G (sw, w + θ₁ • h) - G (sw, w)) h),
      mul_le_mul_of_nonneg_right herr₁ (norm_nonneg h)]
  have hhigh_ray : reducedFunctionalHat I (w + h) - reducedFunctionalHat I w ≤
      actionFunctional I (swh • w + swh • h) - actionFunctional I (swh • w) := by
    rw [reducedFunctionalHat_def, reducedFunctionalHat_def, radialNehariProj_def,
      radialNehariProj_def, ← smul_add]
    exact sub_le_sub_left (actionFunctional_smul_le_nehariScale w (nehariScale_pos hwh_ne).le) _
  obtain ⟨θ₂, hθ₂, hmvt₂⟩ := exists_mvt_actionFunctional (I := I) (swh • w) (swh • h)
  have herr₂ : ‖G (swh, w + θ₂ • h) - G (sw, w)‖ ≤ ε := by
    rw [← dist_eq_norm]; refine (hδ₁ ?_).le; rw [Prod.dist_eq]; refine max_lt hswh_dist ?_
    simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₂.1] using
      (mul_le_of_le_one_left (norm_nonneg h) hθ₂.2).trans_lt hh_lt_δ₁
  have hhigh_err : reducedFunctionalHat I (w + h) - reducedFunctionalHat I w - (G (sw, w)) h ≤
      ε * ‖h‖ := by
    have hpt₂ : swh • w + θ₂ • (swh • h) = swh • (w + θ₂ • h) := by
      rw [smul_add, smul_comm θ₂ swh h]
    have hdiff₂ : fderiv ℝ (actionFunctional I) (swh • w + θ₂ • (swh • h)) (swh • h) -
        (G (sw, w)) h = (G (swh, w + θ₂ • h) - G (sw, w)) h := by simp [G, hpt₂]
    have habs : |(G (swh, w + θ₂ • h) - G (sw, w)) h| ≤
        ‖G (swh, w + θ₂ • h) - G (sw, w)‖ * ‖h‖ := by
      simpa only [Real.norm_eq_abs] using (G (swh, w + θ₂ • h) - G (sw, w)).le_opNorm h
    nlinarith [hhigh_ray, hmvt₂, hdiff₂, le_abs_self ((G (swh, w + θ₂ • h) - G (sw, w)) h),
      mul_le_mul_of_nonneg_right herr₂ (norm_nonneg h)]
  simpa only [Real.norm_eq_abs, id_eq] using abs_le.mpr ⟨hlow_err, hhigh_err⟩

/-- Pointwise evaluation of `fderiv ℝ (reducedFunctionalHat I)` on `H \ {0}`. -/
theorem fderiv_reducedFunctionalHat_apply {w : H} (hw : w ≠ 0) (z : H) :
    fderiv ℝ (reducedFunctionalHat I) w z =
      (‖radialNehariProj I w‖ / ‖w‖) *
        fderiv ℝ (actionFunctional I) (radialNehariProj I w) z := by
  rw [(hasFDerivAt_reducedFunctionalHat (I := I) hw).fderiv]; simp

/-- `reducedFunctionalHat I` is of class $C^1$ on `H \ {0}`. -/
theorem contDiffOn_reducedFunctionalHat :
    ContDiffOn ℝ 1 (reducedFunctionalHat I) {(0 : H)}ᶜ := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
  refine ⟨fun w hw ↦ (hasFDerivAt_reducedFunctionalHat hw).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  simp only [Nat.cast_zero, contDiffOn_zero]
  have hcont : ContinuousOn
      (fun w : H ↦ nehariScale I w • fderiv ℝ (actionFunctional I) (radialNehariProj I w))
      {(0 : H)}ᶜ := continuousOn_nehariScale.smul
    (((contDiff_actionFunctional (I := I)).continuous_fderiv one_ne_zero).comp_continuousOn
      continuousOn_radialNehariProj)
  refine hcont.congr fun w hw ↦ ?_; rw [mem_compl_singleton_iff] at hw
  rw [(hasFDerivAt_reducedFunctionalHat (I := I) hw).fderiv, norm_radialNehariProj_div_norm hw]

end ReducedCalculus

/-! ### Sphere tangent spaces, sphere derivative, and Palais--Smale correspondence -/

section SphereManifold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *tangent space* `T_w S = (ℝ ∙ w)ᗮ` to `Metric.sphere (0 : H) 1` at `w`. -/
def sphereTangent (w : Metric.sphere (0 : H) 1) : Submodule ℝ H := (ℝ ∙ (w : H))ᗮ

/-- Definitional equality for `GraphSchrodinger.sphereTangent`. -/
theorem sphereTangent_def (w : Metric.sphere (0 : H) 1) :
    sphereTangent w = (ℝ ∙ (w : H))ᗮ := rfl

/-- Orthogonality characterization of membership in `GraphSchrodinger.sphereTangent w`. -/
@[simp, grind =] theorem mem_sphereTangent_iff {w : Metric.sphere (0 : H) 1} {z : H} :
    z ∈ sphereTangent w ↔ ⟪(w : H), z⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private lemma norm_add_smul_sphereTangent_sq (w : Metric.sphere (0 : H) 1)
    (z : sphereTangent w) (t : ℝ) :
    ‖(w : H) + t • (z : H)‖ ^ 2 = 1 + t ^ 2 * ‖(z : H)‖ ^ 2 := by
  have hw : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hz : ⟪(w : H), t • (z : H)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, mem_sphereTangent_iff.mp z.2, mul_zero]
  rw [norm_add_sq_real, hw, hz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Radial normalization of `(w : H) + t • (z : H)` (`z : sphereTangent w`) lies on the unit sphere
for every `t : ℝ`. -/
theorem norm_add_smul_mem_unit_sphere (w : Metric.sphere (0 : H) 1)
    (z : sphereTangent w) (t : ℝ) :
    ‖(w : H) + t • (z : H)‖⁻¹ • ((w : H) + t • (z : H)) ∈ Metric.sphere (0 : H) 1 := by
  have hw : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hz : ⟪(w : H), t • (z : H)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, mem_sphereTangent_iff.mp z.2, mul_zero]
  have hsq : 1 ≤ ‖(w : H) + t • (z : H)‖ ^ 2 := by
    rw [norm_add_sq_real, hw, hz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (t * ‖(z : H)‖)]
  have hpos : 0 < ‖(w : H) + t • (z : H)‖ := by nlinarith [norm_nonneg ((w : H) + t • (z : H))]
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma dist_norm_add_smul_le (w : Metric.sphere (0 : H) 1) (z : sphereTangent w)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (⟨‖(w : H) + t • (z : H)‖⁻¹ • ((w : H) + t • (z : H)),
      norm_add_smul_mem_unit_sphere w z t⟩ : Metric.sphere (0 : H) 1) w ≤ t * ‖z‖ := by
  let r : ℝ := ‖(w : H) + t • (z : H)‖
  have hr_sq : r ^ 2 = 1 + t ^ 2 * ‖(z : H)‖ ^ 2 := norm_add_smul_sphereTangent_sq w z t
  have hr_ge : 1 ≤ r := by
    nlinarith [norm_nonneg ((w : H) + t • (z : H)), sq_nonneg (t * ‖(z : H)‖)]
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hw_norm : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hz_orth : ⟪(w : H), (z : H)⟫_ℝ = 0 := mem_sphereTangent_iff.mp z.2
  rw [Subtype.dist_eq, dist_eq_norm]
  have hchord_sq : ‖r⁻¹ • ((w : H) + t • (z : H)) - (w : H)‖ ^ 2 = 2 * (r - 1) / r := by
    have hunit : ‖r⁻¹ • ((w : H) + t • (z : H))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (norm_add_smul_mem_unit_sphere w z t)
    rw [norm_sub_sq_real, hunit, hw_norm, smul_add, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw_norm, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (w : H) (z : H), hz_orth]
    field_simp [hr_pos.ne']; ring
  have hle_sq : ‖r⁻¹ • ((w : H) + t • (z : H)) - (w : H)‖ ^ 2 ≤ (t * ‖(z : H)‖) ^ 2 := by
    rw [hchord_sq, mul_pow, show t ^ 2 * ‖(z : H)‖ ^ 2 = r ^ 2 - 1 by linarith [hr_sq],
      div_le_iff₀ hr_pos]; nlinarith [sq_nonneg (r - 1)]
  have habs := sq_le_sq.mp hle_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg ht (norm_nonneg _))] at habs

variable {I : H → ℝ} [IsSzulkinWethFunctional I]

variable (I) in
/-- The *reduced functional* `Ψ(w) = Φ(m(w))` on `Metric.sphere (0 : H) 1`. -/
def reducedFunctional (w : Metric.sphere (0 : H) 1) : ℝ := actionFunctional I (nehariHomeo I w)

/-- Definitional equality for `GraphSchrodinger.reducedFunctional`. -/
theorem reducedFunctional_def (w : Metric.sphere (0 : H) 1) :
    reducedFunctional I w = actionFunctional I (nehariHomeo I w) := rfl

/-- On `Metric.sphere (0 : H) 1`, `reducedFunctional I w` agrees with `reducedFunctionalHat I w`. -/
theorem reducedFunctional_eq_reducedFunctionalHat (w : Metric.sphere (0 : H) 1) :
    reducedFunctional I w = reducedFunctionalHat I (w : H) := rfl

/-- Compatibility of `reducedFunctional I` with `(nehariHomeo I).symm`. -/
@[simp, grind =] theorem reducedFunctional_symm (u : TauCeti.nehariManifold (actionFunctional I)) :
    reducedFunctional I ((nehariHomeo I).symm u) = actionFunctional I u := by
  rw [reducedFunctional_def, Homeomorph.apply_symm_apply]

/-- Continuity of `reducedFunctional I` on `Metric.sphere (0 : H) 1`. -/
theorem continuous_reducedFunctional : Continuous (reducedFunctional I) :=
  (contDiff_actionFunctional (I := I)).continuous.comp
    (continuous_subtype_val.comp (nehariHomeo I).continuous)

variable (I) in
/-- The *sphere derivative* `Ψ'(w) : sphereTangent w →L[ℝ] ℝ`. -/
def sphereDeriv (w : Metric.sphere (0 : H) 1) : sphereTangent w →L[ℝ] ℝ :=
  ‖(nehariHomeo I w : H)‖ •
    (fderiv ℝ (actionFunctional I) (nehariHomeo I w : H)).comp (sphereTangent w).subtypeL

/-- Definitional equality for `GraphSchrodinger.sphereDeriv`. -/
theorem sphereDeriv_def (w : Metric.sphere (0 : H) 1) : sphereDeriv I w =
    ‖(nehariHomeo I w : H)‖ •
      (fderiv ℝ (actionFunctional I) (nehariHomeo I w : H)).comp (sphereTangent w).subtypeL := rfl

/-- Pointwise evaluation of `GraphSchrodinger.sphereDeriv`. -/
@[simp, grind =] theorem sphereDeriv_apply (w : Metric.sphere (0 : H) 1) (z : sphereTangent w) :
    sphereDeriv I w z =
      ‖(nehariHomeo I w : H)‖ * fderiv ℝ (actionFunctional I) (nehariHomeo I w : H) (z : H) := rfl

/-- Directional derivative of `reducedFunctional I` along normalized tangent curves on `S`. -/
theorem hasDerivAt_reducedFunctional_sphere_curve (w : Metric.sphere (0 : H) 1)
    (z : sphereTangent w) : HasDerivAt (fun t : ℝ ↦ reducedFunctional I
      ⟨‖(w : H) + t • (z : H)‖⁻¹ • ((w : H) + t • (z : H)),
        norm_add_smul_mem_unit_sphere w z t⟩) (sphereDeriv I w z) 0 := by
  have heq : (fun t : ℝ ↦ reducedFunctional I
      ⟨‖(w : H) + t • (z : H)‖⁻¹ • ((w : H) + t • (z : H)),
        norm_add_smul_mem_unit_sphere w z t⟩) =
      fun t : ℝ ↦ reducedFunctionalHat I ((w : H) + t • (z : H)) := by
    ext t
    have hsq : 1 ≤ ‖(w : H) + t • (z : H)‖ ^ 2 := by
      rw [norm_add_smul_sphereTangent_sq w z t]; nlinarith [sq_nonneg (t * ‖(z : H)‖)]
    have hpos : 0 < ‖(w : H) + t • (z : H)‖ := by nlinarith [norm_nonneg ((w : H) + t • (z : H))]
    rw [reducedFunctional_eq_reducedFunctionalHat, reducedFunctionalHat_smul _ (inv_pos.mpr hpos)]
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ (w : H) + t • (z : H)) (z : H) (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (z : H)).const_add (w : H)
  have hw_ne : (w : H) ≠ 0 := ne_zero_of_mem_unit_sphere w
  have hw_norm : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hderiv : HasDerivAt ((reducedFunctionalHat I) ∘ fun t : ℝ ↦ (w : H) + t • (z : H))
      (fderiv ℝ (reducedFunctionalHat I) (w : H) (z : H)) 0 := by
    have hf : HasFDerivAt (reducedFunctionalHat I)
        (fderiv ℝ (reducedFunctionalHat I) (w : H)) ((w : H) + (0 : ℝ) • (z : H)) := by
      simpa only [zero_smul, add_zero] using
        (hasFDerivAt_reducedFunctionalHat (I := I) hw_ne).differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hlin
  have hval : fderiv ℝ (reducedFunctionalHat I) (w : H) (z : H) = sphereDeriv I w z := by
    rw [fderiv_reducedFunctionalHat_apply hw_ne, hw_norm, div_one, sphereDeriv_apply,
      coe_nehariHomeo]
  rwa [hval] at hderiv

/-- **Exact operator-norm identity** for `sphereDeriv I w`. -/
theorem norm_sphereDeriv_eq (w : Metric.sphere (0 : H) 1) : ‖sphereDeriv I w‖ =
      ‖(nehariHomeo I w : H)‖ * ‖fderiv ℝ (actionFunctional I) (nehariHomeo I w : H)‖ := by
  let u : H := (nehariHomeo I w : H); let L : H →L[ℝ] ℝ := fderiv ℝ (actionFunctional I) u
  have hu_mem : u ∈ TauCeti.nehariManifold (actionFunctional I) := (nehariHomeo I w).2
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (TauCeti.mem_nehariManifold_iff.mp hu_mem).1
  have hLw : L (w : H) = 0 := by
    have hLu : L u = 0 := (TauCeti.mem_nehariManifold_iff.mp hu_mem).2
    have hu_eq : u = nehariScale I (w : H) • (w : H) := rfl
    rw [hu_eq, map_smul, smul_eq_mul] at hLu
    exact (mul_eq_zero.mp hLu).resolve_left (nehariScale_pos (ne_zero_of_mem_unit_sphere w)).ne'
  refine le_antisymm ?_ ?_
  · refine (sphereDeriv I w).opNorm_le_bound (mul_nonneg hu_pos.le (norm_nonneg L)) fun z ↦ ?_
    rw [sphereDeriv_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
    have hLz : |L (z : H)| ≤ ‖L‖ * ‖(z : H)‖ := by
      simpa only [Real.norm_eq_abs] using L.le_opNorm (z : H)
    have hcoe : ‖(z : H)‖ = ‖z‖ := rfl; rw [hcoe] at hLz; nlinarith
  · have hL_le : ‖L‖ ≤ ‖sphereDeriv I w‖ / ‖u‖ := by
      refine L.opNorm_le_bound (div_nonneg (norm_nonneg _) hu_pos.le) fun v ↦ ?_
      let c : ℝ := ⟪(w : H), v⟫_ℝ; let z₀ : H := v - c • (w : H)
      have hw_norm : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hz₀_mem : z₀ ∈ sphereTangent w := by
        rw [mem_sphereTangent_iff, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hw_norm]; dsimp [c]; ring
      let z : sphereTangent w := ⟨z₀, hz₀_mem⟩
      have hz_norm : ‖z‖ ≤ ‖v‖ := by
        have horth : ⟪c • (w : H), z₀⟫_ℝ = 0 := by
          rw [real_inner_smul_left, mem_sphereTangent_iff.mp hz₀_mem, mul_zero]
        have hpyth : ‖v‖ ^ 2 = ‖c • (w : H)‖ ^ 2 + ‖z₀‖ ^ 2 := by
          rw [show v = c • (w : H) + z₀ from (add_sub_cancel _ _).symm, norm_add_sq_real, horth]
          ring
        have habs := sq_le_sq.mp (by linarith [sq_nonneg ‖c • (w : H)‖] : ‖z₀‖ ^ 2 ≤ ‖v‖ ^ 2)
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
      have hLv : L v = L z₀ := by
        rw [show v = c • (w : H) + z₀ from (add_sub_cancel _ _).symm,
          map_add, map_smul, smul_eq_mul, hLw, mul_zero, zero_add]
      have h1 : ‖u‖ * ‖L v‖ = ‖sphereDeriv I w z‖ := by
        rw [hLv, sphereDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
      have hsd : ‖u‖ * ‖L v‖ ≤ ‖sphereDeriv I w‖ * ‖v‖ :=
        h1.trans_le ((sphereDeriv I w).le_opNorm z |>.trans
          (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
      rw [div_mul_eq_mul_div, le_div_iff₀ hu_pos]; linarith [hsd]
    rwa [le_div_iff₀ hu_pos, mul_comm] at hL_le

/-- **Critical-point equivalence** between `reducedFunctional I` and `actionFunctional I`. -/
theorem sphereDeriv_eq_zero_iff {w : Metric.sphere (0 : H) 1} :
    sphereDeriv I w = 0 ↔ fderiv ℝ (actionFunctional I) (nehariHomeo I w : H) = 0 := by
  have hu_ne : (nehariHomeo I w : H) ≠ 0 :=
    (TauCeti.mem_nehariManifold_iff.mp (nehariHomeo I w).2).1
  rw [← norm_eq_zero, ← norm_eq_zero (a := fderiv ℝ _ _), norm_sphereDeriv_eq, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (norm_ne_zero_iff.mpr hu_ne), fun h ↦ Or.inr h⟩

variable (I) in
/-- Sphere Palais--Smale sequence at level `c` for `reducedFunctional I`. -/
def IsSpherePalaisSmaleSeqAt (c : ℝ) (w : ℕ → Metric.sphere (0 : H) 1) : Prop :=
  Tendsto (reducedFunctional I ∘ w) atTop (𝓝 c) ∧
    Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0)

/-- Definitional equality for `GraphSchrodinger.IsSpherePalaisSmaleSeqAt`. -/
theorem isSpherePalaisSmaleSeqAt_def (c : ℝ) (w : ℕ → Metric.sphere (0 : H) 1) :
    IsSpherePalaisSmaleSeqAt I c w = (Tendsto (reducedFunctional I ∘ w) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0)) := rfl

/-- Characterization of `GraphSchrodinger.IsSpherePalaisSmaleSeqAt`. -/
@[simp, grind =] theorem isSpherePalaisSmaleSeqAt_iff {c : ℝ} {w : ℕ → Metric.sphere (0 : H) 1} :
    IsSpherePalaisSmaleSeqAt I c w ↔ Tendsto (reducedFunctional I ∘ w) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0) := Iff.rfl

variable (I) in
/-- Bounded-energy sphere Palais--Smale sequence for `reducedFunctional I`. -/
def IsSpherePalaisSmaleSeq (w : ℕ → Metric.sphere (0 : H) 1) : Prop :=
  Bornology.IsBounded (range (reducedFunctional I ∘ w)) ∧
    Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0)

/-- Definitional equality for `GraphSchrodinger.IsSpherePalaisSmaleSeq`. -/
theorem isSpherePalaisSmaleSeq_def (w : ℕ → Metric.sphere (0 : H) 1) :
    IsSpherePalaisSmaleSeq I w = (Bornology.IsBounded (range (reducedFunctional I ∘ w)) ∧
      Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0)) := rfl

/-- Characterization of `GraphSchrodinger.IsSpherePalaisSmaleSeq`. -/
@[simp, grind =] theorem isSpherePalaisSmaleSeq_iff {w : ℕ → Metric.sphere (0 : H) 1} :
    IsSpherePalaisSmaleSeq I w ↔ Bornology.IsBounded (range (reducedFunctional I ∘ w)) ∧
      Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0) := Iff.rfl

/-- Bounded-energy Palais--Smale sequence for `φ : E → ℝ`. -/
def IsPalaisSmaleSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (u : ℕ → E) : Prop :=
  Bornology.IsBounded (range (φ ∘ u)) ∧ Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0)

/-- Definitional equality for `GraphSchrodinger.IsPalaisSmaleSeq`. -/
theorem isPalaisSmaleSeq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (u : ℕ → E) : IsPalaisSmaleSeq φ u =
      (Bornology.IsBounded (range (φ ∘ u)) ∧
        Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0)) := rfl

/-- Characterization of `GraphSchrodinger.IsPalaisSmaleSeq`. -/
@[simp, grind =] theorem isPalaisSmaleSeq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {u : ℕ → E} : IsPalaisSmaleSeq φ u ↔ Bornology.IsBounded (range (φ ∘ u)) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) := Iff.rfl

private lemma tendsto_norm_fderiv_nehariHomeo_of_sphere {w : ℕ → Metric.sphere (0 : H) 1}
    (hd : Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖fderiv ℝ (actionFunctional I) (nehariHomeo I (w n) : H)‖) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_nehariManifold_norm_lower_bound (I := I)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hd.div_const δ)
    (fun n ↦ norm_nonneg (fderiv ℝ (actionFunctional I) (nehariHomeo I (w n) : H))) fun n ↦ ?_
  rw [le_div_iff₀ hδ_pos, norm_sphereDeriv_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hδ (nehariHomeo I (w n) : H) (nehariHomeo I (w n)).2)
    (norm_nonneg (fderiv ℝ (actionFunctional I) (nehariHomeo I (w n) : H)))

/-- **Palais--Smale transfer (`S → N`, level `c`).** -/
theorem isPalaisSmaleSeqAt_nehariHomeo_of_sphere {c : ℝ} {w : ℕ → Metric.sphere (0 : H) 1}
    (hw : IsSpherePalaisSmaleSeqAt I c w) :
    TauCeti.IsPalaisSmaleSeqAt (actionFunctional I) c (fun n ↦ (nehariHomeo I (w n) : H)) :=
  TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hw.1, tendsto_norm_fderiv_nehariHomeo_of_sphere hw.2⟩

/-- **Palais--Smale transfer (`S → N`, bounded energy).** -/
theorem isPalaisSmaleSeq_nehariHomeo_of_sphere {w : ℕ → Metric.sphere (0 : H) 1}
    (hw : IsSpherePalaisSmaleSeq I w) :
    IsPalaisSmaleSeq (actionFunctional I) (fun n ↦ (nehariHomeo I (w n) : H)) :=
  ⟨hw.1, tendsto_norm_fderiv_nehariHomeo_of_sphere hw.2⟩

private lemma tendsto_norm_sphereDeriv_symm_of_bounded
    {u : ℕ → TauCeti.nehariManifold (actionFunctional I)}
    (hbdd : Bornology.IsBounded (range fun n ↦ (u n : H)))
    (hd : Tendsto (fun n ↦ ‖fderiv ℝ (actionFunctional I) (u n : H)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖sphereDeriv I ((nehariHomeo I).symm (u n))‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hd.const_mul (max C 0))
    (fun n ↦ norm_nonneg (sphereDeriv I ((nehariHomeo I).symm (u n)))) fun n ↦ ?_
  rw [norm_sphereDeriv_eq, Homeomorph.apply_symm_apply]
  exact mul_le_mul_of_nonneg_right
    ((hC (u n : H) (mem_range_self n)).trans (le_max_left C 0)) (norm_nonneg _)

/-- **Palais--Smale transfer (`N → S`, level `c`).** -/
theorem isSpherePalaisSmaleSeqAt_nehariHomeo_symm {c : ℝ}
    {u : ℕ → TauCeti.nehariManifold (actionFunctional I)}
    (hbdd : Bornology.IsBounded (range fun n ↦ (u n : H)))
    (hu : TauCeti.IsPalaisSmaleSeqAt (actionFunctional I) c (fun n ↦ (u n : H))) :
    IsSpherePalaisSmaleSeqAt I c (fun n ↦ (nehariHomeo I).symm (u n)) :=
  ⟨(TauCeti.isPalaisSmaleSeqAt_iff.mp hu).1.congr fun n ↦ (reducedFunctional_symm (u n)).symm,
    tendsto_norm_sphereDeriv_symm_of_bounded hbdd (TauCeti.isPalaisSmaleSeqAt_iff.mp hu).2⟩

/-- **Palais--Smale transfer (`N → S`, bounded energy).** -/
theorem isSpherePalaisSmaleSeq_nehariHomeo_symm
    {u : ℕ → TauCeti.nehariManifold (actionFunctional I)}
    (hbdd : Bornology.IsBounded (range fun n ↦ (u n : H)))
    (hu : IsPalaisSmaleSeq (actionFunctional I) (fun n ↦ (u n : H))) :
    IsSpherePalaisSmaleSeq I (fun n ↦ (nehariHomeo I).symm (u n)) := by
  have hrng : range (reducedFunctional I ∘ fun n ↦ (nehariHomeo I).symm (u n)) =
      range (actionFunctional I ∘ fun n ↦ (u n : H)) := by ext y; simp [Function.comp_def]
  exact ⟨hrng ▸ hu.1, tendsto_norm_sphereDeriv_symm_of_bounded hbdd hu.2⟩

/-- On any real inner product space `H`, `⨅ w, reducedFunctional I w` equals
`TauCeti.nehariInfimum (actionFunctional I)`. -/
theorem iInf_reducedFunctional_eq_nehariInfimum :
    (⨅ w : Metric.sphere (0 : H) 1, reducedFunctional I w) =
      TauCeti.nehariInfimum (actionFunctional I) := by
  have hrng : range (reducedFunctional I) =
      actionFunctional I '' TauCeti.nehariManifold (actionFunctional I) := by
    ext y; simp only [mem_range, mem_image]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨(nehariHomeo I w : H), (nehariHomeo I w).2, hw⟩,
      fun ⟨u, hu, hy⟩ ↦ ⟨(nehariHomeo I).symm ⟨u, hu⟩, by simpa using hy⟩⟩
  rw [iInf, hrng, TauCeti.nehariInfimum_def]

/-! ### Ekeland $(PS)_c$-sequence existence at the Nehari ground-state level -/

section EkelandSphere

private lemma norm_sphereDeriv_le_of_ekeland {w : Metric.sphere (0 : H) 1} {γ : ℝ} (hγ : 0 ≤ γ)
    (hek : ∀ v : Metric.sphere (0 : H) 1, v ≠ w →
      reducedFunctional I w < reducedFunctional I v + γ * dist v w) :
    ‖sphereDeriv I w‖ ≤ γ := by
  have hek_le (v : Metric.sphere (0 : H) 1) :
      reducedFunctional I w ≤ reducedFunctional I v + γ * dist v w := by
    rcases eq_or_ne v w with rfl | hne; · simp
    · exact (hek v hne).le
  refine (sphereDeriv I w).opNorm_le_bound hγ fun z ↦ ?_
  have hlower (u : sphereTangent w) : -(γ * ‖u‖) ≤ sphereDeriv I w u := by
    let c : ℝ → Metric.sphere (0 : H) 1 := fun t ↦ ⟨‖(w : H) + t • (u : H)‖⁻¹ •
      ((w : H) + t • (u : H)), norm_add_smul_mem_unit_sphere w u t⟩
    have hc0 : c 0 = w := by
      ext; have hw_norm : ‖(w : H)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2; simp [c, hw_norm]
    have hderiv := hasDerivAt_reducedFunctional_sphere_curve (I := I) w u
    have hpos_lim : Tendsto
        (fun t : ℝ ↦ t⁻¹ * (reducedFunctional I (c t) - reducedFunctional I (c 0)))
        (𝓝[>] 0) (𝓝 (sphereDeriv I w u)) := by
      simpa only [zero_add, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
            mem_compl_singleton_iff.mpr (ne_of_gt hx))
    refine ge_of_tendsto hpos_lim ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmul : -(γ * (t * ‖u‖)) ≤ reducedFunctional I (c t) - reducedFunctional I w := by
      linarith [hek_le (c t), mul_le_mul_of_nonneg_left (dist_norm_add_smul_le w u ht.le) hγ]
    have hdiv := div_le_div_of_nonneg_right hmul ht.le
    have hsimp : (-(γ * (t * ‖u‖))) / t = -(γ * ‖u‖) := by field_simp [ht.ne']
    rw [hc0, ← div_eq_inv_mul, ← hsimp]; exact hdiv
  rw [Real.norm_eq_abs, abs_le]; refine ⟨hlower z, ?_⟩
  have hneg := hlower (-z); rw [map_neg, norm_neg] at hneg; linarith

variable [CompleteSpace H] [Nontrivial H]

/-- **Ekeland $(PS)_c$-sequence at the Nehari ground-state level.** -/
theorem exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum :
    ∃ w : ℕ → Metric.sphere (0 : H) 1,
      IsSpherePalaisSmaleSeqAt I (TauCeti.nehariInfimum (actionFunctional I)) w ∧
      TauCeti.IsPalaisSmaleSeqAt (actionFunctional I)
        (TauCeti.nehariInfimum (actionFunctional I)) (fun n ↦ (nehariHomeo I (w n) : H)) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hS_ne : (Metric.sphere (0 : H) 1).Nonempty :=
    ⟨‖v₀‖⁻¹ • v₀, norm_smul_inv_mem_unit_sphere hv₀⟩
  let φ : H → ℝ := fun x ↦
    if hx : x ∈ Metric.sphere (0 : H) 1 then reducedFunctional I ⟨x, hx⟩ else 0
  have hφ_img : φ '' Metric.sphere (0 : H) 1 =
      actionFunctional I '' TauCeti.nehariManifold (actionFunctional I) := by
    ext y; simp only [mem_image]; refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ?_⟩
    · dsimp only [φ] at hy; rw [dite_eq_left_of_eq_true (eq_true hx)] at hy
      exact ⟨(nehariHomeo I ⟨x, hx⟩ : H), (nehariHomeo I ⟨x, hx⟩).2, hy⟩
    · let w := (nehariHomeo I).symm ⟨u, hu⟩; refine ⟨(w : H), w.2, ?_⟩
      dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true w.2)]
      rw [show (⟨(w : H), w.2⟩ : Metric.sphere (0 : H) 1) = w from rfl, reducedFunctional_symm]
      exact hy
  have hφ_bdd : BddBelow (φ '' Metric.sphere (0 : H) 1) :=
    hφ_img ▸ bddBelow_image_nehariManifold_actionFunctional
  have hφ_sInf : sInf (φ '' Metric.sphere (0 : H) 1) =
      TauCeti.nehariInfimum (actionFunctional I) := by rw [hφ_img, TauCeti.nehariInfimum_def]
  have hφ_contOn : ContinuousOn φ (Metric.sphere (0 : H) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Metric.sphere (0 : H) 1).domRestrict φ = reducedFunctional I := by
      ext w; dsimp [Set.domRestrict, φ]; rw [dite_eq_left_of_eq_true (eq_true w.2)]
    exact heq ▸ continuous_reducedFunctional
  have hstep (n : ℕ) : ∃ wn : Metric.sphere (0 : H) 1,
      TauCeti.nehariInfimum (actionFunctional I) ≤ reducedFunctional I wn ∧
      reducedFunctional I wn ≤
        TauCeti.nehariInfimum (actionFunctional I) + (((n : ℝ) + 1)⁻¹) ^ 2 ∧
      ‖sphereDeriv I wn‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    let δ : ℝ := ((n : ℝ) + 1)⁻¹; have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMinOn hS_ne hφ_bdd (sq_pos_of_pos hδ_pos)
    obtain ⟨y, hyS, hle, -, hstrict⟩ := hx₀.exists_ekeland Metric.isClosed_sphere
      hφ_contOn.lowerSemicontinuousOn hφ_bdd (sq_pos_of_pos hδ_pos) hδ_pos
    have hslope : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ_pos.ne']
    rw [hslope] at hle hstrict; let wn : Metric.sphere (0 : H) 1 := ⟨y, hyS⟩
    have hy_val : φ y = reducedFunctional I wn := by
      dsimp only [φ, wn]; rw [dite_eq_left_of_eq_true (eq_true hyS)]
    have hx₀_le : φ x₀ ≤ TauCeti.nehariInfimum (actionFunctional I) + δ ^ 2 := by
      simpa only [← hφ_sInf] using hx₀.le_sInf_add
    have hc_le : TauCeti.nehariInfimum (actionFunctional I) ≤ reducedFunctional I wn := by
      rw [← hy_val, ← hφ_sInf]; exact csInf_le hφ_bdd (mem_image_of_mem φ hyS)
    have hwn_le : reducedFunctional I wn ≤
        TauCeti.nehariInfimum (actionFunctional I) + δ ^ 2 := by
      linarith [hy_val, hx₀_le, mul_nonneg hδ_pos.le (dist_nonneg (x := y) (y := x₀))]
    refine ⟨wn, hc_le, hwn_le, norm_sphereDeriv_le_of_ekeland hδ_pos.le fun v hv ↦ ?_⟩
    have hlt := hstrict (v : H) v.2 (Subtype.coe_ne_coe.mpr hv); dsimp only [φ] at hlt
    rw [dite_eq_left_of_eq_true (eq_true hyS), dite_eq_left_of_eq_true (eq_true v.2)] at hlt
    simpa only [Subtype.dist_eq] using hlt
  choose w hw_low hw_high hw_deriv using hstep
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hsphere_ps : IsSpherePalaisSmaleSeqAt I (TauCeti.nehariInfimum (actionFunctional I)) w :=
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, zero_pow two_ne_zero] using tendsto_const_nhds.add (hinv.pow 2))
      hw_low hw_high,
     tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ norm_nonneg (sphereDeriv I (w n))) hw_deriv⟩
  exact ⟨w, hsphere_ps, isPalaisSmaleSeqAt_nehariHomeo_of_sphere hsphere_ps⟩

end EkelandSphere

end SphereManifold

/-! ### Domain-authentic witnesses and Palais--Smale transfer counterexample -/

section CounterexampleAndWitnesses

/-- Negative witness: on any nontrivial `H`, the zero functional fails `IsSzulkinWethFunctional`. -/
theorem not_isSzulkinWethFunctional_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] : ¬ IsSzulkinWethFunctional (fun _ : H ↦ (0 : ℝ)) := by
  intro hI; obtain ⟨u, hu⟩ := exists_ne (0 : H)
  exact (I_pos_of_ne_zero (I := fun _ : H ↦ (0 : ℝ)) hu).ne' rfl

/-- Anisotropic quartic `(1 / 4) * ((u 0) ^ 4 + 2 * (u 1) ^ 4)` on `EuclideanSpace ℝ (Fin 2)`. -/
def anisotropicQuarticI (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ((u 0) ^ 4 + 2 * (u 1) ^ 4)

/-- Function-level definitional equality for `GraphSchrodinger.anisotropicQuarticI`. -/
theorem anisotropicQuarticI_def : anisotropicQuarticI =
    fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * ((u 0) ^ 4 + 2 * (u 1) ^ 4) := rfl

/-- Pointwise evaluation of `GraphSchrodinger.anisotropicQuarticI`. -/
@[simp, grind =] theorem anisotropicQuarticI_apply (u : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuarticI u = (1 / 4 : ℝ) * ((u 0) ^ 4 + 2 * (u 1) ^ 4) := rfl

private lemma hasFDerivAt_anisotropicQuarticI (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt anisotropicQuarticI ((u 0) ^ 3 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      (2 * (u 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) 1) u := by
  let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp₀ : HasFDerivAt ((fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4) ∘ p₀) ((u 0) ^ 3 • p₀) u := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4) ((u 0) ^ 3) (u 0) := by
      convert (hasDerivAt_pow 4 (u 0)).const_mul (1 / 4 : ℝ) using 1; ring
    exact hd.comp_hasFDerivAt u p₀.hasFDerivAt
  have hp₁ : HasFDerivAt ((fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4) ∘ p₁) ((2 * (u 1) ^ 3) • p₁) u := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4) (2 * (u 1) ^ 3) (u 1) := by
      convert (hasDerivAt_pow 4 (u 1)).const_mul (1 / 2 : ℝ) using 1; ring
    exact hd.comp_hasFDerivAt u p₁.hasFDerivAt
  have heq : anisotropicQuarticI =
      ((fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4) ∘ p₀) + ((fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4) ∘ p₁) := by
    ext x; dsimp [anisotropicQuarticI, p₀, p₁]; ring
  rw [heq]; exact hp₀.add hp₁

private lemma coord_abs_le_norm (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  have hsq : (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
  have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (norm_nonneg u)] at habs

private lemma quartic_sum_pos_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < (u 0) ^ 4 + 2 * (u 1) ^ 4 := by
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm_pos
  rcases ne_or_eq (u 0) 0 with h0 | h0
  · linarith [show 0 < (u 0) ^ 4 by positivity, show 0 ≤ 2 * (u 1) ^ 4 by positivity]
  · have h1 : u 1 ≠ 0 := fun h1 ↦ by simp [h0, h1] at hnorm_pos
    linarith [show 0 < 2 * (u 1) ^ 4 by positivity, show 0 ≤ (u 0) ^ 4 by positivity]

/-- Domain-authentic instantiation of `IsSzulkinWethFunctional` on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsSzulkinWethFunctionalAnisotropicQuarticI :
    IsSzulkinWethFunctional anisotropicQuarticI where
  contDiff := by
    let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let p₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
    exact contDiff_const.mul ((p₀.contDiff.pow 4).add (contDiff_const.mul (p₁.contDiff.pow 4)))
  map_zero := by simp
  fderiv_littleO := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hnorm_op (u : EuclideanSpace ℝ (Fin 2)) :
        ‖fderiv ℝ anisotropicQuarticI u‖ ≤ 3 * ‖u‖ ^ 3 := by
      rw [(hasFDerivAt_anisotropicQuarticI u).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Real.norm_eq_abs]
      have h0 : |(u 0) ^ 3 * v 0| ≤ ‖u‖ ^ 3 * ‖v‖ := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le_norm u 0) 3)
          (coord_abs_le_norm v 0) (abs_nonneg _) (by positivity)
      have h1 : |2 * (u 1) ^ 3 * v 1| ≤ 2 * ‖u‖ ^ 3 * ‖v‖ := by
        rw [show 2 * (u 1) ^ 3 * v 1 = 2 * ((u 1) ^ 3 * v 1) by ring, abs_mul,
          abs_of_pos zero_lt_two, abs_mul, abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le_norm u 1) 3)
            (coord_abs_le_norm v 1) (abs_nonneg _) (by positivity)) zero_le_two
      linarith [abs_add_le ((u 0) ^ 3 * v 0) (2 * (u 1) ^ 3 * v 1)]
    let r : ℝ := √(c / 3); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hr_pos] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hle : ‖u‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu.le 2
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ c / 3)] at hle
    calc ‖fderiv ℝ anisotropicQuarticI u‖ ≤ 3 * ‖u‖ ^ 3 := hnorm_op u
      _ = (3 * ‖u‖ ^ 2) * ‖u‖ := by ring
      _ ≤ c * ‖id u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  strictMonoOn_ray u hu a ha b hb hab := by
    have hray (s : ℝ) (hs : 0 < s) :
        fderiv ℝ anisotropicQuarticI (s • u) u / s = s ^ 2 * ((u 0) ^ 4 + 2 * (u 1) ^ 4) := by
      rw [(hasFDerivAt_anisotropicQuarticI (s • u)).fderiv]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
      field_simp [hs.ne']
    change fderiv ℝ anisotropicQuarticI (a • u) u / a < fderiv ℝ anisotropicQuarticI (b • u) u / b
    rw [hray a ha, hray b hb]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hab ha.le two_ne_zero)
      (quartic_sum_pos_of_ne_zero hu)
  superquadratic_weakCompact W h0W hW_comp M := by
    by_cases hW_ne : W.Nonempty
    · let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
      let p₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
      let g : WeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun x ↦
        ((topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip x p₀) ^ 4 +
          2 * ((topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip x p₁) ^ 4
      have hg_cont : Continuous g :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip p₀).pow 4).add
          (continuous_const.mul ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip p₁).pow 4))
      obtain ⟨_, ⟨u₀, hu₀W, rfl⟩, hu₀_min⟩ :=
        hW_comp.exists_isMinOn (hW_ne.image _) hg_cont.continuousOn
      let δ : ℝ := (u₀ 0) ^ 4 + 2 * (u₀ 1) ^ 4
      have hδ_pos : 0 < δ := quartic_sum_pos_of_ne_zero fun h0 ↦ h0W (h0 ▸ hu₀W)
      let K : ℝ := √(4 * max M 0 / δ) + 1
      refine ⟨K, by positivity, fun s hs u huW ↦ ?_⟩
      have hs_pos : 0 < s := (by positivity : (0 : ℝ) < K).trans hs
      have hδ_le : δ ≤ (u 0) ^ 4 + 2 * (u 1) ^ 4 :=
        isMinOn_iff.mp hu₀_min (toWeakSpace ℝ _ u) (mem_image_of_mem _ huW)
      have hs_sq : 4 * max M 0 / δ < s ^ 2 := by
        have hpow := pow_lt_pow_left₀ (by dsimp [K] at hs; linarith : √(4 * max M 0 / δ) < s)
          (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at hpow
      have hval : anisotropicQuarticI (s • u) / s ^ 2 =
          (1 / 4 : ℝ) * s ^ 2 * ((u 0) ^ 4 + 2 * (u 1) ^ 4) := by
        rw [anisotropicQuarticI_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp [hs_pos.ne']
      rw [hval]; rw [div_lt_iff₀ hδ_pos] at hs_sq
      linarith [le_max_left M 0, mul_le_mul_of_nonneg_left hδ_le (sq_nonneg s)]
    · exact ⟨1, zero_lt_one, fun _ _ u huW ↦ (hW_ne ⟨u, huW⟩).elim⟩

/-- **Sharpness counterexample for Palais--Smale transfer without `u n ∈ nehariManifold`.** -/
theorem exists_bounded_palaisSmale_not_spherePalaisSmale :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2))
      (w : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (∀ n, u n ≠ 0) ∧ (∀ n, (w n : EuclideanSpace ℝ (Fin 2)) = ‖u n‖⁻¹ • u n) ∧
      Bornology.IsBounded (range u) ∧
      TauCeti.IsPalaisSmaleSeqAt (actionFunctional anisotropicQuarticI) 0 u ∧
      ¬ Tendsto (fun n ↦ ‖sphereDeriv anisotropicQuarticI (w n)‖) atTop (𝓝 0) := by
  let w₀_vec : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 5 : ℝ), (4 / 5 : ℝ)]
  let z₀_vec : EuclideanSpace ℝ (Fin 2) := !₂[-(4 / 5 : ℝ), (3 / 5 : ℝ)]
  have hw₀_norm : ‖w₀_vec‖ = 1 := by
    have hsq : ‖w₀_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w₀_vec]
    nlinarith [norm_nonneg w₀_vec]
  have hw₀_ne : w₀_vec ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
  let w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨w₀_vec, mem_sphere_zero_iff_norm.mpr hw₀_norm⟩
  have hz₀_mem : z₀_vec ∈ sphereTangent w₀ := by
    rw [mem_sphereTangent_iff, PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_two]
    norm_num [w₀, w₀_vec, z₀_vec]
  let z₀ : sphereTangent w₀ := ⟨z₀_vec, hz₀_mem⟩
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ ((n : ℝ) + 1)⁻¹ • w₀_vec
  have hu_ne (n : ℕ) : u n ≠ 0 := smul_ne_zero (inv_pos.mpr (by positivity)).ne' hw₀_ne
  let w : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun n ↦ ⟨‖u n‖⁻¹ • u n, norm_smul_inv_mem_unit_sphere (hu_ne n)⟩
  have hu_bdd : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hw₀_norm, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hu_lim : Tendsto u atTop (𝓝 0) := by simpa only [zero_smul] using hinv.smul_const w₀_vec
  have hu_ps : TauCeti.IsPalaisSmaleSeqAt (actionFunctional anisotropicQuarticI) 0 u := by
    rw [TauCeti.isPalaisSmaleSeqAt_iff]
    have hΦ0 : actionFunctional anisotropicQuarticI 0 = 0 := by simp
    have hdf0 : ‖fderiv ℝ (actionFunctional anisotropicQuarticI) 0‖ = 0 := by
      rw [norm_eq_zero]; ext v; simp
    exact ⟨hΦ0 ▸ ((contDiff_actionFunctional (I := anisotropicQuarticI)).continuous.tendsto 0).comp
      hu_lim, hdf0 ▸ (((contDiff_actionFunctional (I := anisotropicQuarticI)).continuous_fderiv
        one_ne_zero).norm.tendsto 0).comp hu_lim⟩
  refine ⟨u, w, hu_ne, fun _ ↦ rfl, hu_bdd, hu_ps, fun hlim ↦ ?_⟩
  have hnorm_eq (n : ℕ) : w n = w₀ := by
    ext; have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    simp only [w, u, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hw₀_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul, w₀]
  have hconst_zero : ‖sphereDeriv anisotropicQuarticI w₀‖ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ by rw [hnorm_eq n]) hlim
  have hsd_zero : sphereDeriv anisotropicQuarticI w₀ z₀ = 0 := by
    rw [norm_eq_zero.mp hconst_zero]; simp
  let s : ℝ := nehariScale anisotropicQuarticI w₀_vec; have hs_pos : 0 < s := nehariScale_pos hw₀_ne
  have hcoe : (nehariHomeo anisotropicQuarticI w₀ : EuclideanSpace ℝ (Fin 2)) = s • w₀_vec := rfl
  rw [sphereDeriv_apply, hcoe, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw₀_norm, mul_one,
    fderiv_actionFunctional_apply, real_inner_smul_left, mem_sphereTangent_iff.mp hz₀_mem,
    mul_zero, zero_sub, (hasFDerivAt_anisotropicQuarticI (s • w₀_vec)).fderiv] at hsd_zero
  dsimp only [z₀] at hsd_zero
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
    at hsd_zero
  have hval : (s * w₀_vec 0) ^ 3 * z₀_vec 0 + 2 * (s * w₀_vec 1) ^ 3 * z₀_vec 1 =
      (276 / 625 : ℝ) * s ^ 3 := by norm_num [w₀_vec, z₀_vec]; ring
  rw [hval] at hsd_zero; nlinarith [show 0 < s ^ 4 by positivity]

end CounterexampleAndWitnesses

end

end Papers.arxiv_2108_00711
