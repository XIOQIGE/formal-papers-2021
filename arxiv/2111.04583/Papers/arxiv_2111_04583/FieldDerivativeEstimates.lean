module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.MomentBoundsAndErrata
public import Papers.arxiv_2111_04583.PoyntingAndCharacteristics
public import TauCeti.Analysis.ODE.Gronwall.Interior

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Glassey–Schaeffer Splitting and Light-Cone Bulk Estimates (Section 5.1, Part I)

This module formalizes the first part of Section 5.1 of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms:

1. Uniform $L^\infty$ bounds on $\partial_r(r E_r)$, $\partial_r E_r$, and $\partial_t E_r$
   (`deriv_r_mul_Er_le`, `deriv_Er_le`, `deriv_time_Er_le`, `mainNoColors.tex:1245-1246`).
2. The relativistic Glassey–Schaeffer operator splitting $\partial_r = (T_+ - S)/(1 - \hat{p}_r) =
   (S - T_-)/(1 + \hat{p}_r)$ (`\eqref{splittingop}`), lower bounds on $1 \mp \hat{p}_r$ on
   compact momentum balls, and smoothness and derivative bounds on the Glassey–Schaeffer momentum
   kernels $K_\pm(p) = \hat{p}_\theta / (1 \mp \hat{p}_r)$.
3. Decoupled azimuthal Maxwell characteristic representations (`IsAzimuthalMaxwellOn`,
   `charPlus_eq_charFormula_of_azimuthal`, `charMinus_eq_charFormula_of_azimuthal`) and the
   unified two-solution Glassey–Schaeffer light-cone bulk integral estimate
   (`abs_integral_glassey_force_le`, `glassey_bulk_ray_bound`), eliminating all derivatives of
   $f$ via temporal integration and momentum-space integration by parts
   (`mainNoColors.tex:1277-1304`).

## Main declarations

- `Papers.«arxiv-2111.04583».deriv_r_mul_Er_le`, `Papers.«arxiv-2111.04583».deriv_Er_le`,
  `Papers.«arxiv-2111.04583».deriv_time_Er_le`: $L^\infty$ estimates on derivatives of $E_r$.
- `Papers.«arxiv-2111.04583».one_sub_relVelR_pos`,
  `Papers.«arxiv-2111.04583».one_add_relVelR_pos`,
  `Papers.«arxiv-2111.04583».one_sub_relVelR_ge_of_norm_le`,
  `Papers.«arxiv-2111.04583».one_add_relVelR_ge_of_norm_le`,
  `Papers.«arxiv-2111.04583».glasseyKernelPlus`, `Papers.«arxiv-2111.04583».glasseyKernelMinus`,
  `Papers.«arxiv-2111.04583».exists_glassey_kernel_bound`:
  Glassey–Schaeffer velocity denominators and smooth momentum kernels.
- `Papers.«arxiv-2111.04583».IsAzimuthalMaxwellOn`,
  `Papers.«arxiv-2111.04583».abs_integral_glassey_force_le`,
  `Papers.«arxiv-2111.04583».glassey_bulk_ray_bound`:
  azimuthal Maxwell subsystem and unified two-solution Glassey–Schaeffer bulk ray bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Derivative bounds for the radial electric field $E_r$ -/

/-- Radial derivative bound for $r E_r(t, r)$:
$|\partial_r(r E_r)(t, r)| \le \pi r_2 \|f^0\|_{L^\infty}
(M_0 + 4\bar{C}(t) e^{C(t) t} / C(t))^2$. -/
theorem deriv_r_mul_Er_le {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
      Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t
    |derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r| ≤
      Real.pi * r₂ * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 := by
  intro Rp
  have hr : r₁ < r₂ := by linarith
  have hr_pos : 0 < r := hr₁.trans_le hr_mem.1
  have hρ := (chargeDensity_and_current_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀
    ht hr_mem).1
  have heq : derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = r * chargeDensity f t r := by
    calc derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r
        = r * ((1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r) := by
            field_simp [hr_pos.ne']
      _ = r * chargeDensity f t r := by
            rw [hibvp.2.1.2.2.2.1 t ht r hr_mem]
  rw [heq, abs_mul, abs_of_pos hr_pos]
  calc r * |chargeDensity f t r|
      ≤ r₂ * (Real.pi * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2) :=
        mul_le_mul hr_mem.2 hρ (abs_nonneg _) (hr₁.le.trans hr.le)
    _ = Real.pi * r₂ * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 := by ring

/-- Radial derivative bound for $E_r(t, r)$ on $[0, T] \times [r_1, r_2]$ ($0 < T$). -/
theorem deriv_Er_le {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
      Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t
    |derivWithin (Er t) (Icc r₁ r₂) r| ≤
      (1 / r₁) * (|Er t r| + Real.pi * r₂ * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2) := by
  intro Rp
  have hr : r₁ < r₂ := by linarith
  have hr_pos : 0 < r := hr₁.trans_le hr_mem.1
  have hprod : derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r =
      Er t r + r * derivWithin (Er t) (Icc r₁ r₂) r := by
    have hmul := (hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hibvp.2.1.1 ht hr_mem)
    simpa [one_mul] using hmul.derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  have hbd := deriv_r_mul_Er_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀ ht hr_mem
  dsimp only at hbd; rw [hprod] at hbd
  have hrem : r * |derivWithin (Er t) (Icc r₁ r₂) r| ≤
      |Er t r| + Real.pi * r₂ * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 := by
    have htri : |r * derivWithin (Er t) (Icc r₁ r₂) r| ≤
        |Er t r + r * derivWithin (Er t) (Icc r₁ r₂) r| + |Er t r| := by
      simpa [add_sub_cancel_left] using
        abs_sub_le (Er t r + r * derivWithin (Er t) (Icc r₁ r₂) r) 0 (Er t r)
    rw [abs_mul, abs_of_pos hr_pos] at htri; linarith
  have hr1_le := (mul_le_mul_of_nonneg_right hr_mem.1 (abs_nonneg _)).trans hrem
  calc |derivWithin (Er t) (Icc r₁ r₂) r|
      = (1 / r₁) * (r₁ * |derivWithin (Er t) (Icc r₁ r₂) r|) := by field_simp [hr₁.ne']
    _ ≤ (1 / r₁) * (|Er t r| + Real.pi * r₂ * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2) :=
        mul_le_mul_of_nonneg_left hr1_le (by positivity)

/-- Time derivative bound for $E_r(t, r)$ via radial Ampère's law
$\partial_t E_r = -j_r$ and Corollary 4.3 (`chargeDensity_and_current_le`). -/
theorem deriv_time_Er_le {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
      Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t
    |derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t| ≤
      Real.pi * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 := by
  intro Rp; rw [hibvp.2.1.2.2.2.2.1 t ht r hr_mem, abs_neg]
  have h0 := abs_coord_zero_le_norm (currentVec f t r)
  rw [currentVec_apply, vec2_zero_apply] at h0
  exact h0.trans (chargeDensity_and_current_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀
    ht hr_mem).2

/-! ### 2. Glassey–Schaeffer velocity denominators and smooth momentum kernels -/

/-- Exact identity $1 - \hat{p}_r^2 = (1 + p_\theta^2) / (1 + \|p\|^2)$ for $p \in \mathbb{R}^2$.
-/
theorem one_sub_relVelR_sq_eq (p : Vec2) :
    1 - relVelR p ^ 2 = (1 + p 1 ^ 2) / (1 + ‖p‖ ^ 2) := by
  rw [relVelR_apply]
  have hγ_pos : 0 < MeasureTheory.lorentzFactor p := MeasureTheory.lorentzFactor_pos p
  have hγ_sq : MeasureTheory.lorentzFactor p ^ 2 = 1 + ‖p‖ ^ 2 := by
    rw [MeasureTheory.lorentzFactor_def, Real.sq_sqrt (by positivity)]
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec2_eq]; ring
  rw [div_pow, one_sub_div (pow_ne_zero 2 hγ_pos.ne'), hγ_sq]
  congr 1; linarith

/-- Strict positivity $1 - \hat{p}_r > 0$ for every relativistic momentum $p \in \mathbb{R}^2$. -/
theorem one_sub_relVelR_pos (p : Vec2) : 0 < 1 - relVelR p := by
  have habs := abs_relVelR_le_one p
  refine lt_of_le_of_ne (sub_nonneg.mpr (abs_le.mp habs).2) (Ne.symm fun h0 ↦ ?_)
  have h1 : relVelR p = 1 := by linarith
  have hsq := one_sub_relVelR_sq_eq p; rw [h1, one_pow, sub_self] at hsq
  linarith [show 0 < (1 + p 1 ^ 2) / (1 + ‖p‖ ^ 2) by positivity]

/-- Strict positivity $1 + \hat{p}_r > 0$ for every relativistic momentum $p \in \mathbb{R}^2$. -/
theorem one_add_relVelR_pos (p : Vec2) : 0 < 1 + relVelR p := by
  have habs := abs_relVelR_le_one p
  refine lt_of_le_of_ne (by linarith [(abs_le.mp habs).1]) (Ne.symm fun h0 ↦ ?_)
  have h1 : relVelR p = -1 := by linarith
  have hsq := one_sub_relVelR_sq_eq p; rw [h1, neg_one_sq, sub_self] at hsq
  linarith [show 0 < (1 + p 1 ^ 2) / (1 + ‖p‖ ^ 2) by positivity]

/-- Quantitative Glassey–Schaeffer lower bound $1 - \hat{p}_r \ge \frac{1}{2(1 + \bar{M}^2)}$ on
$\|p\| \le \bar{M}$. -/
theorem one_sub_relVelR_ge_of_norm_le {Mbar : ℝ} {p : Vec2} (hp : ‖p‖ ≤ Mbar) :
    1 / (2 * (1 + Mbar ^ 2)) ≤ 1 - relVelR p := by
  have h1p_le : 1 + relVelR p ≤ 2 := by linarith [(abs_le.mp (abs_relVelR_le_one p)).2]
  have hsq_ge : 1 / (1 + Mbar ^ 2) ≤ 1 - relVelR p ^ 2 := by
    rw [one_sub_relVelR_sq_eq]
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans
      (div_le_div_of_nonneg_right (by linarith [sq_nonneg (p 1)]) (by positivity))
  have hprod : 1 / (1 + Mbar ^ 2) ≤ (1 - relVelR p) * 2 := hsq_ge.trans (by
    calc 1 - relVelR p ^ 2 = (1 - relVelR p) * (1 + relVelR p) := by ring
      _ ≤ (1 - relVelR p) * 2 := mul_le_mul_of_nonneg_left h1p_le (one_sub_relVelR_pos p).le)
  calc (1 : ℝ) / (2 * (1 + Mbar ^ 2)) = (1 / (1 + Mbar ^ 2)) / 2 := by field_simp
    _ ≤ ((1 - relVelR p) * 2) / 2 := div_le_div_of_nonneg_right hprod zero_le_two
    _ = 1 - relVelR p := by ring

/-- Quantitative Glassey–Schaeffer lower bound $1 + \hat{p}_r \ge \frac{1}{2(1 + \bar{M}^2)}$ on
$\|p\| \le \bar{M}$. -/
theorem one_add_relVelR_ge_of_norm_le {Mbar : ℝ} {p : Vec2} (hp : ‖p‖ ≤ Mbar) :
    1 / (2 * (1 + Mbar ^ 2)) ≤ 1 + relVelR p := by
  have h1m_le : 1 - relVelR p ≤ 2 := by linarith [(abs_le.mp (abs_relVelR_le_one p)).1]
  have hsq_ge : 1 / (1 + Mbar ^ 2) ≤ 1 - relVelR p ^ 2 := by
    rw [one_sub_relVelR_sq_eq]
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans
      (div_le_div_of_nonneg_right (by linarith [sq_nonneg (p 1)]) (by positivity))
  have hprod : 1 / (1 + Mbar ^ 2) ≤ (1 + relVelR p) * 2 := hsq_ge.trans (by
    calc 1 - relVelR p ^ 2 = (1 + relVelR p) * (1 - relVelR p) := by ring
      _ ≤ (1 + relVelR p) * 2 := mul_le_mul_of_nonneg_left h1m_le (one_add_relVelR_pos p).le)
  calc (1 : ℝ) / (2 * (1 + Mbar ^ 2)) = (1 / (1 + Mbar ^ 2)) / 2 := by field_simp
    _ ≤ ((1 + relVelR p) * 2) / 2 := div_le_div_of_nonneg_right hprod zero_le_two
    _ = 1 + relVelR p := by ring

/-- Outgoing Glassey–Schaeffer momentum kernel $K_+(p) = \hat{p}_\theta / (1 - \hat{p}_r)$. -/
def glasseyKernelPlus (p : Vec2) : ℝ := relVelTheta p / (1 - relVelR p)

theorem glasseyKernelPlus_def :
    glasseyKernelPlus = fun p : Vec2 ↦ relVelTheta p / (1 - relVelR p) := rfl

@[simp, grind =]
theorem glasseyKernelPlus_apply (p : Vec2) :
    glasseyKernelPlus p = relVelTheta p / (1 - relVelR p) := rfl

/-- Incoming Glassey–Schaeffer momentum kernel $K_-(p) = \hat{p}_\theta / (1 + \hat{p}_r)$. -/
def glasseyKernelMinus (p : Vec2) : ℝ := relVelTheta p / (1 + relVelR p)

theorem glasseyKernelMinus_def :
    glasseyKernelMinus = fun p : Vec2 ↦ relVelTheta p / (1 + relVelR p) := rfl

@[simp, grind =]
theorem glasseyKernelMinus_apply (p : Vec2) :
    glasseyKernelMinus p = relVelTheta p / (1 + relVelR p) := rfl

/-- Smoothness of $K_+$ on `Vec2`. -/
theorem contDiff_glasseyKernelPlus : ContDiff ℝ ∞ glasseyKernelPlus :=
  contDiff_relVelTheta.div (contDiff_const.sub contDiff_relVelR)
    fun p ↦ (one_sub_relVelR_pos p).ne'

/-- Smoothness of $K_-$ on `Vec2`. -/
theorem contDiff_glasseyKernelMinus : ContDiff ℝ ∞ glasseyKernelMinus :=
  contDiff_relVelTheta.div (contDiff_const.add contDiff_relVelR)
    fun p ↦ (one_add_relVelR_pos p).ne'

/-! ### 3. Decoupled Glassey–Schaeffer derivative estimates and Lemma 5.1 -/

/-- Classical $C^1$ solution predicate for the azimuthal Maxwell subsystem
$\partial_t E_\theta = -\partial_r B - j_\theta$,
$\partial_t B = -\frac{1}{r}\partial_r(r E_\theta)$ on $[0, T] \times [r_1, r_2]$. -/
def IsAzimuthalMaxwellOn (r₁ r₂ T : ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Eθ B : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
      -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - angularCurrent f t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
      -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)

theorem isAzimuthalMaxwellOn_def (r₁ r₂ T : ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Eθ B : ℝ → ℝ → ℝ) :
    IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B =
      (ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
            -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - angularCurrent f t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
            -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)) := rfl

theorem isAzimuthalMaxwellOn_iff {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Eθ B : ℝ → ℝ → ℝ} :
    IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B ↔
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
          -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - angularCurrent f t r) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
          -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r) := Iff.rfl

/-- Every full Maxwell solution satisfies `IsAzimuthalMaxwellOn`. -/
theorem isAzimuthalMaxwellOn_of_maxwell {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B := by
  rw [isMaxwellSolutionOn_def] at hmax
  rw [isAzimuthalMaxwellOn_def]
  exact ⟨hmax.2.1, hmax.2.2.1, hmax.2.2.2.2.2.1, hmax.2.2.2.2.2.2⟩

/-- Pointwise difference of two azimuthal Maxwell solutions solves `IsAzimuthalMaxwellOn` for
the difference distribution `f₁ - f₂` (assuming uniform compact momentum support for integrability
of `angularCurrent`). -/
theorem isAzimuthalMaxwellOn_sub {r₁ r₂ T Rp : ℝ} (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp)
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Eθ₁ B₁ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₁ z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hf₂ : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₂ z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hm₁ : IsAzimuthalMaxwellOn r₁ r₂ T f₁ Eθ₁ B₁)
    (hm₂ : IsAzimuthalMaxwellOn r₁ r₂ T f₂ Eθ₂ B₂) :
    IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p)
      (fun t r ↦ Eθ₁ t r - Eθ₂ t r) (fun t r ↦ B₁ t r - B₂ t r) := by
  rw [isAzimuthalMaxwellOn_def] at hm₁ hm₂ ⊢
  refine ⟨hm₁.1.sub hm₂.1, hm₁.2.1.sub hm₂.2.1, fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_⟩
  · have hd_t : derivWithin (fun τ ↦ Eθ₁ τ r - Eθ₂ τ r) (Icc 0 T) t =
        derivWithin (fun τ ↦ Eθ₁ τ r) (Icc 0 T) t - derivWithin (fun τ ↦ Eθ₂ τ r) (Icc 0 T) t :=
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hm₁.1 ht hr_m).sub
        (hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hm₂.1 ht hr_m)).derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have hd_r : derivWithin (fun s ↦ B₁ t s - B₂ t s) (Icc r₁ r₂) r =
        derivWithin (fun s ↦ B₁ t s) (Icc r₁ r₂) r - derivWithin (fun s ↦ B₂ t s) (Icc r₁ r₂) r :=
      ((hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hm₁.2.1 ht hr_m).sub
        (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hm₂.2.1 ht hr_m)).derivWithin
        (uniqueDiffOn_Icc hr r hr_m)
    have hj_sub : angularCurrent (fun t r p ↦ f₁ t r p - f₂ t r p) t r =
        angularCurrent f₁ t r - angularCurrent f₂ t r := by
      have hint₁ : Integrable (fun p : Vec2 ↦ relVelTheta p * f₁ t r p) volume :=
        integrable_vec2_of_norm_gt (contDiff_relVelTheta.continuous.fun_mul
          (continuousOn_univ.mp (hf₁.comp (continuousOn_const.prodMk
            (continuousOn_const.prodMk continuousOn_id)) fun p _ ↦ ⟨ht, hr_m, mem_univ p⟩)))
          hRp fun p hp ↦ by rw [hsupp₁ t ht r hr_m p hp, mul_zero]
      have hint₂ : Integrable (fun p : Vec2 ↦ relVelTheta p * f₂ t r p) volume :=
        integrable_vec2_of_norm_gt (contDiff_relVelTheta.continuous.fun_mul
          (continuousOn_univ.mp (hf₂.comp (continuousOn_const.prodMk
            (continuousOn_const.prodMk continuousOn_id)) fun p _ ↦ ⟨ht, hr_m, mem_univ p⟩)))
          hRp fun p hp ↦ by rw [hsupp₂ t ht r hr_m p hp, mul_zero]
      rw [angularCurrent_apply, angularCurrent_apply, angularCurrent_apply]
      have hcongr : (fun p : Vec2 ↦ relVelTheta p * (f₁ t r p - f₂ t r p)) =
          fun p : Vec2 ↦ relVelTheta p * f₁ t r p - relVelTheta p * f₂ t r p :=
        funext fun p ↦ mul_sub _ _ _
      rw [hcongr, MeasureTheory.integral_sub hint₁ hint₂]
    rw [hd_t, hd_r, hj_sub, hm₁.2.2.1 t ht r hr_m, hm₂.2.2.1 t ht r hr_m]; ring
  · have hd_t : derivWithin (fun τ ↦ B₁ τ r - B₂ τ r) (Icc 0 T) t =
        derivWithin (fun τ ↦ B₁ τ r) (Icc 0 T) t - derivWithin (fun τ ↦ B₂ τ r) (Icc 0 T) t :=
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hm₁.2.1 ht hr_m).sub
        (hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hm₂.2.1 ht hr_m)).derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have hrE₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ₁ t r) q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm₁.1
    have hrE₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ₂ t r) q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm₂.1
    have hd_r : derivWithin (fun s ↦ s * (Eθ₁ t s - Eθ₂ t s)) (Icc r₁ r₂) r =
        derivWithin (fun s ↦ s * Eθ₁ t s) (Icc r₁ r₂) r -
          derivWithin (fun s ↦ s * Eθ₂ t s) (Icc r₁ r₂) r :=
      (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ₁ t r)
          hT hr hrE₁ ht hr_m).sub
        (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ₂ t r)
          hT hr hrE₂ ht hr_m)).congr (f₁ := fun s ↦ s * (Eθ₁ t s - Eθ₂ t s))
        (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
        (by dsimp only [Pi.sub_apply]; ring)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    rw [hd_t, hd_r, hm₁.2.2.2 t ht r hr_m, hm₂.2.2.2 t ht r hr_m]; ring

private theorem maxwell_azimuthal_sums {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) {t r : ℝ}
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    derivWithin (fun τ ↦ r * Eθ τ r) (Icc 0 T) t +
      derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r = B t r - r * angularCurrent f t r ∧
    derivWithin (fun τ ↦ r * B τ r) (Icc 0 T) t +
      derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r = 0 := by
  rw [isAzimuthalMaxwellOn_def] at hm
  obtain ⟨hEθ_c1, hB_c1, hamp_θ, hfar⟩ := hm
  have hr_ne : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  refine ⟨?_, ?_⟩
  · have hdt := ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hEθ_c1 ht hr_mem).const_mul
      r).derivWithin (uniqueDiffOn_Icc hT t ht)
    have hdr := ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 ht hr_mem)).derivWithin
      (uniqueDiffOn_Icc hr r hr_mem)
    change derivWithin (fun y ↦ r * Eθ y r) (Icc 0 T) t +
      derivWithin (fun i ↦ id i * B t i) (Icc r₁ r₂) r = _
    rw [hdt, hdr, hamp_θ t ht r hr_mem]; dsimp only [id_eq]; ring
  · have hdt := ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hB_c1 ht hr_mem).const_mul
      r).derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [hdt, hfar t ht r hr_mem]; field_simp [hr_ne]; ring

/-- Outgoing 1D transport equation $\partial_t P_+ + \partial_r P_+ = B - r j_\theta$ for an
azimuthal Maxwell solution. -/
theorem charPlus_transport_eq_of_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ charPlus Eθ B τ r) (Icc 0 T) t +
        derivWithin (fun s ↦ charPlus Eθ B t s) (Icc r₁ r₂) r =
      B t r - r * angularCurrent f t r := by
  intro t ht r hr_mem
  obtain ⟨h1, h2⟩ := maxwell_azimuthal_sums hr₁ hr hT hm ht hr_mem
  rw [isAzimuthalMaxwellOn_def] at hm
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm.1
  have hrB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * B t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm.2.1
  have hdt := (((hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).add
    (hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun τ ↦ r * Eθ τ r + r * B τ r)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdr := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).add
    (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun s ↦ s * Eθ t s + s * B t s)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  change derivWithin (fun τ ↦ r * Eθ τ r + r * B τ r) (Icc 0 T) t +
      derivWithin (fun s ↦ s * Eθ t s + s * B t s) (Icc r₁ r₂) r = _
  rw [hdt, hdr]; linarith

/-- Incoming 1D transport equation $\partial_t P_- - \partial_r P_- = B - r j_\theta$ for an
azimuthal Maxwell solution. -/
theorem charMinus_transport_eq_of_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ charMinus Eθ B τ r) (Icc 0 T) t -
        derivWithin (fun s ↦ charMinus Eθ B t s) (Icc r₁ r₂) r =
      B t r - r * angularCurrent f t r := by
  intro t ht r hr_mem
  obtain ⟨h1, h2⟩ := maxwell_azimuthal_sums hr₁ hr hT hm ht hr_mem
  rw [isAzimuthalMaxwellOn_def] at hm
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm.1
  have hrB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * B t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hm.2.1
  have hdt := (((hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).sub
    (hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun τ ↦ r * Eθ τ r - r * B τ r)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdr := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).sub
    (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun s ↦ s * Eθ t s - s * B t s)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  change derivWithin (fun τ ↦ r * Eθ τ r - r * B τ r) (Icc 0 T) t -
      derivWithin (fun s ↦ s * Eθ t s - s * B t s) (Icc r₁ r₂) r = _
  rw [hdt, hdr]; linarith

private theorem continuousOn_source_of_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2 - q.2 * angularCurrent f q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  rw [isAzimuthalMaxwellOn_def] at hm
  obtain ⟨hEθ_c1, hB_c1, hamp_θ, _⟩ := hm
  have hjθ : ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) := by
    refine ((continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1).neg.sub
      (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1)).congr ?_
    rintro ⟨t, r⟩ ⟨ht, hr_m⟩
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hamp_θ t ht r hr_m]
  exact hB_c1.continuousOn.sub (continuousOn_snd.fun_mul hjθ)

/-- Characteristic integral representation of $P_+(t, r)$ for an azimuthal Maxwell solution. -/
theorem charPlus_eq_charFormula_of_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      charPlus Eθ B t r =
        charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r) +
          ∫ τ in charHitTimeLeft r₁ t r..t,
            (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ)) := by
  have htr := charPlus_transport_eq_of_azimuthal hr₁ hr hT hm
  have hsrc_cont := continuousOn_source_of_azimuthal hr hT hm
  rw [isAzimuthalMaxwellOn_def] at hm
  have hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm.1).add (contDiffOn_snd.mul hm.2.1)
  intro t ht r hr_mem
  set t₁ : ℝ := charHitTimeLeft r₁ t r
  have ht₁_mem : t₁ ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have hcurve : MapsTo (fun τ ↦ (τ, r - t + τ)) (Icc t₁ t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_left_mem_Icc hr_mem hτ⟩
  have hd : ∀ τ ∈ Icc t₁ t,
      HasDerivWithinAt (fun σ ↦ charPlus Eθ B σ (r - t + σ))
        (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ)) (Icc t₁ t) τ :=
    fun τ hτ ↦ (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1 hcurve hτ
      (hasDerivWithinAt_id τ (Icc t₁ t))
      ((hasDerivWithinAt_id τ (Icc t₁ t)).const_add (r - t))).congr_deriv
      (by linarith [htr τ (hcurve hτ).1 (r - t + τ) (hcurve hτ).2])
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht₁_mem.2 hd
    (hsrc_cont.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)) hcurve)
  have htop : r - t + t = r := by ring
  rw [htop] at hftc; linarith

/-- Characteristic integral representation of $P_-(t, r)$ for an azimuthal Maxwell solution. -/
theorem charMinus_eq_charFormula_of_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      charMinus Eθ B t r =
        charMinus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r) +
          ∫ τ in charHitTimeRight r₂ t r..t,
            (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) := by
  have htr := charMinus_transport_eq_of_azimuthal hr₁ hr hT hm
  have hsrc_cont := continuousOn_source_of_azimuthal hr hT hm
  rw [isAzimuthalMaxwellOn_def] at hm
  have hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm.1).sub (contDiffOn_snd.mul hm.2.1)
  intro t ht r hr_mem
  set t₂ : ℝ := charHitTimeRight r₂ t r
  have ht₂_mem : t₂ ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hcurve : MapsTo (fun τ ↦ (τ, r + t - τ)) (Icc t₂ t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_right_mem_Icc hr_mem hτ⟩
  have hd : ∀ τ ∈ Icc t₂ t,
      HasDerivWithinAt (fun σ ↦ charMinus Eθ B σ (r + t - σ))
        (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) (Icc t₂ t) τ := by
    intro τ hτ
    have hγ₂ : HasDerivWithinAt (fun σ ↦ r + t - σ) (-1) (Icc t₂ t) τ :=
      ((hasDerivWithinAt_const τ (Icc t₂ t) (r + t)).sub
        (hasDerivWithinAt_id τ (Icc t₂ t))).congr_deriv (by ring)
    exact (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1 hcurve hτ
      (hasDerivWithinAt_id τ (Icc t₂ t)) hγ₂).congr_deriv
      (by linarith [htr τ (hcurve hτ).1 (r + t - τ) (hcurve hτ).2])
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht₂_mem.2 hd
    (hsrc_cont.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) hcurve)
  have htop : r + t - t = r := by ring
  rw [htop] at hftc; linarith

/-! ### 3B. Smooth Glassey–Schaeffer momentum kernels and velocity-splitting transport bounds -/

private lemma contDiff_one_of_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ 1 Φ :=
  hΦ.of_le (by simp)

private lemma exists_bound_fderiv_closedBall {Φ : Vec2 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (v : Vec2) (Rp : ℝ) :
    ∃ C : ℝ, ∀ p ∈ Metric.closedBall (0 : Vec2) Rp, |fderiv ℝ Φ p v| ≤ C := by
  have hcont : Continuous (fun p : Vec2 ↦ fderiv ℝ Φ p v) :=
    ((contDiff_one_of_top hΦ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simpa [Real.norm_eq_abs] using
    (isCompact_closedBall (0 : Vec2) Rp).exists_bound_of_continuousOn hcont.continuousOn

/-- Uniform kernel and $p$-derivative bound on $\overline{B}(0, R_p) \subset \mathbb{R}^2$ for
$K_\pm(p)$, $\hat{p}_\theta - K_\pm(p)$, and $\nabla_p(K_\pm(p) \psi_i(p))$ across the five
momentum basis coefficients $\psi_1(p) = 1$, $\psi_2(p) = \hat{p}_\theta$,
$\psi_3(p) = -\hat{p}_r$, $\psi_4(p) = p^0 \hat{p}_\theta^2$, and
$\psi_5(p) = -p^0 \hat{p}_r \hat{p}_\theta$. -/
theorem exists_glassey_kernel_bound (Rp : ℝ) :
    ∃ C_ker : ℝ, 0 ≤ C_ker ∧
      ∀ p : Vec2, ‖p‖ ≤ Rp →
        |glasseyKernelPlus p| ≤ C_ker ∧
        |glasseyKernelMinus p| ≤ C_ker ∧
        |relVelTheta p - glasseyKernelPlus p| ≤ C_ker ∧
        |relVelTheta p - glasseyKernelMinus p| ≤ C_ker ∧
        (∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
          |fderiv ℝ glasseyKernelPlus p v| ≤ C_ker ∧
          |fderiv ℝ glasseyKernelMinus p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q * relVelTheta q) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q * relVelTheta q) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q * (-relVelR q)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q * (-relVelR q)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
            (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
            (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
            (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
            (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker) := by
  have hψ4 : ContDiff ℝ ∞ (fun q : Vec2 ↦ MeasureTheory.lorentzFactor q * relVelTheta q ^ 2) :=
    contDiff_lorentzFactor_vec2.mul (contDiff_relVelTheta.pow 2)
  have hψ5 : ContDiff ℝ ∞
      (fun q : Vec2 ↦ -(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q)) :=
    ((contDiff_lorentzFactor_vec2.mul contDiff_relVelR).mul contDiff_relVelTheta).neg
  have hb0 := isCompact_closedBall (x := (0 : Vec2)) (r := Rp)
  obtain ⟨c1, hc1⟩ := hb0.exists_bound_of_continuousOn
    contDiff_glasseyKernelPlus.continuous.continuousOn
  obtain ⟨c2, hc2⟩ := hb0.exists_bound_of_continuousOn
    contDiff_glasseyKernelMinus.continuous.continuousOn
  obtain ⟨c3, hc3⟩ := hb0.exists_bound_of_continuousOn
    (contDiff_relVelTheta.continuous.sub contDiff_glasseyKernelPlus.continuous).continuousOn
  obtain ⟨c4, hc4⟩ := hb0.exists_bound_of_continuousOn
    (contDiff_relVelTheta.continuous.sub contDiff_glasseyKernelMinus.continuous).continuousOn
  let e0 : Vec2 := vec2 1 0; let e1v : Vec2 := vec2 0 1
  obtain ⟨d1, hd1⟩ := exists_bound_fderiv_closedBall contDiff_glasseyKernelPlus e0 Rp
  obtain ⟨d2, hd2⟩ := exists_bound_fderiv_closedBall contDiff_glasseyKernelPlus e1v Rp
  obtain ⟨d3, hd3⟩ := exists_bound_fderiv_closedBall contDiff_glasseyKernelMinus e0 Rp
  obtain ⟨d4, hd4⟩ := exists_bound_fderiv_closedBall contDiff_glasseyKernelMinus e1v Rp
  have hKp_θ := contDiff_glasseyKernelPlus.mul contDiff_relVelTheta
  have hKm_θ := contDiff_glasseyKernelMinus.mul contDiff_relVelTheta
  have hKp_r := contDiff_glasseyKernelPlus.mul contDiff_relVelR.neg
  have hKm_r := contDiff_glasseyKernelMinus.mul contDiff_relVelR.neg
  obtain ⟨e1, he1⟩ := exists_bound_fderiv_closedBall hKp_θ e0 Rp
  obtain ⟨e2, he2⟩ := exists_bound_fderiv_closedBall hKp_θ e1v Rp
  obtain ⟨e3, he3⟩ := exists_bound_fderiv_closedBall hKm_θ e0 Rp
  obtain ⟨e4, he4⟩ := exists_bound_fderiv_closedBall hKm_θ e1v Rp
  obtain ⟨f1, hf1⟩ := exists_bound_fderiv_closedBall hKp_r e0 Rp
  obtain ⟨f2, hf2⟩ := exists_bound_fderiv_closedBall hKp_r e1v Rp
  obtain ⟨f3, hf3⟩ := exists_bound_fderiv_closedBall hKm_r e0 Rp
  obtain ⟨f4, hf4⟩ := exists_bound_fderiv_closedBall hKm_r e1v Rp
  obtain ⟨g1, hg1⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelPlus.mul hψ4) e0 Rp
  obtain ⟨g2, hg2⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelPlus.mul hψ4) e1v Rp
  obtain ⟨g3, hg3⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelMinus.mul hψ4) e0 Rp
  obtain ⟨g4, hg4⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelMinus.mul hψ4) e1v Rp
  obtain ⟨h1, hh1⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelPlus.mul hψ5) e0 Rp
  obtain ⟨h2, hh2⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelPlus.mul hψ5) e1v Rp
  obtain ⟨h3, hh3⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelMinus.mul hψ5) e0 Rp
  obtain ⟨h4, hh4⟩ := exists_bound_fderiv_closedBall (contDiff_glasseyKernelMinus.mul hψ5) e1v Rp
  set C0 : ℝ := max (max c1 c2) (max c3 c4); set D0 : ℝ := max (max d1 d2) (max d3 d4)
  set E0 : ℝ := max (max e1 e2) (max e3 e4); set F0 : ℝ := max (max f1 f2) (max f3 f4)
  set G0 : ℝ := max (max g1 g2) (max g3 g4); set H0 : ℝ := max (max h1 h2) (max h3 h4)
  set M_all : ℝ := max 0 (max (max C0 D0) (max (max E0 F0) (max G0 H0)))
  have quad : ∀ {a b c d M : ℝ}, max (max a b) (max c d) ≤ M →
      a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M := fun h ↦
    ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h),
      (le_max_right _ _).trans ((le_max_left _ _).trans h),
      (le_max_left _ _).trans ((le_max_right _ _).trans h),
      (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩
  obtain ⟨hc1', hc2', hc3', hc4'⟩ := quad ((le_max_left C0 D0).trans
    ((le_max_left _ _).trans (le_max_right 0 _)))
  obtain ⟨hd1', hd2', hd3', hd4'⟩ := quad ((le_max_right C0 D0).trans
    ((le_max_left _ _).trans (le_max_right 0 _)))
  obtain ⟨he1', he2', he3', he4'⟩ := quad ((le_max_left E0 F0).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right 0 _))))
  obtain ⟨hf1', hf2', hf3', hf4'⟩ := quad ((le_max_right E0 F0).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right 0 _))))
  obtain ⟨hg1', hg2', hg3', hg4'⟩ := quad ((le_max_left G0 H0).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 0 _))))
  obtain ⟨hh1', hh2', hh3', hh4'⟩ := quad ((le_max_right G0 H0).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 0 _))))
  refine ⟨M_all, le_max_left 0 _, fun p hp ↦ ?_⟩
  have hmem : p ∈ Metric.closedBall (0 : Vec2) Rp := by simpa [Metric.mem_closedBall] using hp
  simp only [Real.norm_eq_abs] at hc1 hc2 hc3 hc4
  refine ⟨(hc1 p hmem).trans hc1', (hc2 p hmem).trans hc2',
    (hc3 p hmem).trans hc3', (hc4 p hmem).trans hc4', fun v hv ↦ ?_⟩
  rcases hv with rfl | hv1
  · exact ⟨(hd1 p hmem).trans hd1', (hd3 p hmem).trans hd3', (he1 p hmem).trans he1',
      (he3 p hmem).trans he3', (hf1 p hmem).trans hf1', (hf3 p hmem).trans hf3',
      (hg1 p hmem).trans hg1', (hg3 p hmem).trans hg3', (hh1 p hmem).trans hh1',
      (hh3 p hmem).trans hh3'⟩
  · simp only [mem_singleton_iff] at hv1; subst hv1
    exact ⟨(hd2 p hmem).trans hd2', (hd4 p hmem).trans hd4', (he2 p hmem).trans he2',
      (he4 p hmem).trans he4', (hf2 p hmem).trans hf2', (hf4 p hmem).trans hf4',
      (hg2 p hmem).trans hg2', (hg4 p hmem).trans hg4', (hh2 p hmem).trans hh2',
      (hh4 p hmem).trans hh4'⟩

private lemma abs_integral_vec2_le_of_norm_gt {G : Vec2 → ℝ} {Rp B : ℝ}
    (hG : Continuous G) (hRp : 0 ≤ Rp) (hB : 0 ≤ B)
    (hsupp : ∀ p : Vec2, Rp < ‖p‖ → G p = 0)
    (hbd : ∀ p : Vec2, ‖p‖ ≤ Rp → |G p| ≤ B) :
    |∫ p : Vec2, G p| ≤ (2 * (Rp + 1)) ^ 2 * B := by
  rw [integral_vec2_eq_iterated_intervalIntegral_of_norm_gt hG hRp hsupp]
  set R : ℝ := Rp + 1
  have hR_le : -R ≤ R := by dsimp only [R]; linarith
  have hall : ∀ p : Vec2, |G p| ≤ B := fun p ↦ by
    rcases le_or_gt ‖p‖ Rp with hp | hp
    · exact hbd p hp
    · rw [hsupp p hp, abs_zero]; exact hB
  have hinner : ∀ x : ℝ, |∫ y in (-R)..R, G (vec2 x y)| ≤ (2 * R) * B := fun x ↦ by
    calc |∫ y in (-R)..R, G (vec2 x y)|
        = ‖∫ y in (-R)..R, G (vec2 x y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ B * |R - -R| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun y _ ↦ by simpa [Real.norm_eq_abs] using hall (vec2 x y)
      _ = (2 * R) * B := by rw [abs_of_nonneg (by linarith)]; ring
  calc |∫ x in (-R)..R, ∫ y in (-R)..R, G (vec2 x y)|
      = ‖∫ x in (-R)..R, ∫ y in (-R)..R, G (vec2 x y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ((2 * R) * B) * |R - -R| := intervalIntegral.norm_integral_le_of_norm_le_const
          fun x _ ↦ by simpa [Real.norm_eq_abs] using hinner x
    _ = (2 * R) ^ 2 * B := by rw [abs_of_nonneg (by linarith)]; ring

/-- Momentum-space integration-by-parts estimate for the relativistic Glassey–Schaeffer force
remainder on $\overline{B}(0, R_p)$, bounding the two-solution difference purely by $C^0$
norms of $(f_i, E_i, B_i)$. -/
theorem abs_integral_glassey_force_le {r₁ r Rp C_ker Mf ME_in MB_in df dE_in dB_in : ℝ}
    (hr₁ : 0 < r₁) (hr1_le : r₁ ≤ r) (hRp : 0 ≤ Rp) (hC : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in)
    {K : Vec2 → ℝ} (hK : ContDiff ℝ ∞ K)
    (hK_bd : ∀ p : Vec2, ‖p‖ ≤ Rp → ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
      |fderiv ℝ K p v| ≤ C_ker ∧
      |fderiv ℝ (fun q ↦ K q * relVelTheta q) p v| ≤ C_ker ∧
      |fderiv ℝ (fun q ↦ K q * (-relVelR q)) p v| ≤ C_ker ∧
      |fderiv ℝ (fun q ↦ K q * (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
      |fderiv ℝ (fun q ↦ K q *
        (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Er₁ Eθ₁ Bbar₁ Er₂ Eθ₂ Bbar₂ : ℝ}
    (hEr₂ : |Er₂| ≤ ME_in) (hEθ₂ : |Eθ₂| ≤ ME_in) (hB₂ : |Bbar₂| ≤ MB_in)
    (hdEr : |Er₁ - Er₂| ≤ dE_in) (hdEθ : |Eθ₁ - Eθ₂| ≤ dE_in) (hdBbar : |Bbar₁ - Bbar₂| ≤ dB_in)
    {g₁ g₂ : Vec2 → ℝ} (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂)
    (hsupp₁ : ∀ p : Vec2, Rp < ‖p‖ → g₁ p = 0)
    (hsupp₂ : ∀ p : Vec2, Rp < ‖p‖ → g₂ p = 0)
    (hg₁_bd : ∀ p : Vec2, |g₁ p| ≤ Mf)
    (hdg_bd : ∀ p : Vec2, |g₁ p - g₂ p| ≤ df) :
    |∫ p : Vec2, K p *
      (-(radialForce Er₁ Bbar₁ r p * fderiv ℝ g₁ p (vec2 1 0) +
          angularForce Eθ₁ Bbar₁ r p * fderiv ℝ g₁ p (vec2 0 1)) +
        (radialForce Er₂ Bbar₂ r p * fderiv ℝ g₂ p (vec2 1 0) +
          angularForce Eθ₂ Bbar₂ r p * fderiv ℝ g₂ p (vec2 0 1)))| ≤
      (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
        (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df)) := by
  have hr_pos : 0 < r := hr₁.trans_le hr1_le
  have hinv_r : 0 ≤ 1 / r := by positivity
  have hinv_le : 1 / r ≤ 1 / r₁ := one_div_le_one_div_of_le hr₁ hr1_le
  let ψ1 : Vec2 → ℝ := fun _ ↦ 1; let ψ2 : Vec2 → ℝ := relVelTheta
  let ψ3 : Vec2 → ℝ := fun q ↦ -relVelR q
  let ψ4 : Vec2 → ℝ := fun q ↦ MeasureTheory.lorentzFactor q * relVelTheta q ^ 2
  let ψ5 : Vec2 → ℝ := fun q ↦ -(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q)
  have hψ1_cd : ContDiff ℝ ∞ ψ1 := contDiff_const
  have hψ2_cd : ContDiff ℝ ∞ ψ2 := contDiff_relVelTheta
  have hψ3_cd : ContDiff ℝ ∞ ψ3 := contDiff_relVelR.neg
  have hψ4_cd : ContDiff ℝ ∞ ψ4 := contDiff_lorentzFactor_vec2.mul (contDiff_relVelTheta.pow 2)
  have hψ5_cd : ContDiff ℝ ∞ ψ5 :=
    ((contDiff_lorentzFactor_vec2.mul contDiff_relVelR).mul contDiff_relVelTheta).neg
  have hFr : ∀ (Er Bbar : ℝ) (p : Vec2),
      radialForce Er Bbar r p = Er * ψ1 p + Bbar * ψ2 p + (1 / r) * ψ4 p := fun Er Bbar p ↦ by
    rw [radialForce_apply]; dsimp [ψ1, ψ2, ψ4]; ring
  have hFθ : ∀ (Eθ Bbar : ℝ) (p : Vec2),
      angularForce Eθ Bbar r p = Eθ * ψ1 p + Bbar * ψ3 p + (1 / r) * ψ5 p := fun Eθ Bbar p ↦ by
    rw [angularForce_apply]; dsimp [ψ1, ψ3, ψ5]; ring
  have hfd_cont : ∀ {φ : Vec2 → ℝ}, ContDiff ℝ ∞ φ → ∀ w : Vec2,
      Continuous (fun p : Vec2 ↦ fderiv ℝ (fun q ↦ K q * φ q) p w) := fun hφ w ↦
    ((contDiff_one_of_top (hK.mul hφ)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hibp : ∀ (c1 c2 c3 : ℝ) {φ1 φ2 φ3 g : Vec2 → ℝ},
      ContDiff ℝ ∞ φ1 → ContDiff ℝ ∞ φ2 → ContDiff ℝ ∞ φ3 →
      ContDiff ℝ 1 g → (∀ p : Vec2, Rp < ‖p‖ → g p = 0) →
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
      (∫ p : Vec2, (K p * (c1 * φ1 p + c2 * φ2 p + c3 * φ3 p)) * fderiv ℝ g p v) =
        ∫ p : Vec2, (-(c1 * fderiv ℝ (fun q ↦ K q * φ1 q) p v +
          c2 * fderiv ℝ (fun q ↦ K q * φ2 q) p v +
          c3 * fderiv ℝ (fun q ↦ K q * φ3 q) p v)) * g p := by
    intro c1 c2 c3 φ1 φ2 φ3 g hφ1 hφ2 hφ3 hg_cd hgsupp v hv
    let Φ : Vec2 → ℝ := fun q ↦ K q * (c1 * φ1 q + c2 * φ2 q + c3 * φ3 q)
    have hΦ_cd : ContDiff ℝ ∞ Φ := hK.mul (((contDiff_const.mul hφ1).add
      (contDiff_const.mul hφ2)).add (contDiff_const.mul hφ3))
    have hΦ_diff : Differentiable ℝ Φ := (contDiff_one_of_top hΦ_cd).differentiable one_ne_zero
    have hΦ_cont : Continuous (fun p ↦ fderiv ℝ Φ p v) :=
      ((contDiff_one_of_top hΦ_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
    have hg_cont : Continuous (fun p ↦ fderiv ℝ g p v) :=
      (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hlin : ∀ p : Vec2, fderiv ℝ Φ p v = c1 * fderiv ℝ (fun q ↦ K q * φ1 q) p v +
        c2 * fderiv ℝ (fun q ↦ K q * φ2 q) p v +
        c3 * fderiv ℝ (fun q ↦ K q * φ3 q) p v := fun p ↦ by
      have h1 := (contDiff_one_of_top (hK.mul hφ1)).differentiable one_ne_zero p
      have h2 := (contDiff_one_of_top (hK.mul hφ2)).differentiable one_ne_zero p
      have h3 := (contDiff_one_of_top (hK.mul hφ3)).differentiable one_ne_zero p
      have hfd : HasFDerivAt Φ (c1 • fderiv ℝ (fun q ↦ K q * φ1 q) p +
          c2 • fderiv ℝ (fun q ↦ K q * φ2 q) p + c3 • fderiv ℝ (fun q ↦ K q * φ3 q) p) p :=
        (((h1.hasFDerivAt.const_mul c1).add (h2.hasFDerivAt.const_mul c2)).add
          (h3.hasFDerivAt.const_mul c3)).congr_of_eventuallyEq
          (Eventually.of_forall fun q ↦ by dsimp [Φ, Pi.add_apply]; ring)
      rw [hfd.fderiv]; simp
    have hstep : (-∫ p : Vec2, fderiv ℝ Φ p v * g p) =
        ∫ p : Vec2, (-(c1 * fderiv ℝ (fun q ↦ K q * φ1 q) p v +
          c2 * fderiv ℝ (fun q ↦ K q * φ2 q) p v +
          c3 * fderiv ℝ (fun q ↦ K q * φ3 q) p v)) * g p := by
      have heq_fn : (fun p : Vec2 ↦ -(fderiv ℝ Φ p v * g p)) =
          fun p : Vec2 ↦ (-(c1 * fderiv ℝ (fun q ↦ K q * φ1 q) p v +
            c2 * fderiv ℝ (fun q ↦ K q * φ2 q) p v +
            c3 * fderiv ℝ (fun q ↦ K q * φ3 q) p v)) * g p :=
        funext fun p ↦ by rw [hlin p]; ring
      rw [← MeasureTheory.integral_neg, heq_fn]
    rcases hv with rfl | hv1
    · rw [integral_vec2_mul_fderiv_coord_zero hΦ_diff hΦ_cont hg_diff hg_cont hRp hgsupp, hstep]
    · simp only [mem_singleton_iff] at hv1; subst hv1
      rw [integral_vec2_mul_fderiv_coord_one hΦ_diff hΦ_cont hg_diff hg_cont hRp hgsupp, hstep]
  let v0 : Vec2 := vec2 1 0; let v1 : Vec2 := vec2 0 1
  have hv0 : v0 ∈ ({vec2 1 0, vec2 0 1} : Set Vec2) := by simp [v0]
  have hv1 : v1 ∈ ({vec2 1 0, vec2 0 1} : Set Vec2) := by simp [v1]
  have hcont_term : ∀ (Er Eθ Bbar : ℝ) {g : Vec2 → ℝ}, ContDiff ℝ 1 g →
      (∀ p : Vec2, Rp < ‖p‖ → g p = 0) →
      Integrable (fun p ↦ (K p * radialForce Er Bbar r p) * fderiv ℝ g p v0) volume ∧
      Integrable (fun p ↦ (K p * angularForce Eθ Bbar r p) * fderiv ℝ g p v1) volume := by
    intro Er Eθ Bbar g hg_cd hgsupp
    have hf0 : Continuous (fun p ↦ fderiv ℝ g p v0) :=
      (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hf1 : Continuous (fun p ↦ fderiv ℝ g p v1) :=
      (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp_fderiv : ∀ p : Vec2, Rp + 1 < ‖p‖ → ∀ w : Vec2, fderiv ℝ g p w = 0 := by
      intro p hp w
      have hev : g =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          ((by linarith : Rp < Rp + 1).trans hp)] with q hq
        exact hgsupp q hq
      rw [((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv, zero_apply]
    have hFr_cont : Continuous (fun p ↦ radialForce Er Bbar r p) := by simp_rw [hFr]; fun_prop
    have hFθ_cont : Continuous (fun p ↦ angularForce Eθ Bbar r p) := by simp_rw [hFθ]; fun_prop
    exact ⟨integrable_vec2_of_norm_gt (Rp := Rp + 1)
        ((hK.continuous.fun_mul hFr_cont).fun_mul hf0)
        (by positivity) (fun p hp ↦ by rw [hsupp_fderiv p hp v0, mul_zero]),
      integrable_vec2_of_norm_gt (Rp := Rp + 1) ((hK.continuous.fun_mul hFθ_cont).fun_mul hf1)
        (by positivity) (fun p hp ↦ by rw [hsupp_fderiv p hp v1, mul_zero])⟩
  obtain ⟨hi10, hi11⟩ := hcont_term Er₁ Eθ₁ Bbar₁ hg₁ hsupp₁
  obtain ⟨hi20, hi21⟩ := hcont_term Er₂ Eθ₂ Bbar₂ hg₂ hsupp₂
  let A_r : ℝ → ℝ → Vec2 → ℝ := fun Er Bbar p ↦
    Er * fderiv ℝ (fun q ↦ K q * ψ1 q) p v0 +
    Bbar * fderiv ℝ (fun q ↦ K q * ψ2 q) p v0 +
    (1 / r) * fderiv ℝ (fun q ↦ K q * ψ4 q) p v0
  let A_θ : ℝ → ℝ → Vec2 → ℝ := fun Eθ Bbar p ↦
    Eθ * fderiv ℝ (fun q ↦ K q * ψ1 q) p v1 +
    Bbar * fderiv ℝ (fun q ↦ K q * ψ3 q) p v1 +
    (1 / r) * fderiv ℝ (fun q ↦ K q * ψ5 q) p v1
  have hAr_cont : ∀ Er Bbar, Continuous (A_r Er Bbar) := fun Er Bbar ↦
    (((hfd_cont hψ1_cd v0).const_mul Er).add ((hfd_cont hψ2_cd v0).const_mul Bbar)).add
      ((hfd_cont hψ4_cd v0).const_mul (1 / r))
  have hAθ_cont : ∀ Eθ Bbar, Continuous (A_θ Eθ Bbar) := fun Eθ Bbar ↦
    (((hfd_cont hψ1_cd v1).const_mul Eθ).add ((hfd_cont hψ3_cd v1).const_mul Bbar)).add
      ((hfd_cont hψ5_cd v1).const_mul (1 / r))
  have hj10 : Integrable (fun p ↦ (-A_r Er₁ Bbar₁ p) * g₁ p) volume :=
    integrable_vec2_of_norm_gt ((hAr_cont Er₁ Bbar₁).neg.fun_mul hg₁.continuous) hRp
      fun p hp ↦ by rw [hsupp₁ p hp, mul_zero]
  have hj11 : Integrable (fun p ↦ (-A_θ Eθ₁ Bbar₁ p) * g₁ p) volume :=
    integrable_vec2_of_norm_gt ((hAθ_cont Eθ₁ Bbar₁).neg.fun_mul hg₁.continuous) hRp
      fun p hp ↦ by rw [hsupp₁ p hp, mul_zero]
  have hj20 : Integrable (fun p ↦ (-A_r Er₂ Bbar₂ p) * g₂ p) volume :=
    integrable_vec2_of_norm_gt ((hAr_cont Er₂ Bbar₂).neg.fun_mul hg₂.continuous) hRp
      fun p hp ↦ by rw [hsupp₂ p hp, mul_zero]
  have hj21 : Integrable (fun p ↦ (-A_θ Eθ₂ Bbar₂ p) * g₂ p) volume :=
    integrable_vec2_of_norm_gt ((hAθ_cont Eθ₂ Bbar₂).neg.fun_mul hg₂.continuous) hRp
      fun p hp ↦ by rw [hsupp₂ p hp, mul_zero]
  let G : Vec2 → ℝ := fun p ↦
    (A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p) * g₁ p + A_r Er₂ Bbar₂ p * (g₁ p - g₂ p) +
    (A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p) * g₁ p + A_θ Eθ₂ Bbar₂ p * (g₁ p - g₂ p)
  have h4sum : ∀ {u1 u2 u3 u4 : Vec2 → ℝ},
      Integrable u1 volume → Integrable u2 volume →
      Integrable u3 volume → Integrable u4 volume →
      (∫ p : Vec2, -u1 p - u2 p + u3 p + u4 p) =
        -(∫ p : Vec2, u1 p) - (∫ p : Vec2, u2 p) +
          (∫ p : Vec2, u3 p) + (∫ p : Vec2, u4 p) := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu4
    have s1 := MeasureTheory.integral_add (f := fun p ↦ -u1 p - u2 p + u3 p) (g := u4)
      ((hu1.neg.sub hu2).add hu3) hu4
    have s2 := MeasureTheory.integral_add (f := fun p ↦ -u1 p - u2 p) (g := u3)
      (hu1.neg.sub hu2) hu3
    have s3 := MeasureTheory.integral_sub (f := fun p ↦ -u1 p) (g := u2) hu1.neg hu2
    have s4 := MeasureTheory.integral_neg (μ := volume) u1
    linarith
  have hG_eq : (∫ p : Vec2, K p *
      (-(radialForce Er₁ Bbar₁ r p * fderiv ℝ g₁ p v0 +
          angularForce Eθ₁ Bbar₁ r p * fderiv ℝ g₁ p v1) +
        (radialForce Er₂ Bbar₂ r p * fderiv ℝ g₂ p v0 +
          angularForce Eθ₂ Bbar₂ r p * fderiv ℝ g₂ p v1))) = ∫ p : Vec2, G p := by
    have heq_lhs : (fun p : Vec2 ↦ K p *
        (-(radialForce Er₁ Bbar₁ r p * fderiv ℝ g₁ p v0 +
            angularForce Eθ₁ Bbar₁ r p * fderiv ℝ g₁ p v1) +
          (radialForce Er₂ Bbar₂ r p * fderiv ℝ g₂ p v0 +
            angularForce Eθ₂ Bbar₂ r p * fderiv ℝ g₂ p v1))) =
        fun p : Vec2 ↦ -((K p * radialForce Er₁ Bbar₁ r p) * fderiv ℝ g₁ p v0) -
          (K p * angularForce Eθ₁ Bbar₁ r p) * fderiv ℝ g₁ p v1 +
          (K p * radialForce Er₂ Bbar₂ r p) * fderiv ℝ g₂ p v0 +
          (K p * angularForce Eθ₂ Bbar₂ r p) * fderiv ℝ g₂ p v1 := funext fun _ ↦ by ring
    have heq_G : G = fun p : Vec2 ↦ -((-A_r Er₁ Bbar₁ p) * g₁ p) -
        ((-A_θ Eθ₁ Bbar₁ p) * g₁ p) + ((-A_r Er₂ Bbar₂ p) * g₂ p) +
        ((-A_θ Eθ₂ Bbar₂ p) * g₂ p) := funext fun p ↦ by dsimp [G]; ring
    rw [heq_lhs, h4sum hi10 hi11 hi20 hi21, heq_G, h4sum hj10 hj11 hj20 hj21]
    simp_rw [hFr, hFθ]
    rw [hibp Er₁ Bbar₁ (1 / r) hψ1_cd hψ2_cd hψ4_cd hg₁ hsupp₁ v0 hv0,
      hibp Eθ₁ Bbar₁ (1 / r) hψ1_cd hψ3_cd hψ5_cd hg₁ hsupp₁ v1 hv1,
      hibp Er₂ Bbar₂ (1 / r) hψ1_cd hψ2_cd hψ4_cd hg₂ hsupp₂ v0 hv0,
      hibp Eθ₂ Bbar₂ (1 / r) hψ1_cd hψ3_cd hψ5_cd hg₂ hsupp₂ v1 hv1]
  change |∫ p : Vec2, K p *
      (-(radialForce Er₁ Bbar₁ r p * fderiv ℝ g₁ p v0 +
          angularForce Eθ₁ Bbar₁ r p * fderiv ℝ g₁ p v1) +
        (radialForce Er₂ Bbar₂ r p * fderiv ℝ g₂ p v0 +
          angularForce Eθ₂ Bbar₂ r p * fderiv ℝ g₂ p v1))| ≤ _
  rw [hG_eq]
  have hG_cont : Continuous G :=
    (((((hAr_cont Er₁ Bbar₁).sub (hAr_cont Er₂ Bbar₂)).fun_mul hg₁.continuous).add
      ((hAr_cont Er₂ Bbar₂).fun_mul (hg₁.continuous.sub hg₂.continuous))).add
      (((hAθ_cont Eθ₁ Bbar₁).sub (hAθ_cont Eθ₂ Bbar₂)).fun_mul hg₁.continuous)).add
      ((hAθ_cont Eθ₂ Bbar₂).fun_mul (hg₁.continuous.sub hg₂.continuous))
  have hG_supp : ∀ p : Vec2, Rp < ‖p‖ → G p = 0 := fun p hp ↦ by
    dsimp [G]; rw [hsupp₁ p hp, hsupp₂ p hp]; ring
  refine abs_integral_vec2_le_of_norm_gt hG_cont hRp (by positivity) hG_supp fun p hp ↦ ?_
  obtain ⟨hk0_1, hk0_2, _, hk0_4, _⟩ := hK_bd p hp v0 hv0
  obtain ⟨hk1_1, _, hk1_3, _, hk1_5⟩ := hK_bd p hp v1 hv1
  have hψ1_eq : (fun q : Vec2 ↦ K q * ψ1 q) = K := funext fun q ↦ mul_one (K q)
  have hlin2 : ∀ {a1 a2 b1 b2 M1 M2 C0 : ℝ}, 0 ≤ M1 → 0 ≤ M2 →
      |a1| ≤ M1 → |a2| ≤ M2 → |b1| ≤ C0 → |b2| ≤ C0 →
      |a1 * b1 + a2 * b2| ≤ C0 * (M1 + M2) := by
    intro a1 a2 b1 b2 M1 M2 C0 hM1 hM2 ha1 ha2 hb1 hb2
    have h1 : |a1 * b1| ≤ M1 * C0 := by rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) hM1
    have h2 : |a2 * b2| ≤ M2 * C0 := by rw [abs_mul]; exact mul_le_mul ha2 hb2 (abs_nonneg _) hM2
    linarith [abs_add_le (a1 * b1) (a2 * b2)]
  have hlin3 : ∀ {a1 a2 a3 b1 b2 b3 M1 M2 M3 C0 : ℝ}, 0 ≤ M1 → 0 ≤ M2 → 0 ≤ M3 →
      |a1| ≤ M1 → |a2| ≤ M2 → |a3| ≤ M3 → |b1| ≤ C0 → |b2| ≤ C0 → |b3| ≤ C0 →
      |a1 * b1 + a2 * b2 + a3 * b3| ≤ C0 * (M1 + M2 + M3) := by
    intro a1 a2 a3 b1 b2 b3 M1 M2 M3 C0 hM1 hM2 hM3 ha1 ha2 ha3 hb1 hb2 hb3
    have h12 := hlin2 hM1 hM2 ha1 ha2 hb1 hb2
    have h3 : |a3 * b3| ≤ M3 * C0 := by rw [abs_mul]; exact mul_le_mul ha3 hb3 (abs_nonneg _) hM3
    linarith [abs_add_le (a1 * b1 + a2 * b2) (a3 * b3)]
  have hdAr : |A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p| ≤ C_ker * (dE_in + dB_in) := by
    have heq : A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p =
        (Er₁ - Er₂) * fderiv ℝ K p v0 + (Bbar₁ - Bbar₂) * fderiv ℝ (fun q ↦ K q * ψ2 q) p v0 := by
      dsimp [A_r]; rw [hψ1_eq]; ring
    rw [heq]; exact hlin2 hdE hdB hdEr hdBbar hk0_1 hk0_2
  have hdAθ : |A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p| ≤ C_ker * (dE_in + dB_in) := by
    have heq : A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p =
        (Eθ₁ - Eθ₂) * fderiv ℝ K p v1 + (Bbar₁ - Bbar₂) * fderiv ℝ (fun q ↦ K q * ψ3 q) p v1 := by
      dsimp [A_θ]; rw [hψ1_eq]; ring
    rw [heq]; exact hlin2 hdE hdB hdEθ hdBbar hk1_1 hk1_3
  have hinv_abs : |1 / r| ≤ 1 / r₁ := by rwa [abs_of_nonneg hinv_r]
  have hAr2 : |A_r Er₂ Bbar₂ p| ≤ C_ker * (ME_in + MB_in + 1 / r₁) := by
    have heq : A_r Er₂ Bbar₂ p = Er₂ * fderiv ℝ K p v0 +
        Bbar₂ * fderiv ℝ (fun q ↦ K q * ψ2 q) p v0 +
        (1 / r) * fderiv ℝ (fun q ↦ K q * ψ4 q) p v0 := by dsimp [A_r]; rw [hψ1_eq]
    rw [heq]; exact hlin3 hME hMB (by positivity) hEr₂ hB₂ hinv_abs hk0_1 hk0_2 hk0_4
  have hAθ2 : |A_θ Eθ₂ Bbar₂ p| ≤ C_ker * (ME_in + MB_in + 1 / r₁) := by
    have heq : A_θ Eθ₂ Bbar₂ p = Eθ₂ * fderiv ℝ K p v1 +
        Bbar₂ * fderiv ℝ (fun q ↦ K q * ψ3 q) p v1 +
        (1 / r) * fderiv ℝ (fun q ↦ K q * ψ5 q) p v1 := by dsimp [A_θ]; rw [hψ1_eq]
    rw [heq]; exact hlin3 hME hMB (by positivity) hEθ₂ hB₂ hinv_abs hk1_1 hk1_3 hk1_5
  dsimp [G]
  have ht1 : |(A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p) * g₁ p| ≤ C_ker * (dE_in + dB_in) * Mf := by
    rw [abs_mul]; exact mul_le_mul hdAr (hg₁_bd p) (abs_nonneg _) (by positivity)
  have ht2 : |A_r Er₂ Bbar₂ p * (g₁ p - g₂ p)| ≤ C_ker * (ME_in + MB_in + 1 / r₁) * df := by
    rw [abs_mul]; exact mul_le_mul hAr2 (hdg_bd p) (abs_nonneg _) (by positivity)
  have ht3 : |(A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p) * g₁ p| ≤ C_ker * (dE_in + dB_in) * Mf := by
    rw [abs_mul]; exact mul_le_mul hdAθ (hg₁_bd p) (abs_nonneg _) (by positivity)
  have ht4 : |A_θ Eθ₂ Bbar₂ p * (g₁ p - g₂ p)| ≤ C_ker * (ME_in + MB_in + 1 / r₁) * df := by
    rw [abs_mul]; exact mul_le_mul hAθ2 (hdg_bd p) (abs_nonneg _) (by positivity)
  have htri1 := abs_add_le
    ((A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p) * g₁ p + A_r Er₂ Bbar₂ p * (g₁ p - g₂ p) +
      (A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p) * g₁ p)
    (A_θ Eθ₂ Bbar₂ p * (g₁ p - g₂ p))
  have htri2 := abs_add_le
    ((A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p) * g₁ p + A_r Er₂ Bbar₂ p * (g₁ p - g₂ p))
    ((A_θ Eθ₁ Bbar₁ p - A_θ Eθ₂ Bbar₂ p) * g₁ p)
  have htri3 := abs_add_le
    ((A_r Er₁ Bbar₁ p - A_r Er₂ Bbar₂ p) * g₁ p) (A_r Er₂ Bbar₂ p * (g₁ p - g₂ p))
  linarith

/-- Unified Glassey–Schaeffer light-cone bulk integral estimate (`\sigma \in \{+1, -1\}`) along
the backward characteristic ray $\tau \mapsto r + \sigma(\tau - t)$ on $[t_{\mathrm{hit}}, t]$,
eliminating all derivatives of $f_1, f_2$ via the operator splitting
$\partial_r = \sigma (T_\sigma - S) / (\sigma - \hat{p}_r)$, temporal Fundamental Theorem of
Calculus, and momentum-space integration by parts. -/
theorem glassey_bulk_ray_bound {r₁ r₂ T Rp C_ker Mf ME_in MB_in df dE_in dB_in σ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp) (hC : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in)
    {K : Vec2 → ℝ} (hK_smooth : ContDiff ℝ ∞ K)
    (hσ_sq : σ ^ 2 = 1)
    (hK_cancel : ∀ p : Vec2, K p * (σ - relVelR p) = σ * relVelTheta p)
    (hker : ∀ p : Vec2, ‖p‖ ≤ Rp →
      |K p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
        |fderiv ℝ K p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q *
          (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hv₁ : IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B)
    (hv₂ : IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B)
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hbd_f₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf)
    (hbd_df : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df)
    (hbd_E₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in)
    (hbd_B₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in)
    (hbd_dE : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in)
    (hbd_dB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in)
    {t r t_hit : ℝ} (ht : t ∈ Icc 0 T) (ht_hit : t_hit ∈ Icc 0 t)
    (hcone : ∀ τ ∈ Icc t_hit t, r + σ * (τ - t) ∈ Icc r₁ r₂)
    {M_EB : ℝ} (hM_EB : 0 ≤ M_EB)
    (hEB_bd : ∀ τ ∈ Icc t_hit t, |Eθ τ (r + σ * (τ - t))| ≤ M_EB) :
    let F_src : ℝ → ℝ → ℝ := fun τ s ↦
      B τ s - s * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) τ s
    |(∫ τ in t_hit..t, derivWithin (F_src τ) (Icc r₁ r₂) (r + σ * (τ - t)))| ≤
      2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df +
        (t - t_hit) * (M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
          r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
            (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) +
        ∫ τ in t_hit..t, (1 / (2 * r₁)) *
          (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r + σ * (τ - t))| +
            |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r + σ * (τ - t))|) := by
  intro F_src
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  have hσ_abs : |σ| = 1 := by rcases sq_eq_one_iff.mp hσ_sq with rfl | rfl <;> norm_num
  rcases eq_or_lt_of_le ht_hit.2 with rfl | ht_lt
  · simp only [intervalIntegral.integral_same, abs_zero, sub_self, zero_mul, add_zero]; positivity
  rw [isVlasovSolutionOn_def] at hv₁ hv₂; rw [isAzimuthalMaxwellOn_def] at hm
  obtain ⟨hf₁_c1, hv₁_eq⟩ := hv₁; obtain ⟨hf₂_c1, hv₂_eq⟩ := hv₂
  obtain ⟨hEθ_c1, hB_c1, hamp_θ, _⟩ := hm
  let f : ℝ → ℝ → Vec2 → ℝ := fun a b p ↦ f₁ a b p - f₂ a b p
  have hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) := hf₁_c1.sub hf₂_c1
  have hsupp : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f a b p = 0 :=
    fun a ha b hb p hp ↦ by dsimp [f]; rw [hsupp₁ a ha b hb p hp, hsupp₂ a ha b hb p hp, sub_self]
  have hK_cont : Continuous K := hK_smooth.continuous
  let ρ : ℝ → ℝ := fun τ ↦ r + σ * (τ - t)
  have hρ_cont : ContinuousOn ρ (Icc t_hit t) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hρ_cd : ContDiffOn ℝ 1 ρ (Icc t_hit t) :=
    contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  have hρ_deriv : ∀ τ ∈ Icc t_hit t, HasDerivWithinAt ρ σ (Icc t_hit t) τ := fun τ _ ↦
    (((hasDerivWithinAt_id τ (Icc t_hit t)).sub_const t).const_mul σ).const_add r |>.congr_deriv
      (by ring)
  have hcurve : MapsTo (fun τ ↦ (τ, ρ τ)) (Icc t_hit t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht_hit.1.trans hτ.1, hτ.2.trans ht.2⟩, hcone τ hτ⟩
  have hd_Fsrc_eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂,
      derivWithin (F_src a) (Icc r₁ r₂) b =
        derivWithin (B a) (Icc r₁ r₂) b - angularCurrent f a b -
          b * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b := by
    intro a ha b hb
    have hdB := hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 ha hb
    have hslice_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ (f a) z.1 z.2) (Icc r₁ r₂ ×ˢ univ) :=
      hf_c1.comp (contDiffOn_const.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        fun _ hz ↦ ⟨ha, hz.1, hz.2⟩
    have hdj := (hasDerivWithinAt_integral_vec2_of_support hr contDiff_relVelTheta.continuous
      hslice_c1 hRp (fun s hs p hp ↦ hsupp a ha s hs p hp) hb).congr
      (fun s _ ↦ angularCurrent_apply f a s) (angularCurrent_apply f a b)
    exact ((hdB.sub ((hasDerivWithinAt_id b (Icc r₁ r₂)).fun_mul hdj)).congr_deriv
      (by dsimp only [id_eq]; ring)).derivWithin (uniqueDiffOn_Icc hr b hb)
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEθ_c1
  have hrB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * B t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hB_c1
  have hdr_Eθ_eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂,
      derivWithin (Eθ a) (Icc r₁ r₂) b =
        (1 / (2 * b)) * (derivWithin (charPlus Eθ B a) (Icc r₁ r₂) b +
          derivWithin (charMinus Eθ B a) (Icc r₁ r₂) b) - Eθ a b / b := by
    intro a ha b hb
    have hb_ne : b ≠ 0 := (hr₁.trans_le hb.1).ne'
    have hd_rEθ : derivWithin (fun s ↦ s * Eθ a s) (Icc r₁ r₂) b =
        Eθ a b + b * derivWithin (Eθ a) (Icc r₁ r₂) b := by
      simpa [one_mul, id_eq] using ((hasDerivWithinAt_id b (Icc r₁ r₂)).fun_mul
        (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hEθ_c1 ha hb)).derivWithin
        (uniqueDiffOn_Icc hr b hb)
    have hd_Pp := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
        hT hr hrEθ_c1 ha hb).add
      (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
        hT hr hrB_c1 ha hb)).congr (f₁ := charPlus Eθ B a)
        (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr b hb)
    have hd_Pm := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
        hT hr hrEθ_c1 ha hb).sub
      (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
        hT hr hrB_c1 ha hb)).congr (f₁ := charMinus Eθ B a)
        (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr b hb)
    rw [hd_Pp, hd_Pm]; field_simp [hb_ne]; linarith
  let g_E : ℝ → ℝ := fun τ ↦ Eθ τ (ρ τ)
  let g_W : ℝ → ℝ := fun τ ↦ σ * ρ τ * ∫ p : Vec2, K p * f τ (ρ τ) p
  let T_ray_f : ℝ → Vec2 → ℝ := fun τ p ↦
    derivWithin (fun u ↦ f u (ρ τ) p) (Icc 0 T) τ +
      σ * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) (ρ τ)
  have hd_f_ray : ∀ τ ∈ Icc t_hit t, ∀ p : Vec2,
      HasDerivWithinAt (fun u ↦ f u (ρ u) p) (T_ray_f τ p) (Icc t_hit t) τ := fun τ hτ p ↦ by
    have hfp : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun u s ↦ f u s p) q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) :=
      hf_c1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
        fun _ hq ↦ ⟨hq.1, hq.2, mem_univ p⟩
    exact (hasDerivWithinAt_comp_of_contDiffOn_prod (u := fun u s ↦ f u s p) hT hr hfp hcurve hτ
      (hasDerivWithinAt_id τ (Icc t_hit t)) (hρ_deriv τ hτ)).congr_deriv
      (by dsimp [T_ray_f]; ring)
  have hTr_cont : ContinuousOn (fun z : ℝ × Vec2 ↦ T_ray_f z.1 z.2) (Icc t_hit t ×ˢ univ) := by
    have hρ_fst : ContinuousOn (fun z : ℝ × Vec2 ↦ ρ z.1) (Icc t_hit t ×ˢ univ) :=
      hρ_cont.comp continuousOn_fst fun _ hz ↦ hz.1
    have hmap : ContinuousOn (fun z : ℝ × Vec2 ↦ (z.1, ρ z.1, z.2)) (Icc t_hit t ×ˢ univ) :=
      continuousOn_fst.prodMk (hρ_fst.prodMk continuousOn_snd)
    have hmaps : MapsTo (fun z : ℝ × Vec2 ↦ (z.1, ρ z.1, z.2))
        (Icc t_hit t ×ˢ univ) (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) :=
      fun z hz ↦ ⟨(hcurve hz.1).1, (hcurve hz.1).2, mem_univ z.2⟩
    exact ((continuousOn_derivWithin_time_phase hr hT hf_c1).comp hmap hmaps).add
      ((continuousOn_const (c := σ)).fun_mul
        ((continuousOn_derivWithin_radius_phase hr hT hf_c1).comp hmap hmaps))
  have hf_ray_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ (fun u q ↦ f u (ρ u) q) z.1 z.2)
      (Icc t_hit t ×ˢ univ) := by
    have hρ_fst_cd : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ ρ z.1) (Icc t_hit t ×ˢ univ) :=
      hρ_cd.comp contDiffOn_fst fun _ hz ↦ hz.1
    exact hf_c1.comp (contDiffOn_fst.prodMk (hρ_fst_cd.prodMk contDiffOn_snd))
      fun z hz ↦ ⟨(hcurve hz.1).1, (hcurve hz.1).2, mem_univ z.2⟩
  have hd_gW : ∀ τ ∈ Icc t_hit t,
      HasDerivWithinAt g_W
        ((∫ p : Vec2, K p * f τ (ρ τ) p) +
          σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p) (Icc t_hit t) τ := fun τ hτ ↦ by
    have hd_int := hasDerivWithinAt_integral_vec2_of_support (g := fun u q ↦ f u (ρ u) q)
      ht_lt hK_cont hf_ray_c1 hRp
      (fun u hu p hp ↦ hsupp u (hcurve hu).1 (ρ u) (hcurve hu).2 p hp) hτ
    have hd_eq : ∀ p : Vec2,
        derivWithin (fun u ↦ f u (ρ u) p) (Icc t_hit t) τ = T_ray_f τ p := fun p ↦
      (hd_f_ray τ hτ p).derivWithin (uniqueDiffOn_Icc ht_lt τ hτ)
    have hd_int' : HasDerivWithinAt (fun s ↦ ∫ p : Vec2, K p * f s (ρ s) p)
        (∫ p : Vec2, K p * T_ray_f τ p) (Icc t_hit t) τ := hd_int.congr_deriv (by simp_rw [hd_eq])
    exact (((hρ_deriv τ hτ).const_mul σ).fun_mul hd_int').congr_deriv (by
      calc σ * σ * (∫ p : Vec2, K p * f τ (ρ τ) p) + σ * ρ τ * (∫ p : Vec2, K p * T_ray_f τ p)
          = σ ^ 2 * (∫ p : Vec2, K p * f τ (ρ τ) p) +
              σ * ρ τ * (∫ p : Vec2, K p * T_ray_f τ p) := by ring
        _ = (∫ p : Vec2, K p * f τ (ρ τ) p) +
              σ * ρ τ * (∫ p : Vec2, K p * T_ray_f τ p) := by rw [hσ_sq, one_mul])
  have hd_gE : ∀ τ ∈ Icc t_hit t,
      HasDerivWithinAt g_E (derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
        σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ)) (Icc t_hit t) τ := fun τ hτ ↦
    (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hEθ_c1 hcurve hτ
      (hasDerivWithinAt_id τ (Icc t_hit t)) (hρ_deriv τ hτ)).congr_deriv (by ring)
  let S_diff : ℝ → Vec2 → ℝ := fun τ p ↦
    -(radialForce (f₁_Er τ (ρ τ)) (f₁_B τ (ρ τ) + Bext τ (ρ τ)) (ρ τ) p *
        fderiv ℝ (fun q ↦ f₁ τ (ρ τ) q) p (vec2 1 0) +
      angularForce (f₁_Eθ τ (ρ τ)) (f₁_B τ (ρ τ) + Bext τ (ρ τ)) (ρ τ) p *
        fderiv ℝ (fun q ↦ f₁ τ (ρ τ) q) p (vec2 0 1)) +
    (radialForce (f₂_Er τ (ρ τ)) (f₂_B τ (ρ τ) + Bext τ (ρ τ)) (ρ τ) p *
        fderiv ℝ (fun q ↦ f₂ τ (ρ τ) q) p (vec2 1 0) +
      angularForce (f₂_Eθ τ (ρ τ)) (f₂_B τ (ρ τ) + Bext τ (ρ τ)) (ρ τ) p *
        fderiv ℝ (fun q ↦ f₂ τ (ρ τ) q) p (vec2 0 1))
  let Rem : ℝ → ℝ := fun τ ↦ σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) -
    2 * angularCurrent f τ (ρ τ) + (∫ p : Vec2, K p * f τ (ρ τ) p) +
    σ * ρ τ * ∫ p : Vec2, K p * S_diff τ p
  have hzero_dt : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ →
      derivWithin (fun u ↦ f u b p) (Icc 0 T) a = 0 := fun a ha b hb p hp ↦
    ((hasDerivWithinAt_const a (Icc 0 T) (0 : ℝ)).congr
      (fun u hu ↦ hsupp u hu b hb p hp) (hsupp a ha b hb p hp)).derivWithin
      (uniqueDiffOn_Icc hT a ha)
  have hzero_dr : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ →
      derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b = 0 := fun a ha b hb p hp ↦
    ((hasDerivWithinAt_const b (Icc r₁ r₂) (0 : ℝ)).congr
      (fun s hs ↦ hsupp a ha s hs p hp) (hsupp a ha b hb p hp)).derivWithin
      (uniqueDiffOn_Icc hr b hb)
  have hident : ∀ τ ∈ Icc t_hit t,
      derivWithin (F_src τ) (Icc r₁ r₂) (ρ τ) =
        -(derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
            σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) +
            ((∫ p : Vec2, K p * f τ (ρ τ) p) +
              σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p)) + Rem τ := by
    intro τ hτ
    set b : ℝ := ρ τ
    have ha : τ ∈ Icc 0 T := (hcurve hτ).1; have hb : b ∈ Icc r₁ r₂ := (hcurve hτ).2
    have hsplit_p : ∀ p : Vec2,
        K p * T_ray_f τ p - K p * S_diff τ p =
          σ * (relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b) := fun p ↦ by
      have h1s : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun u s ↦ f₁ u s p) q.1 q.2)
          (Icc 0 T ×ˢ Icc r₁ r₂) :=
        hf₁_c1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
          fun _ hq ↦ ⟨hq.1, hq.2, mem_univ p⟩
      have h2s : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun u s ↦ f₂ u s p) q.1 q.2)
          (Icc 0 T ×ˢ Icc r₁ r₂) :=
        hf₂_c1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
          fun _ hq ↦ ⟨hq.1, hq.2, mem_univ p⟩
      have hdt_sub : derivWithin (fun u ↦ f u b p) (Icc 0 T) τ =
          derivWithin (fun u ↦ f₁ u b p) (Icc 0 T) τ -
            derivWithin (fun u ↦ f₂ u b p) (Icc 0 T) τ :=
        ((hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun u s ↦ f₁ u s p) hT hr h1s ha hb).sub
          (hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun u s ↦ f₂ u s p)
            hT hr h2s ha hb)).derivWithin (uniqueDiffOn_Icc hT τ ha)
      have hdr_sub : derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b =
          derivWithin (fun s ↦ f₁ τ s p) (Icc r₁ r₂) b -
            derivWithin (fun s ↦ f₂ τ s p) (Icc r₁ r₂) b :=
        ((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun u s ↦ f₁ u s p) hT hr h1s ha hb).sub
          (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun u s ↦ f₂ u s p)
            hT hr h2s ha hb)).derivWithin (uniqueDiffOn_Icc hr b hb)
      have hS_eq : derivWithin (fun u ↦ f u b p) (Icc 0 T) τ +
          relVelR p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b = S_diff τ p := by
        dsimp [S_diff]; rw [hdt_sub, hdr_sub]; linarith [hv₁_eq τ ha b hb p, hv₂_eq τ ha b hb p]
      have hT_sub_S : T_ray_f τ p - S_diff τ p =
          (σ - relVelR p) * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b := by
        dsimp [T_ray_f]; linarith [hS_eq]
      calc K p * T_ray_f τ p - K p * S_diff τ p
          = K p * (T_ray_f τ p - S_diff τ p) := (mul_sub _ _ _).symm
        _ = (K p * (σ - relVelR p)) * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b := by
            rw [hT_sub_S]; ring
        _ = σ * (relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b) := by
            rw [hK_cancel p]; ring
    have hint_Tr : Integrable (fun p : Vec2 ↦ K p * T_ray_f τ p) volume :=
      integrable_vec2_of_norm_gt (hK_cont.fun_mul (continuousOn_univ.mp
        (hTr_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p _ ↦ ⟨hτ, mem_univ p⟩)))
        hRp fun p hp ↦ by
          dsimp [T_ray_f]; rw [hzero_dt τ ha b hb p hp, hzero_dr τ ha b hb p hp]; ring
    have hint_dr : Integrable
        (fun p : Vec2 ↦ relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b) volume :=
      integrable_vec2_of_norm_gt (contDiff_relVelTheta.continuous.fun_mul (continuousOn_univ.mp
        ((continuousOn_derivWithin_radius_phase hr hT hf_c1).comp
          (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun p _ ↦ ⟨ha, hb, mem_univ p⟩))) hRp
        fun p hp ↦ by rw [hzero_dr τ ha b hb p hp, mul_zero]
    have hint_S : Integrable (fun p : Vec2 ↦ K p * S_diff τ p) volume := by
      have heq : (fun p : Vec2 ↦ K p * S_diff τ p) =
          fun p : Vec2 ↦ K p * T_ray_f τ p -
            σ * (relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b) :=
        funext fun p ↦ by linarith [hsplit_p p]
      rw [heq]; exact hint_Tr.sub (hint_dr.const_mul σ)
    have h1 : (∫ p : Vec2, K p * T_ray_f τ p) - (∫ p : Vec2, K p * S_diff τ p) =
        σ * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b := by
      rw [← MeasureTheory.integral_sub hint_Tr hint_S, ← MeasureTheory.integral_const_mul]
      exact congrArg (∫ p : Vec2, · p) (funext hsplit_p)
    have hint_eq : σ * b * (∫ p : Vec2, K p * T_ray_f τ p) -
        σ * b * (∫ p : Vec2, K p * S_diff τ p) =
        b * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b := by
      calc σ * b * (∫ p : Vec2, K p * T_ray_f τ p) - σ * b * (∫ p : Vec2, K p * S_diff τ p)
          = σ * b * ((∫ p : Vec2, K p * T_ray_f τ p) - (∫ p : Vec2, K p * S_diff τ p)) := by ring
        _ = σ ^ 2 *
              (b * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b) := by
            rw [h1]; ring
        _ = b * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b := by
            rw [hσ_sq, one_mul]
    have hrem_eq : Rem τ = σ * derivWithin (Eθ τ) (Icc r₁ r₂) b - 2 * angularCurrent f τ b +
        (∫ p : Vec2, K p * f τ b p) + σ * b * ∫ p : Vec2, K p * S_diff τ p := rfl
    rw [hd_Fsrc_eq τ ha b hb, hrem_eq]; linarith [hamp_θ τ ha b hb, hint_eq]
  have hFsrc_deriv_cont : ContinuousOn
      (fun τ ↦ derivWithin (F_src τ) (Icc r₁ r₂) (ρ τ)) (Icc t_hit t) := by
    have h1 := continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1
    have h2 := continuousOn_integral_vec2_param (H := fun a b p ↦ relVelTheta p * f a b p)
      ((contDiff_relVelTheta.continuous.comp continuous_snd.snd).continuousOn.fun_mul
        hf_c1.continuousOn) hRp fun a ha b hb p hp ↦ by rw [hsupp a ha b hb p hp, mul_zero]
    have h3 := continuousOn_integral_vec2_param
      (H := fun a b p ↦ relVelTheta p * derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b)
      ((contDiff_relVelTheta.continuous.comp continuous_snd.snd).continuousOn.fun_mul
        (continuousOn_derivWithin_radius_phase hr hT hf_c1)) hRp
      fun a ha b hb p hp ↦ by rw [hzero_dr a ha b hb p hp, mul_zero]
    exact (((h1.sub h2).sub (continuousOn_snd.fun_mul h3)).comp
      (continuousOn_id.prodMk hρ_cont) hcurve).congr fun τ hτ ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
        exact (hd_Fsrc_eq τ (hcurve hτ).1 (ρ τ) (hcurve hτ).2).trans
          (by rw [angularCurrent_apply])
  have hgEW_deriv_cont : ContinuousOn
      (fun τ ↦ derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
        σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) + ((∫ p : Vec2, K p * f τ (ρ τ) p) +
          σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p)) (Icc t_hit t) := by
    have hc1 := (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1).comp
      (continuousOn_id.prodMk hρ_cont) hcurve
    have hc2 := (continuousOn_const (c := σ)).fun_mul
      ((continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hEθ_c1).comp
        (continuousOn_id.prodMk hρ_cont) hcurve)
    have hc3 := (continuousOn_integral_vec2_param (H := fun a b p ↦ K p * f a b p)
      ((hK_cont.comp continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn) hRp
      (fun a ha b hb p hp ↦ by rw [hsupp a ha b hb p hp, mul_zero])).comp
      (continuousOn_id.prodMk hρ_cont) hcurve
    have hc4 := (continuousOn_integral_vec2_param
      (H := fun a b p ↦ K p * (derivWithin (fun u ↦ f u b p) (Icc 0 T) a +
        σ * derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b))
      ((hK_cont.comp continuous_snd.snd).continuousOn.fun_mul
        ((continuousOn_derivWithin_time_phase hr hT hf_c1).add
          ((continuousOn_const (c := σ)).fun_mul
            (continuousOn_derivWithin_radius_phase hr hT hf_c1)))) hRp
      (fun a ha b hb p hp ↦ by
        rw [hzero_dt a ha b hb p hp, hzero_dr a ha b hb p hp, mul_zero, add_zero, mul_zero])).comp
      (continuousOn_id.prodMk hρ_cont) hcurve
    exact (hc1.add hc2).add
      (hc3.add (((continuousOn_const (c := σ)).fun_mul hρ_cont).fun_mul hc4))
  have hRem_cont : ContinuousOn Rem (Icc t_hit t) :=
    (hFsrc_deriv_cont.add hgEW_deriv_cont).congr fun τ hτ ↦ by
      dsimp only [Pi.add_apply]; linarith [hident τ hτ]
  have hftc_EW := integral_eq_sub_of_hasDerivWithinAt_Icc (g := fun τ ↦ g_E τ + g_W τ) ht_hit.2
    (fun τ hτ ↦ (hd_gE τ hτ).add (hd_gW τ hτ)) hgEW_deriv_cont
  have hint_split : (∫ τ in t_hit..t, derivWithin (F_src τ) (Icc r₁ r₂) (ρ τ)) =
      -((g_E t + g_W t) - (g_E t_hit + g_W t_hit)) + ∫ τ in t_hit..t, Rem τ := by
    have hcongr : EqOn (fun τ ↦ derivWithin (F_src τ) (Icc r₁ r₂) (ρ τ))
        (fun τ ↦ -(derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
          σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) + ((∫ p : Vec2, K p * f τ (ρ τ) p) +
            σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p)) + Rem τ) (uIcc t_hit t) := by
      rw [uIcc_of_le ht_hit.2]; exact hident
    have hs1 := intervalIntegral.integral_congr (a := t_hit) (b := t) (μ := volume) hcongr
    have hs2 := intervalIntegral.integral_add (a := t_hit) (b := t) (μ := volume)
      (hgEW_deriv_cont.neg.intervalIntegrable_of_Icc ht_hit.2)
      (hRem_cont.intervalIntegrable_of_Icc ht_hit.2)
    dsimp only [Pi.neg_apply] at hs2
    have hs3 : (∫ τ in t_hit..t, -(derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
          σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) + ((∫ p : Vec2, K p * f τ (ρ τ) p) +
            σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p))) =
        -(∫ τ in t_hit..t, (derivWithin (fun u ↦ Eθ u (ρ τ)) (Icc 0 T) τ +
          σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) + ((∫ p : Vec2, K p * f τ (ρ τ) p) +
            σ * ρ τ * ∫ p : Vec2, K p * T_ray_f τ p))) := intervalIntegral.integral_neg
    linarith
  have hf_slice_cont : ∀ τ ∈ Icc t_hit t, Continuous (fun p ↦ f τ (ρ τ) p) := fun τ hτ ↦
    continuousOn_univ.mp (hf_c1.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨(hcurve hτ).1, (hcurve hτ).2, mem_univ p⟩)
  have hKf_bd : ∀ τ ∈ Icc t_hit t,
      |∫ p : Vec2, K p * f τ (ρ τ) p| ≤ (2 * (Rp + 1)) ^ 2 * (C_ker * df) := fun τ hτ ↦
    abs_integral_vec2_le_of_norm_gt (hK_cont.fun_mul (hf_slice_cont τ hτ)) hRp (by positivity)
      (fun p hp ↦ by rw [hsupp τ (hcurve hτ).1 _ (hcurve hτ).2 p hp, mul_zero])
      fun p hp ↦ by
        rw [abs_mul]
        exact mul_le_mul (hker p hp).1 (hbd_df τ (hcurve hτ).1 _ (hcurve hτ).2 p)
          (abs_nonneg _) hC
  have hjf_bd : ∀ τ ∈ Icc t_hit t,
      |angularCurrent f τ (ρ τ)| ≤ (2 * (Rp + 1)) ^ 2 * df := fun τ hτ ↦ by
    rw [angularCurrent_apply]
    refine abs_integral_vec2_le_of_norm_gt
      (contDiff_relVelTheta.continuous.fun_mul (hf_slice_cont τ hτ)) hRp hdf
      (fun p hp ↦ by rw [hsupp τ (hcurve hτ).1 _ (hcurve hτ).2 p hp, mul_zero]) fun p _ ↦ ?_
    rw [abs_mul]
    have hvel : |relVelTheta p| ≤ 1 := by
      rw [relVelTheta_apply, abs_div, abs_of_pos (MeasureTheory.lorentzFactor_pos p)]
      refine (div_le_one (MeasureTheory.lorentzFactor_pos p)).mpr ?_
      calc |p 1| ≤ ‖p‖ := abs_coord_one_le_norm p
        _ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
        _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = MeasureTheory.lorentzFactor p := (MeasureTheory.lorentzFactor_def p).symm
    simpa [one_mul] using mul_le_mul hvel (hbd_df τ (hcurve hτ).1 _ (hcurve hτ).2 p)
      (abs_nonneg _) zero_le_one
  have hg_end_bd : |-((g_E t + g_W t) - (g_E t_hit + g_W t_hit))| ≤
      2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df := by
    have ht_mem : t ∈ Icc t_hit t := ⟨ht_hit.2, le_rfl⟩
    have hth_mem : t_hit ∈ Icc t_hit t := ⟨le_rfl, ht_hit.2⟩
    have hgWt : |g_W t| ≤ r₂ * ((2 * (Rp + 1)) ^ 2 * (C_ker * df)) := by
      dsimp [g_W]; rw [abs_mul, abs_mul, hσ_abs, one_mul,
        abs_of_pos (hr₁.trans_le (hcone t ht_mem).1)]
      exact mul_le_mul (hcone t ht_mem).2 (hKf_bd t ht_mem) (abs_nonneg _) hr₂_pos.le
    have hgWth : |g_W t_hit| ≤ r₂ * ((2 * (Rp + 1)) ^ 2 * (C_ker * df)) := by
      dsimp [g_W]; rw [abs_mul, abs_mul, hσ_abs, one_mul,
        abs_of_pos (hr₁.trans_le (hcone t_hit hth_mem).1)]
      exact mul_le_mul (hcone t_hit hth_mem).2 (hKf_bd t_hit hth_mem) (abs_nonneg _) hr₂_pos.le
    rw [abs_neg]
    linarith [hEB_bd t ht_mem, hEB_bd t_hit hth_mem,
      abs_sub (g_E t + g_W t) (g_E t_hit + g_W t_hit),
      abs_add_le (g_E t) (g_W t), abs_add_le (g_E t_hit) (g_W t_hit)]
  set K_const : ℝ := M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
    r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
      (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))
  let D_sum : ℝ → ℝ := fun τ ↦ (1 / (2 * r₁)) *
    (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (ρ τ)| +
      |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (ρ τ)|)
  have hD_cont : ContinuousOn D_sum (Icc t_hit t) := by
    have hcP := (continuousOn_derivWithin_snd_of_contDiffOn_prod (u := charPlus Eθ B) hT hr
      ((contDiffOn_snd.mul hEθ_c1).add (contDiffOn_snd.mul hB_c1))).comp
      (continuousOn_id.prodMk hρ_cont) hcurve
    have hcM := (continuousOn_derivWithin_snd_of_contDiffOn_prod (u := charMinus Eθ B) hT hr
      ((contDiffOn_snd.mul hEθ_c1).sub (contDiffOn_snd.mul hB_c1))).comp
      (continuousOn_id.prodMk hρ_cont) hcurve
    exact continuousOn_const.fun_mul ((continuous_abs.comp_continuousOn hcP).add
      (continuous_abs.comp_continuousOn hcM))
  have hRem_pt : ∀ τ ∈ Icc t_hit t, |Rem τ| ≤ K_const + D_sum τ := fun τ hτ ↦ by
    have ha := (hcurve hτ).1; have hb := (hcurve hτ).2; have hb_pos : 0 < ρ τ := hr₁.trans_le hb.1
    have hdEθ_bd : |σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ)| ≤ M_EB / r₁ + D_sum τ := by
      rw [abs_mul, hσ_abs, one_mul, hdr_Eθ_eq τ ha (ρ τ) hb]
      have h1 : |(1 / (2 * ρ τ)) * (derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (ρ τ) +
          derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (ρ τ))| ≤ D_sum τ := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith [hb.1]))
          (abs_add_le _ _) (abs_nonneg _) (by positivity)
      have h2 : |Eθ τ (ρ τ) / ρ τ| ≤ M_EB / r₁ := by
        rw [abs_div, abs_of_pos hb_pos]
        exact (div_le_div_of_nonneg_right (hEB_bd τ hτ) hb_pos.le).trans
          (div_le_div_of_nonneg_left hM_EB hr₁ hb.1)
      linarith [abs_sub ((1 / (2 * ρ τ)) * (derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (ρ τ) +
        derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (ρ τ))) (Eθ τ (ρ τ) / ρ τ)]
    have hforce_bd : |σ * ρ τ * ∫ p : Vec2, K p * S_diff τ p| ≤
        r₂ * ((2 * (Rp + 1)) ^ 2 * (2 * C_ker *
          (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) := by
      rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hb_pos]
      have hdBbar : |(f₁_B τ (ρ τ) + Bext τ (ρ τ)) - (f₂_B τ (ρ τ) + Bext τ (ρ τ))| ≤ dB_in := by
        convert hbd_dB τ ha (ρ τ) hb using 2; ring
      exact mul_le_mul hb.2 (abs_integral_glassey_force_le hr₁ hb.1 hRp hC hMf hME hMB hdf hdE hdB
        hK_smooth (fun p hp ↦ (hker p hp).2) (hbd_E₂ τ ha _ hb).1 (hbd_E₂ τ ha _ hb).2
        (hbd_B₂ τ ha _ hb) (hbd_dE τ ha _ hb).1 (hbd_dE τ ha _ hb).2 hdBbar
        (contDiff_momentum_slice hf₁_c1 ha hb) (contDiff_momentum_slice hf₂_c1 ha hb)
        (hsupp₁ τ ha _ hb) (hsupp₂ τ ha _ hb) (hbd_f₁ τ ha _ hb) (hbd_df τ ha _ hb))
        (abs_nonneg _) hr₂_pos.le
    have h2j : |2 * angularCurrent f τ (ρ τ)| = 2 * |angularCurrent f τ (ρ τ)| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    have hrem_def : Rem τ = (σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) -
        2 * angularCurrent f τ (ρ τ) + ∫ p : Vec2, K p * f τ (ρ τ) p) +
        σ * ρ τ * ∫ p : Vec2, K p * S_diff τ p := rfl
    have hk_eq : K_const = M_EB / r₁ +
        ((2 * (Rp + 1)) ^ 2 * (C_ker * df) + 2 * ((2 * (Rp + 1)) ^ 2 * df)) +
        r₂ * ((2 * (Rp + 1)) ^ 2 * (2 * C_ker *
          (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) := by dsimp [K_const]; ring
    rw [hrem_def, hk_eq]
    linarith [hKf_bd τ hτ, hjf_bd τ hτ,
      abs_add_le (σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) -
        2 * angularCurrent f τ (ρ τ) + ∫ p : Vec2, K p * f τ (ρ τ) p)
        (σ * ρ τ * ∫ p : Vec2, K p * S_diff τ p),
      abs_add_le (σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ) - 2 * angularCurrent f τ (ρ τ))
        (∫ p : Vec2, K p * f τ (ρ τ) p),
      abs_sub (σ * derivWithin (Eθ τ) (Icc r₁ r₂) (ρ τ)) (2 * angularCurrent f τ (ρ τ))]
  have hint_Rem_bd : |∫ τ in t_hit..t, Rem τ| ≤
      (t - t_hit) * K_const + ∫ τ in t_hit..t, D_sum τ := by
    have habs_int : |∫ τ in t_hit..t, Rem τ| ≤ ∫ τ in t_hit..t, |Rem τ| := by
      rw [intervalIntegral.integral_of_le ht_hit.2, intervalIntegral.integral_of_le ht_hit.2,
        ← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
    have hmono : (∫ τ in t_hit..t, |Rem τ|) ≤ ∫ τ in t_hit..t, (K_const + D_sum τ) :=
      intervalIntegral.integral_mono_on ht_hit.2
        ((continuous_abs.comp_continuousOn hRem_cont).intervalIntegrable_of_Icc ht_hit.2)
        ((continuousOn_const.add hD_cont).intervalIntegrable_of_Icc ht_hit.2) hRem_pt
    have hadd_int : (∫ τ in t_hit..t, (K_const + D_sum τ)) =
        (t - t_hit) * K_const + ∫ τ in t_hit..t, D_sum τ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hD_cont.intervalIntegrable_of_Icc ht_hit.2),
        intervalIntegral.integral_const, smul_eq_mul]
    linarith
  change |(∫ τ in t_hit..t, derivWithin (F_src τ) (Icc r₁ r₂) (ρ τ))| ≤ _
  rw [hint_split]
  linarith [abs_add_le (-((g_E t + g_W t) - (g_E t_hit + g_W t_hit))) (∫ τ in t_hit..t, Rem τ)]

end Papers.arxiv_2111_04583
