module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Majic, Walter R. C. Somerville, Eric
   C. Le Ru, "Mean path length inside non-scattering refractive objects", arXiv:2107.05308 (v1),
   https://arxiv.org/abs/2107.05308, DOI: https://doi.org/10.1103/PhysRevA.103.L031502. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2107_05308.Foundations
public import Papers.arxiv_2107_05308.CubeAndCuboid

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absorption in Weakly Scattering Refractive Objects and Physical Applications

Formalizes Section S.IX (`Absorption in a low scattering sample`, Eqs. (48)–(57)) and the
weakly absorbing refractive cube cross-section formula in the main text (`Application to
physical systems`, Eq. (12)) of `arXiv:2107.05308v1`.

## Main declarations
- `beerLambertAbsorption`: Beer–Lambert total absorption fraction
  $A = 1 - \int_{x \in \mathrm{Ici}\,0} e^{-\alpha_a x} p(x)\,\mathrm{d}x$ (Eq. (48)).
- `exp_neg_one_sub_bounds`, `beerLambertAbsorption_taylor_bounds`: exact first-order Taylor
  sandwich $\alpha_a \langle L \rangle - \frac{1}{2}\alpha_a^2 \langle L^2 \rangle \le A \le
  \alpha_a \langle L \rangle$ justifying $A = \alpha_a \langle L \rangle + \mathcal{O}(\alpha_a^2
  \langle L \rangle^2)$ (Eq. (49)).
- `lowScatteringUnscatteredProb`, `lowScatteringFreeScatteredProb`,
  `lowScatteringTrappedProb`, `lowScatteringProbability_partition`: low-scattering four-channel
  probability partition $\bar{R}_{12} + P_0' + P_S' + P_T' = 1$ (Eqs. (50)–(52)).
- `decomposedAbsorption`, `beerLambertAbsorption_mixture_decomposition`: four-channel absorption
  decomposition $A = P_0' A_0 + P_S' A_S + P_T' A_T$ (Eqs. (53)–(54)) from mixture density
  (noting zero contribution from externally reflected $L = 0$ rays).
- `lowScatteringAbsorptionApprox`, `lowScatteringAbsorptionFirstOrder`,
  `lowScatteringAbsorptionApprox_sub_firstOrder`: low-absorption and lower-scattering expansion
  (Eq. (57) and the unnumbered display (A1) at line 803), isolating the exact second-order
  $\mathcal{O}(\alpha_a \alpha_s)$ difference and showing
  $\lim_{\alpha_s \to 0} A(\alpha_a, \alpha_s) = \alpha_a \langle L_0 \rangle$.
- `weaklyAbsorbingCrossSection`, `weaklyAbsorbingCubeCrossSection`: geometric-optics absorption
  cross-section $\langle C_{\mathrm{abs}} \rangle = (4\pi s'' / \lambda)\langle L^0 \rangle$ and
  its closed form for an ice cube in the intermediate refractive regime (Eq. (12)).

## Source correspondence
- `arXiv:2107.05308v1` (Phys. Rev. A 103, L031502, 2021), Main text lines 281–287 (Eq. (12))
  and Sec. S.IX (`Absorption in a low scattering sample`, lines 726–810, Eqs. (48)–(57) and
  display (A1)).

## Formalization Notes
- None.
-/

namespace Papers.arxiv_2107_05308

open Real Set MeasureTheory Filter Topology intervalIntegral

public section

/-- Beer–Lambert optical absorption fraction (Eq. (48))
$A = 1 - \int_0^\infty e^{-\alpha_a L} p(L)\,\mathrm{d}L$ for a path-length density
$p : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ and absorption coefficient $\alpha_a$. -/
noncomputable def beerLambertAbsorption (αa : ℝ) (p : ℝ → ℝ) : ℝ :=
  1 - ∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * p L

@[simp]
lemma beerLambertAbsorption_apply (αa : ℝ) (p : ℝ → ℝ) :
    beerLambertAbsorption αa p = 1 - ∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * p L := by rfl

/-- Zero absorption at $\alpha_a = 0$ for any normalized density
$\int_0^\infty p(L)\,\mathrm{d}L = 1$. -/
theorem beerLambertAbsorption_zero {p : ℝ → ℝ} (hp : ∫ L in Ici (0 : ℝ), p L = 1) :
    beerLambertAbsorption 0 p = 0 := by
  rw [beerLambertAbsorption_apply]
  simp [hp]

/-- Pointwise quadratic Taylor bounds for $1 - e^{-u}$ on $u \ge 0$:
$u - u^2 / 2 \le 1 - e^{-u} \le u$. -/
theorem exp_neg_one_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  have hupper : 1 - Real.exp (-u) ≤ u := by
    have h1 := Real.add_one_le_exp (-u)
    linarith
  have hlower : u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by
    let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
    let g' : ℝ → ℝ := fun t ↦ -1 + t + Real.exp (-t)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt g (g' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) t :=
        (hasDerivAt_const t 1).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((1 * t + t * 1) / 2) t := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        have heq : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ (x * x) / 2 := by
          ext x; ring
        rw [heq]
        exact hsq.div_const 2
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      convert (h1.add h2).sub h3 using 1
      dsimp only [g']
      ring
    have hint : ∫ t in (0 : ℝ)..u, g' t = g u - g 0 :=
      integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hg0 : g 0 = 0 := by simp [g]
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..u, g' t := by
      refine integral_nonneg hu fun t _ ↦ ?_
      dsimp only [g']
      have hexp := Real.add_one_le_exp (-t)
      linarith
    have hgu : 0 ≤ g u := by linarith
    dsimp only [g] at hgu
    linarith
  exact ⟨hlower, hupper⟩

/-- Exact low-absorption Taylor bounds (Eq. (49)): for a nonnegative normalized path-length
density $p$ on $[0, \infty)$ with finite first moment $\langle L \rangle = \int_0^\infty L p(L)$
and second moment $\langle L^2 \rangle = \int_0^\infty L^2 p(L)$, and $\alpha_a \ge 0$,
$\alpha_a \langle L \rangle - \frac{1}{2}\alpha_a^2 \langle L^2 \rangle \le A(\alpha_a)
  \le \alpha_a \langle L \rangle$. -/
theorem beerLambertAbsorption_taylor_bounds {αa : ℝ} (hα : 0 ≤ αa) {p : ℝ → ℝ}
    (hp_nonneg : ∀ L ∈ Ici (0 : ℝ), 0 ≤ p L)
    (hp_int : IntegrableOn p (Ici 0))
    (hp_norm : ∫ L in Ici (0 : ℝ), p L = 1)
    (hp_L1 : IntegrableOn (fun L ↦ L * p L) (Ici 0))
    (hp_L2 : IntegrableOn (fun L ↦ L ^ 2 * p L) (Ici 0)) :
    αa * (∫ L in Ici (0 : ℝ), L * p L) -
        (αa ^ 2 / 2) * (∫ L in Ici (0 : ℝ), L ^ 2 * p L) ≤
      beerLambertAbsorption αa p ∧
    beerLambertAbsorption αa p ≤ αa * (∫ L in Ici (0 : ℝ), L * p L) := by
  have hexp_int : IntegrableOn (fun L ↦ Real.exp (-αa * L) * p L) (Ici 0) := by
    have hmeas : AEStronglyMeasurable (fun L ↦ Real.exp (-αa * L) * p L)
        (volume.restrict (Ici 0)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hp_int.aestronglyMeasurable
    refine hp_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with L (hL : 0 ≤ L)
    have hexp_pos : 0 ≤ Real.exp (-αa * L) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-αa * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg hexp_pos (hp_nonneg L hL))]
    exact mul_le_of_le_one_left (hp_nonneg L hL) hexp_le
  have hdiff_eq : beerLambertAbsorption αa p =
      ∫ L in Ici (0 : ℝ), (1 - Real.exp (-αa * L)) * p L := by
    have heq_sub : ∫ L in Ici (0 : ℝ), (1 - Real.exp (-αa * L)) * p L =
        (∫ L in Ici (0 : ℝ), p L) - ∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * p L := by
      rw [← integral_sub hp_int hexp_int]
      refine setIntegral_congr_fun measurableSet_Ici fun L _ ↦ ?_
      ring
    rw [heq_sub, hp_norm, beerLambertAbsorption_apply]
  rw [hdiff_eq]
  have hub_int : IntegrableOn (fun L ↦ αa * (L * p L)) (Ici 0) := hp_L1.const_mul αa
  have hlb_int : IntegrableOn (fun L ↦ αa * (L * p L) - (αa ^ 2 / 2) * (L ^ 2 * p L)) (Ici 0) :=
    hub_int.sub (hp_L2.const_mul (αa ^ 2 / 2))
  have hmid_int : IntegrableOn (fun L ↦ (1 - Real.exp (-αa * L)) * p L) (Ici 0) := by
    have heq : (fun L ↦ (1 - Real.exp (-αa * L)) * p L) =
        fun L ↦ p L - Real.exp (-αa * L) * p L := by ext L; ring
    rw [heq]
    exact hp_int.sub hexp_int
  constructor
  · have hle : ∫ L in Ici (0 : ℝ), (αa * (L * p L) - (αa ^ 2 / 2) * (L ^ 2 * p L)) ≤
        ∫ L in Ici (0 : ℝ), (1 - Real.exp (-αa * L)) * p L := by
      refine setIntegral_mono_on hlb_int hmid_int measurableSet_Ici fun L hL ↦ ?_
      have hu : 0 ≤ αa * L := mul_nonneg hα hL
      have hb := (exp_neg_one_sub_bounds hu).1
      have hrew : αa * (L * p L) - (αa ^ 2 / 2) * (L ^ 2 * p L) =
          (αa * L - (αa * L) ^ 2 / 2) * p L := by ring
      rw [hrew]
      have hneg_eq : -(αa * L) = -αa * L := by ring
      rw [hneg_eq] at hb
      exact mul_le_mul_of_nonneg_right hb (hp_nonneg L hL)
    rwa [integral_sub hub_int (hp_L2.const_mul (αa ^ 2 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle
  · have hle : ∫ L in Ici (0 : ℝ), (1 - Real.exp (-αa * L)) * p L ≤
        ∫ L in Ici (0 : ℝ), αa * (L * p L) := by
      refine setIntegral_mono_on hmid_int hub_int measurableSet_Ici fun L hL ↦ ?_
      have hu : 0 ≤ αa * L := mul_nonneg hα hL
      have hb := (exp_neg_one_sub_bounds hu).2
      have hneg_eq : -(αa * L) = -αa * L := by ring
      rw [hneg_eq] at hb
      have hrew : αa * (L * p L) = (αa * L) * p L := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hb (hp_nonneg L hL)
    rwa [MeasureTheory.integral_const_mul] at hle

/-- Low-scattering probability $P_0' = \bar{T}_{12} - \alpha_s \langle L_0 \rangle$ of entering
and exiting without scattering (Eq. (51), first row). -/
def lowScatteringUnscatteredProb (Tbar αs L₀ : ℝ) : ℝ := Tbar - αs * L₀

@[simp]
lemma lowScatteringUnscatteredProb_apply (Tbar αs L₀ : ℝ) :
    lowScatteringUnscatteredProb Tbar αs L₀ = Tbar - αs * L₀ := by rfl

/-- Low-scattering probability $P_S' = (1 - P_T)\alpha_s \langle L_0 \rangle$ of entering,
scattering into a non-trapped trajectory, and exiting (Eq. (51), second row). -/
def lowScatteringFreeScatteredProb (PT αs L₀ : ℝ) : ℝ := (1 - PT) * αs * L₀

@[simp]
lemma lowScatteringFreeScatteredProb_apply (PT αs L₀ : ℝ) :
    lowScatteringFreeScatteredProb PT αs L₀ = (1 - PT) * αs * L₀ := by rfl

/-- Low-scattering probability $P_T' = \alpha_s \langle L_0 \rangle P_T$ of entering and
scattering into a trapped trajectory (Eq. (51), third row). -/
def lowScatteringTrappedProb (PT αs L₀ : ℝ) : ℝ := αs * L₀ * PT

@[simp]
lemma lowScatteringTrappedProb_apply (PT αs L₀ : ℝ) :
    lowScatteringTrappedProb PT αs L₀ = αs * L₀ * PT := by rfl

/-- Normalization of the four-channel low-scattering probability partition (Eq. (52)):
$\bar{R}_{12} + P_0' + P_S' + P_T' = 1$ whenever $\bar{R}_{12} = 1 - \bar{T}_{12}$. -/
theorem lowScatteringProbability_partition {Rbar Tbar PT αs L₀ : ℝ}
    (hR : Rbar = 1 - Tbar) :
    Rbar + lowScatteringUnscatteredProb Tbar αs L₀ +
      lowScatteringFreeScatteredProb PT αs L₀ +
      lowScatteringTrappedProb PT αs L₀ = 1 := by
  simp only [lowScatteringUnscatteredProb_apply, lowScatteringFreeScatteredProb_apply,
    lowScatteringTrappedProb_apply, hR]
  ring

/-- Four-channel decomposed absorption $A = P_0' A_0 + P_S' A_S + P_T' A_T$ (Eq. (53)),
where externally reflected rays ($L = 0$, weight $\bar{R}_{12}$) have $1 - e^0 = 0$ absorption. -/
def decomposedAbsorption (P₀' PS' PT' A₀ AS AT : ℝ) : ℝ :=
  P₀' * A₀ + PS' * AS + PT' * AT

@[simp]
lemma decomposedAbsorption_apply (P₀' PS' PT' A₀ AS AT : ℝ) :
    decomposedAbsorption P₀' PS' PT' A₀ AS AT = P₀' * A₀ + PS' * AS + PT' * AT := by rfl

/-- Derivation of Eq. (53) from Eq. (50) and Eq. (54): for a positive-path mixture density
$p_{>0}(L) = P_0' p_0(L) + P_S' p_S(L) + P_T' p_T(L)$ paired with a point mass
$\bar{R}_{12}\delta_0$ at $L = 0$ satisfying $\bar{R}_{12} + P_0' + P_S' + P_T' = 1$, the total
Beer–Lambert absorption
$1 - \left(\bar{R}_{12} e^0 + \int_0^\infty e^{-\alpha_a L} p_{>0}(L)\,\mathrm{d}L\right)$ equals
$P_0' A_0 + P_S' A_S + P_T' A_T$. -/
theorem beerLambertAbsorption_mixture_decomposition
    {Rbar P₀' PS' PT' αa : ℝ} {p₀ pS pT : ℝ → ℝ}
    (hpart : Rbar + P₀' + PS' + PT' = 1)
    (hp₀ : IntegrableOn (fun L ↦ Real.exp (-αa * L) * p₀ L) (Ici 0))
    (hpS : IntegrableOn (fun L ↦ Real.exp (-αa * L) * pS L) (Ici 0))
    (hpT : IntegrableOn (fun L ↦ Real.exp (-αa * L) * pT L) (Ici 0)) :
    1 - (Rbar * Real.exp (-αa * 0) +
        ∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * (P₀' * p₀ L + PS' * pS L + PT' * pT L)) =
      decomposedAbsorption P₀' PS' PT'
        (beerLambertAbsorption αa p₀)
        (beerLambertAbsorption αa pS)
        (beerLambertAbsorption αa pT) := by
  have hint :
      ∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * (P₀' * p₀ L + PS' * pS L + PT' * pT L) =
        P₀' * (∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * p₀ L) +
          PS' * (∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * pS L) +
          PT' * (∫ L in Ici (0 : ℝ), Real.exp (-αa * L) * pT L) := by
    have hf₁ : IntegrableOn (fun L ↦ P₀' * (Real.exp (-αa * L) * p₀ L)) (Ici 0) :=
      hp₀.const_mul P₀'
    have hf₂ : IntegrableOn (fun L ↦ PS' * (Real.exp (-αa * L) * pS L)) (Ici 0) :=
      hpS.const_mul PS'
    have hf₃ : IntegrableOn (fun L ↦ PT' * (Real.exp (-αa * L) * pT L)) (Ici 0) :=
      hpT.const_mul PT'
    have hf₁₂ : IntegrableOn
        (fun L ↦ P₀' * (Real.exp (-αa * L) * p₀ L) + PS' * (Real.exp (-αa * L) * pS L)) (Ici 0) :=
      hf₁.add hf₂
    have heq : ∀ L : ℝ, Real.exp (-αa * L) * (P₀' * p₀ L + PS' * pS L + PT' * pT L) =
        (P₀' * (Real.exp (-αa * L) * p₀ L) + PS' * (Real.exp (-αa * L) * pS L)) +
          PT' * (Real.exp (-αa * L) * pT L) := fun L ↦ by ring
    simp_rw [heq]
    rw [integral_add hf₁₂ hf₃, integral_add hf₁ hf₂,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  rw [hint]
  simp only [mul_zero, Real.exp_zero, mul_one, decomposedAbsorption_apply,
    beerLambertAbsorption_apply]
  linarith

/-- Full low-absorption, lower-scattering approximation (Eq. (57)):
$(1 - \alpha_s \langle L_0 \rangle / \bar{T}_{12}) \alpha_a \langle L_0 \rangle
  + (1 - P_T)\alpha_s \langle L_0 \rangle \alpha_a (\langle L_S \rangle / \bar{T}_{12})
  + \alpha_s \langle L_0 \rangle P_T$. -/
noncomputable def lowScatteringAbsorptionApprox (Tbar αa αs L₀ LS PT : ℝ) : ℝ :=
  (1 - αs * L₀ / Tbar) * (αa * L₀) +
    (1 - PT) * αs * L₀ * αa * (LS / Tbar) +
    αs * L₀ * PT

@[simp]
lemma lowScatteringAbsorptionApprox_apply (Tbar αa αs L₀ LS PT : ℝ) :
    lowScatteringAbsorptionApprox Tbar αa αs L₀ LS PT =
      (1 - αs * L₀ / Tbar) * (αa * L₀) +
        (1 - PT) * αs * L₀ * αa * (LS / Tbar) +
        αs * L₀ * PT := by rfl

/-- First-order low-absorption, lower-scattering expression (Sec. S.IX unnumbered display at line
803, labelled `\label{A1}`):
$A \approx \alpha_a \langle L_0 \rangle + \alpha_s \langle L_0 \rangle P_T$. -/
def lowScatteringAbsorptionFirstOrder (αa αs L₀ PT : ℝ) : ℝ :=
  αa * L₀ + αs * L₀ * PT

@[simp]
lemma lowScatteringAbsorptionFirstOrder_apply (αa αs L₀ PT : ℝ) :
    lowScatteringAbsorptionFirstOrder αa αs L₀ PT = αa * L₀ + αs * L₀ * PT := by rfl

/-- Substituting $A_0 = \alpha_a \langle L_0 \rangle / \bar{T}_{12}$,
$A_S = \alpha_a \langle L_S \rangle / \bar{T}_{12}$ (Eq. (55)), and $A_T = 1$ (Eq. (56)) into the
four-channel decomposition (Eq. (53)) yields Eq. (57) (`lowScatteringAbsorptionApprox`) whenever
$\bar{T}_{12} \ne 0$. -/
theorem decomposedAbsorption_eq_lowScatteringApprox
    {Tbar αa αs L₀ LS PT : ℝ} (hT : Tbar ≠ 0) :
    decomposedAbsorption
      (lowScatteringUnscatteredProb Tbar αs L₀)
      (lowScatteringFreeScatteredProb PT αs L₀)
      (lowScatteringTrappedProb PT αs L₀)
      (αa * (L₀ / Tbar))
      (αa * (LS / Tbar))
      1 = lowScatteringAbsorptionApprox Tbar αa αs L₀ LS PT := by
  simp only [decomposedAbsorption_apply, lowScatteringUnscatteredProb_apply,
    lowScatteringFreeScatteredProb_apply, lowScatteringTrappedProb_apply,
    lowScatteringAbsorptionApprox_apply]
  field_simp [hT]

/-- Exact second-order remainder between Eq. (57) and display `(A1)` (line 803): the omitted
terms factor out $\alpha_a \alpha_s$ as $(\alpha_a \alpha_s) \frac{\langle L_0 \rangle}
{\bar{T}_{12}}((1 - P_T)\langle L_S \rangle - \langle L_0 \rangle)$. -/
theorem lowScatteringAbsorptionApprox_sub_firstOrder
    (Tbar αa αs L₀ LS PT : ℝ) :
    lowScatteringAbsorptionApprox Tbar αa αs L₀ LS PT -
      lowScatteringAbsorptionFirstOrder αa αs L₀ PT =
      (αa * αs) * (L₀ / Tbar) * ((1 - PT) * LS - L₀) := by
  simp only [lowScatteringAbsorptionApprox_apply, lowScatteringAbsorptionFirstOrder_apply]
  ring

/-- Dominant-absorption limit ($\alpha_s \to 0$ at fixed $\alpha_a > 0$): both Eq. (57) and
display `(A1)` converge to $\alpha_a \langle L_0 \rangle$, demonstrating that the zero-scattering
mean path length governs optical absorption whenever residual scattering is negligible
compared to absorption. -/
theorem tendsto_lowScatteringAbsorption_zero_scattering
    (Tbar αa L₀ LS PT : ℝ) :
    Tendsto (fun αs ↦ lowScatteringAbsorptionApprox Tbar αa αs L₀ LS PT)
      (𝓝 0) (𝓝 (αa * L₀)) ∧
    Tendsto (fun αs ↦ lowScatteringAbsorptionFirstOrder αa αs L₀ PT)
      (𝓝 0) (𝓝 (αa * L₀)) := by
  constructor
  · have hcont : Continuous (fun αs : ℝ ↦
        lowScatteringAbsorptionApprox Tbar αa αs L₀ LS PT) := by
      simp only [lowScatteringAbsorptionApprox_apply]
      fun_prop
    simpa [lowScatteringAbsorptionApprox_apply] using hcont.tendsto 0
  · have hcont : Continuous (fun αs : ℝ ↦
        lowScatteringAbsorptionFirstOrder αa αs L₀ PT) := by
      simp only [lowScatteringAbsorptionFirstOrder_apply]
      fun_prop
    simpa [lowScatteringAbsorptionFirstOrder_apply] using hcont.tendsto 0

/-- Orientation-averaged geometric-optics absorption cross-section
$\langle C_{\mathrm{abs}} \rangle = (4\pi s'' / \lambda) \langle L^0 \rangle$ for a weakly
absorbing particle with complex relative refractive index $s' + i s''$ at wavelength $\lambda$
(Main text Eq. (12), first line). -/
noncomputable def weaklyAbsorbingCrossSection (sIm wavelength L₀ : ℝ) : ℝ :=
  (4 * Real.pi * sIm / wavelength) * L₀

@[simp]
lemma weaklyAbsorbingCrossSection_apply (sIm wavelength L₀ : ℝ) :
    weaklyAbsorbingCrossSection sIm wavelength L₀ =
      (4 * Real.pi * sIm / wavelength) * L₀ := by rfl

/-- Closed-form geometric-optics absorption cross-section for a weakly absorbing cube of side $a$
in the intermediate refractive regime $\sqrt{3/2} < s' < \sqrt{2}$ (such as ice with $s' = 1.3$):
$\langle C_{\mathrm{abs}} \rangle = \frac{16 a s'^2 s''}{\lambda}
  \left(\arcsin(s'^2 - 1) - \sqrt{1 - 1/s'^2}\,\arcsin(2 s'^2 - 3)\right)$
(Main text Eq. (12), second line). -/
noncomputable def weaklyAbsorbingCubeCrossSection (a sRe sIm wavelength : ℝ) : ℝ :=
  (16 * a * sRe ^ 2 * sIm / wavelength) *
    (Real.arcsin (sRe ^ 2 - 1) -
      Real.sqrt (1 - 1 / sRe ^ 2) * Real.arcsin (2 * sRe ^ 2 - 3))

@[simp]
lemma weaklyAbsorbingCubeCrossSection_apply (a sRe sIm wavelength : ℝ) :
    weaklyAbsorbingCubeCrossSection a sRe sIm wavelength =
      (16 * a * sRe ^ 2 * sIm / wavelength) *
        (Real.arcsin (sRe ^ 2 - 1) -
          Real.sqrt (1 - 1 / sRe ^ 2) * Real.arcsin (2 * sRe ^ 2 - 3)) := by rfl

/-- Substituting the intermediate-regime cube mean path length
$\langle L^0_{\mathrm{cube}}(s') \rangle = \frac{4 a s'^2}{\pi}\left(\arcsin(s'^2 - 1) -
\sqrt{1 - 1/s'^2}\,\arcsin(2 s'^2 - 3)\right)$ into `weaklyAbsorbingCrossSection` cancels $\pi$
and yields `weaklyAbsorbingCubeCrossSection` (Main text Eq. (12)). -/
theorem weaklyAbsorbingCrossSection_cube_intermediate (a sRe sIm wavelength : ℝ) :
    weaklyAbsorbingCrossSection sIm wavelength
      ((4 * a * sRe ^ 2 / Real.pi) *
        (Real.arcsin (sRe ^ 2 - 1) -
          Real.sqrt (1 - 1 / sRe ^ 2) * Real.arcsin (2 * sRe ^ 2 - 3))) =
      weaklyAbsorbingCubeCrossSection a sRe sIm wavelength := by
  simp only [weaklyAbsorbingCrossSection_apply, weaklyAbsorbingCubeCrossSection_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Connecting the geometric-optics absorption cross-section directly to
`cubeZeroScatteringMeanPath` in the intermediate refractive regime $\sqrt{3/2} < s' < \sqrt{2}$
(Main text Eq. (12)). -/
theorem weaklyAbsorbingCrossSection_cube_eq {a sRe sIm wavelength : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < sRe) (hs_hi : sRe < Real.sqrt 2) :
    weaklyAbsorbingCrossSection sIm wavelength (cubeZeroScatteringMeanPath a sRe) =
      weaklyAbsorbingCubeCrossSection a sRe sIm wavelength := by
  rw [cubeZeroScatteringMeanPath_intermediate hs_lo hs_hi]
  exact weaklyAbsorbingCrossSection_cube_intermediate a sRe sIm wavelength

/-- Verification that the paper's benchmark refractive index $s' = 1.3$ for ice at
$\lambda = 1\,\mu\mathrm{m}$ lies strictly inside the intermediate cube regime
$(\sqrt{3/2}, \sqrt{2})$. -/
theorem ice_refractive_index_mem_intermediate_regime :
    Real.sqrt (3 / 2) < (1.3 : ℝ) ∧ (1.3 : ℝ) < Real.sqrt 2 := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num

end

end Papers.arxiv_2107_05308
