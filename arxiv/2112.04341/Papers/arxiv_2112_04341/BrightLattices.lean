module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. G. Bostrem, E. G. Ekomasov, J. Kishine,
   A. S. Ovchinnikov, V. E. Sinitsyn, "Dark discrete breather modes in monoaxial chiral
   helimagnet with easy-plane anisotropy", arXiv:2112.04341 (v1),
   https://arxiv.org/abs/2112.04341, DOI: https://doi.org/10.1103/PhysRevB.104.214420. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04341.Duffing
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Bright Breather Lattice Solutions of the Duffing Equation

This module formalizes the two families of periodic **bright breather lattice** solutions of the
Duffing equation `ψ'' - α ψ + β ψ³ = 0` (`α > 0`, `β > 0`) from Sec. II and Sec. III of
`arXiv:2112.04341v1`:

1. Type 1 (`c > 0`): expressed via `jacobiCn`
   with modulus `κ² = (α + √(α² + 2 β c)) / (2 √(α² + 2 β c)) ∈ (1/2, 1)` and period
   `L_b^(+) = 4 K(κ) (α² + 2 β c)^(-1/4)`.
2. Type 2 (`-α² / (2 β) < c < 0`): expressed via `jacobiDn⁻¹` with modulus
   `κ² = 2 √(α² / β² + 2 c / β) / (α / β + √(α² / β² + 2 c / β)) ∈ (0, 1)` and period
   `L_b^(-) = √8 K(κ) (α + √(α² + 2 β c))^(-1/2)`.

We prove that both satisfy `SolvesDuffing α β`, conserve exact first integral `c`, attain their
stated periods and extrema (`ψ_min / ψ_max = dn K = √(1 - κ²)`), satisfy the smallness condition
`|ψ| < 1 ↔ 2 α < β ∧ c < β / 2 - α`, and converge pointwise as `c → 0±` to `singleBrightBreather`
and `0` respectively.

## Source correspondence

* `DarkBreathers.tex`: Sec. II, Sec. III (fit identities for type-2 bright
  breathers).

## Formalization notes

* `DarkBreathers.tex:155` states `c > -α² / (2 β²)` for type-2 bright modes; the sharp positivity
  condition for the radicand `α² / β² + 2 c / β` is `c > -α² / (2 β)`.
* `DarkBreathers.tex:347` writes `dn K = 1 - κ²`; the exact identity is `dn K = √(1 - κ²)`.
-/

public section

namespace Papers.arxiv_2112_04341

open Filter Real TauCeti.Real Topology

/-! ### Type-1 Bright Breather Lattice (`cn`, `c > 0`) -/

/-- Elliptic modulus `κ₁(α, β, c)` for the type-1 bright breather lattice:
`κ₁² = (α + √(α² + 2 β c)) / (2 √(α² + 2 β c))`. -/
noncomputable def brightOneModulus (α β c : ℝ) : ℝ :=
  √((α + √(α ^ 2 + 2 * β * c)) / (2 * √(α ^ 2 + 2 * β * c)))

theorem brightOneModulus_def (α β c : ℝ) :
    brightOneModulus α β c =
      √((α + √(α ^ 2 + 2 * β * c)) / (2 * √(α ^ 2 + 2 * β * c))) := by rfl

/-- Amplitude `A₁(α, β, c) = √(√(2 c / β + α² / β²) + α / β)` of `\label{BL1}`. -/
noncomputable def brightOneAmp (α β c : ℝ) : ℝ :=
  √(√(2 * c / β + α ^ 2 / β ^ 2) + α / β)

theorem brightOneAmp_def (α β c : ℝ) :
    brightOneAmp α β c = √(√(2 * c / β + α ^ 2 / β ^ 2) + α / β) := by rfl

/-- Spatial period `L_b^(+) = 4 K(κ) (α² + 2 β c)^(-1/4)` of `\label{BL1}`. -/
noncomputable def brightOnePeriod (α β c : ℝ) : ℝ :=
  4 * legendreK (brightOneModulus α β c) * (α ^ 2 + 2 * β * c) ^ (-(1 : ℝ) / 4)

theorem brightOnePeriod_def (α β c : ℝ) :
    brightOnePeriod α β c =
      4 * legendreK (brightOneModulus α β c) * (α ^ 2 + 2 * β * c) ^ (-(1 : ℝ) / 4) := by rfl

/-- Type-1 bright breather lattice solution:
`ψ_b^(+)(z) = A₁ cn((4 K / L_b^(+)) (z - z₀), κ₁)`. -/
noncomputable def brightLatticeOne (α β c z0 z : ℝ) : ℝ :=
  brightOneAmp α β c *
    jacobiCn (brightOneModulus α β c)
      ((4 * legendreK (brightOneModulus α β c) / brightOnePeriod α β c) * (z - z0))

theorem brightLatticeOne_def (α β c z0 z : ℝ) :
    brightLatticeOne α β c z0 z =
      brightOneAmp α β c *
        jacobiCn (brightOneModulus α β c)
          ((4 * legendreK (brightOneModulus α β c) / brightOnePeriod α β c) * (z - z0)) := by
  rfl

lemma brightOneModulus_sq_bounds {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    1 / 2 < brightOneModulus α β c ^ 2 ∧ brightOneModulus α β c ^ 2 < 1 := by
  set R := √(α ^ 2 + 2 * β * c)
  have hR_gt : α < R := by
    rw [← Real.sqrt_sq hα.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) (by nlinarith)
  have hR_pos : 0 < R := hα.trans hR_gt
  have hnonneg : 0 ≤ (α + R) / (2 * R) := by positivity
  have hsq : brightOneModulus α β c ^ 2 = (α + R) / (2 * R) := by
    rw [brightOneModulus_def, Real.sq_sqrt hnonneg]
  rw [hsq]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith

lemma brightOneModulus_pos {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    0 < brightOneModulus α β c := by
  have h := (brightOneModulus_sq_bounds hα hβ hc).1
  have h0 : 0 ≤ brightOneModulus α β c := Real.sqrt_nonneg _
  rcases h0.eq_or_lt with hzero | hpos
  · linarith [hzero ▸ h]
  · exact hpos

lemma brightOneAmp_sq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    brightOneAmp α β c ^ 2 = (α + √(α ^ 2 + 2 * β * c)) / β := by
  have hR_eq : √(2 * c / β + α ^ 2 / β ^ 2) = √(α ^ 2 + 2 * β * c) / β := by
    have hid : 2 * c / β + α ^ 2 / β ^ 2 = (α ^ 2 + 2 * β * c) / β ^ 2 := by
      field_simp [hβ.ne']; ring
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hβ.le]
  rw [brightOneAmp_def, hR_eq, ← add_div, add_comm (√(α ^ 2 + 2 * β * c)) α]
  exact Real.sq_sqrt (by positivity)

lemma brightOneFreq_eq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    4 * legendreK (brightOneModulus α β c) / brightOnePeriod α β c =
      √(√(α ^ 2 + 2 * β * c)) := by
  have hk := (brightOneModulus_sq_bounds hα hβ hc).2
  have hK : legendreK (brightOneModulus α β c) ≠ 0 := (legendreK_pos hk).ne'
  have hD : 0 < α ^ 2 + 2 * β * c := by positivity
  have hrpow : (α ^ 2 + 2 * β * c) ^ (-(1 : ℝ) / 4) = (√(√(α ^ 2 + 2 * β * c)))⁻¹ := by
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hD.le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]
    norm_num
  rw [brightOnePeriod_def, hrpow, mul_assoc]
  field_simp [hK]

lemma brightOnePeriod_pos {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    0 < brightOnePeriod α β c := by
  have hk := (brightOneModulus_sq_bounds hα hβ hc).2
  have hK := legendreK_pos hk
  have hD : 0 < α ^ 2 + 2 * β * c := by positivity
  rw [brightOnePeriod_def]
  exact mul_pos (mul_pos (by norm_num) hK) (Real.rpow_pos_of_pos hD _)

/-- The type-1 bright breather lattice solves `ψ'' - α ψ + β ψ³ = 0`, has
period `brightOnePeriod α β c`, and has conserved first integral `c`. -/
theorem solvesDuffing_brightLatticeOne {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (z0 : ℝ) : SolvesDuffing α β (brightLatticeOne α β c z0) := by
  set κ := brightOneModulus α β c
  set A := brightOneAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  set w := √R
  have hk : κ ^ 2 < 1 := (brightOneModulus_sq_bounds hα hβ hc).2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hfn :
      brightLatticeOne α β c z0 = fun z ↦ A * jacobiCn κ (w * (z - z0)) := by
    ext z
    rw [brightLatticeOne_def, brightOneFreq_eq hα hβ hc]
  rw [hfn]
  have hw2 : w ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hk2 : κ ^ 2 = (α + R) / (2 * R) := by
    dsimp [κ]; rw [brightOneModulus_def, Real.sq_sqrt (by positivity)]
  have hA2 : A ^ 2 = (α + R) / β := brightOneAmp_sq hα hβ hc
  refine solvesDuffing_of_hasDerivAt
    (ψ' := fun z ↦ -A * w * jacobiSn κ (w * (z - z0)) * jacobiDn κ (w * (z - z0)))
    (fun z ↦ ?_) (fun z ↦ ?_)
  · have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    have hd := ((hasDerivAt_jacobiCn hk (w * (z - z0))).comp z hlin).const_mul A
    refine hd.congr_deriv ?_
    ring
  · set u := w * (z - z0)
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    have hsn := (hasDerivAt_jacobiSn hk u).comp z hlin
    have hdn := (hasDerivAt_jacobiDn hk u).comp z hlin
    have hprod := (hsn.mul hdn).const_mul (-A * w)
    refine (hprod.congr_of_eventuallyEq (.of_forall fun t ↦ by
      dsimp [Function.comp_def]; ring)).congr_deriv ?_
    have hdn2 : jacobiDn κ u ^ 2 = 1 - κ ^ 2 * jacobiSn κ u ^ 2 := jacobiDn_sq hk.le u
    have hsn2 : jacobiSn κ u ^ 2 = 1 - jacobiCn κ u ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq κ u]
    have hc1 : w ^ 2 * (2 * κ ^ 2 - 1) = α := by
      rw [hw2, hk2]; field_simp [hR_pos.ne']; ring
    have hc2 : 2 * w ^ 2 * κ ^ 2 = β * A ^ 2 := by
      rw [hw2, hk2, hA2]; field_simp [hR_pos.ne', hβ.ne']
    calc
      (-A * w) * ((jacobiCn κ u * jacobiDn κ u * w) * jacobiDn κ u +
          jacobiSn κ u * (-κ ^ 2 * jacobiSn κ u * jacobiCn κ u * w))
        = -A * w ^ 2 * jacobiCn κ u * (jacobiDn κ u ^ 2 - κ ^ 2 * jacobiSn κ u ^ 2) := by ring
      _ = -A * w ^ 2 * jacobiCn κ u * (1 - 2 * κ ^ 2 * (1 - jacobiCn κ u ^ 2)) := by
            rw [hdn2, hsn2]; ring
      _ = (w ^ 2 * (2 * κ ^ 2 - 1)) * (A * jacobiCn κ u) -
            (2 * w ^ 2 * κ ^ 2) * A * jacobiCn κ u ^ 3 := by ring
      _ = α * (A * jacobiCn κ u) - (β * A ^ 2) * A * jacobiCn κ u ^ 3 := by rw [hc1, hc2]
      _ = α * (A * jacobiCn κ u) - β * (A * jacobiCn κ u) ^ 3 := by ring

theorem periodic_brightLatticeOne {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (z0 : ℝ) : Function.Periodic (brightLatticeOne α β c z0) (brightOnePeriod α β c) := by
  intro z
  have hk : brightOneModulus α β c ^ 2 < 1 := (brightOneModulus_sq_bounds hα hβ hc).2
  have hL : brightOnePeriod α β c ≠ 0 := (brightOnePeriod_pos hα hβ hc).ne'
  rw [brightLatticeOne_def, brightLatticeOne_def]
  have harg :
      (4 * legendreK (brightOneModulus α β c) / brightOnePeriod α β c) *
          (z + brightOnePeriod α β c - z0) =
        (4 * legendreK (brightOneModulus α β c) / brightOnePeriod α β c) * (z - z0) +
          4 * legendreK (brightOneModulus α β c) := by
    field_simp [hL]; ring
  rw [harg, jacobiCn_periodic hk]

theorem duffingFirstIntegral_brightLatticeOne {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < c) (z0 z : ℝ) :
    duffingFirstIntegral α β (brightLatticeOne α β c z0) z = c := by
  rw [duffingFirstIntegral_const (solvesDuffing_brightLatticeOne hα hβ hc z0) z z0]
  set κ := brightOneModulus α β c
  set A := brightOneAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  have hk : κ ^ 2 < 1 := (brightOneModulus_sq_bounds hα hβ hc).2
  have hderiv0 : deriv (brightLatticeOne α β c z0) z0 = 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ √R * (t - z0)) √R z0 := by
      simpa using ((hasDerivAt_id z0).sub_const z0).const_mul (√R)
    have hfn : brightLatticeOne α β c z0 = fun t ↦ A * jacobiCn κ (√R * (t - z0)) := by
      ext t; rw [brightLatticeOne_def, brightOneFreq_eq hα hβ hc]
    have hd := ((hasDerivAt_jacobiCn hk (√R * (z0 - z0))).comp z0 hlin).const_mul A
    have hd' : HasDerivAt (brightLatticeOne α β c z0)
        (A * (-jacobiSn κ (√R * (z0 - z0)) * jacobiDn κ (√R * (z0 - z0)) * √R)) z0 :=
      hd.congr_of_eventuallyEq (.of_forall fun t ↦ by
        dsimp [Function.comp_def]; rw [hfn])
    rw [hd'.deriv]
    simp [sub_self, jacobiSn_zero]
  have hval0 : brightLatticeOne α β c z0 z0 = A := by
    simp [brightLatticeOne_def, A]
  rw [duffingFirstIntegral_def, hderiv0, hval0]
  have hA2 : A ^ 2 = (α + R) / β := brightOneAmp_sq hα hβ hc
  have hR2 : R ^ 2 = α ^ 2 + 2 * β * c := Real.sq_sqrt (by positivity)
  calc
    0 ^ 2 - α * A ^ 2 + β / 2 * A ^ 4 = A ^ 2 * (β / 2 * A ^ 2 - α) := by ring
    _ = ((α + R) / β) * (β / 2 * ((α + R) / β) - α) := by rw [hA2]
    _ = (R ^ 2 - α ^ 2) / (2 * β) := by field_simp [hβ.ne']; ring
    _ = (2 * β * c) / (2 * β) := by rw [hR2]; ring
    _ = c := by field_simp [hβ.ne']

/-- Amplitude bound and smallness criterion for the type-1 bright breather
lattice: `|ψ_b^(+)(z)| ≤ A₁`, and `(∀ z, |ψ_b^(+)(z)| < 1) ↔ 2 α < β ∧ c < β / 2 - α`. -/
theorem abs_brightLatticeOne_lt_one_iff {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (z0 : ℝ) :
    (∀ z : ℝ, |brightLatticeOne α β c z0 z| < 1) ↔ 2 * α < β ∧ c < β / 2 - α := by
  have hA2 : brightOneAmp α β c ^ 2 = (α + √(α ^ 2 + 2 * β * c)) / β :=
    brightOneAmp_sq hα hβ hc
  have hA_nonneg : 0 ≤ brightOneAmp α β c := Real.sqrt_nonneg _
  have hA_lt : brightOneAmp α β c < 1 ↔ 2 * α < β ∧ c < β / 2 - α := by
    rw [brightOneAmp_def, Real.sqrt_lt' one_pos, one_pow]
    have hR2 : √(α ^ 2 + 2 * β * c) ^ 2 = α ^ 2 + 2 * β * c := Real.sq_sqrt (by positivity)
    have hR_gt : α < √(α ^ 2 + 2 * β * c) := by
      calc
        α = √(α ^ 2) := (Real.sqrt_sq hα.le).symm
        _ < √(α ^ 2 + 2 * β * c) := Real.sqrt_lt_sqrt (sq_nonneg α) (by nlinarith)
    have hid : √(2 * c / β + α ^ 2 / β ^ 2) + α / β = (α + √(α ^ 2 + 2 * β * c)) / β := by
      rw [← hA2, brightOneAmp_def, Real.sq_sqrt (by positivity)]
    rw [hid, div_lt_one hβ]
    constructor
    · intro h
      have h2 : 2 * α < β := by linarith
      have hlt : √(α ^ 2 + 2 * β * c) < β - α := by linarith
      have hsq : α ^ 2 + 2 * β * c < (β - α) ^ 2 := by
        rw [← hR2]
        exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      refine ⟨h2, ?_⟩
      nlinarith
    · rintro ⟨h2, hc_lt⟩
      have hpos : 0 < β - α := by linarith
      have hsq : √(α ^ 2 + 2 * β * c) ^ 2 < (β - α) ^ 2 := by
        rw [hR2]; nlinarith
      have hlt := lt_of_pow_lt_pow_left₀ 2 hpos.le hsq
      linarith
  constructor
  · intro hz
    have hz0 := hz z0
    simp only [brightLatticeOne_def, sub_self, mul_zero, jacobiCn_zero, mul_one,
      abs_of_nonneg hA_nonneg] at hz0
    exact hA_lt.mp hz0
  · intro hcond z
    have hA1 : brightOneAmp α β c < 1 := hA_lt.mpr hcond
    rw [brightLatticeOne_def, abs_mul, abs_of_nonneg hA_nonneg, jacobiCn_def]
    exact (mul_le_of_le_one_right hA_nonneg (abs_cos_le_one _)).trans_lt hA1

/-- Uniform-in-modulus `1`-Lipschitz property of `jacobiCn k` when `k ^ 2 < 1`. -/
private lemma abs_jacobiCn_sub_le {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    |jacobiCn k u - jacobiCn k v| ≤ |u - v| := by
  have hlip : LipschitzWith 1 (jacobiCn k) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_jacobiCn hk t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_jacobiCn hk t).deriv]
    have hsn : |jacobiSn k t| ≤ 1 := by rw [jacobiSn_def]; exact abs_sin_le_one _
    have hdn : |jacobiDn k t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [jacobiDn_nonneg k t], jacobiDn_le_one k t⟩
    have hnorm : ‖-jacobiSn k t * jacobiDn k t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc
        |jacobiSn k t| * |jacobiDn k t| ≤ 1 * 1 := mul_le_mul hsn hdn (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact_mod_cast hnorm
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hlip.dist_le_mul u v

/-- Hyperbolic limit as `c → 0⁺`: the type-1 bright breather lattice converges pointwise to
`singleBrightBreather α β z0 z`. -/
theorem tendsto_brightLatticeOne_nhdsGT_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z0 z : ℝ) :
    Tendsto (fun c ↦ brightLatticeOne α β c z0 z) (𝓝[>] 0)
      (𝓝 (singleBrightBreather α β z0 z)) := by
  have hR : Tendsto (fun c : ℝ ↦ √(α ^ 2 + 2 * β * c)) (𝓝[>] 0) (𝓝 α) := by
    have hcont : Continuous fun c : ℝ ↦ √(α ^ 2 + 2 * β * c) := by fun_prop
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sqrt_sq hα.le] using ht
  have hw : Tendsto (fun c : ℝ ↦ √(√(α ^ 2 + 2 * β * c))) (𝓝[>] 0) (𝓝 √α) :=
    (Real.continuous_sqrt.tendsto α).comp hR
  have hk : Tendsto (fun c : ℝ ↦ brightOneModulus α β c) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun c : ℝ ↦ brightOneModulus α β c) 0 := by
        have hfn_m :
            (fun c : ℝ ↦ brightOneModulus α β c) =
              fun c ↦ √((α + √(α ^ 2 + 2 * β * c)) / (2 * √(α ^ 2 + 2 * β * c))) :=
          funext fun c ↦ brightOneModulus_def α β c
        rw [hfn_m]
        refine ContinuousAt.sqrt ?_
        have hdenom : 2 * √(α ^ 2 + 2 * β * 0) ≠ 0 := by
          simp [Real.sqrt_sq hα.le, hα.ne']
        exact (ContinuousAt.add continuousAt_const
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt)).div
          (continuousAt_const.mul
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt)) hdenom
      have h0 : brightOneModulus α β 0 = 1 := by
        simp [brightOneModulus_def, Real.sqrt_sq hα.le, hα.ne', two_mul]
      rw [← h0]
      exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have hsq := (brightOneModulus_sq_bounds hα hβ hc).2
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hsq)
  have hA : Tendsto (fun c : ℝ ↦ brightOneAmp α β c) (𝓝[>] 0) (𝓝 √(2 * α / β)) := by
    have hlim : Tendsto (fun c : ℝ ↦ √((α + √(α ^ 2 + 2 * β * c)) / β)) (𝓝[>] 0)
        (𝓝 √(2 * α / β)) := by
      have hnum : Tendsto (fun c : ℝ ↦ (α + √(α ^ 2 + 2 * β * c)) / β) (𝓝[>] 0)
          (𝓝 ((α + α) / β)) := (hR.const_add α).div_const β
      rw [show (α + α) / β = 2 * α / β by ring] at hnum
      exact (Real.continuous_sqrt.tendsto _).comp hnum
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hR_eq : √(2 * c / β + α ^ 2 / β ^ 2) = √(α ^ 2 + 2 * β * c) / β := by
      have hid : 2 * c / β + α ^ 2 / β ^ 2 = (α ^ 2 + 2 * β * c) / β ^ 2 := by
        field_simp [hβ.ne']; ring
      rw [hid, Real.sqrt_div (by nlinarith [hc.le]), Real.sqrt_sq hβ.le]
    rw [brightOneAmp_def, hR_eq, ← add_div, add_comm]
  have hcn_u :
      Tendsto (fun c : ℝ ↦ jacobiCn (brightOneModulus α β c) (√α * (z - z0))) (𝓝[>] 0)
        (𝓝 ((Real.cosh (√α * (z - z0)))⁻¹)) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_jacobiCn_nhdsLT_one (√α * (z - z0))).comp hk
  have hcn_var :
      Tendsto (fun c : ℝ ↦
        jacobiCn (brightOneModulus α β c) (√(√(α ^ 2 + 2 * β * c)) * (z - z0))) (𝓝[>] 0)
        (𝓝 ((Real.cosh (√α * (z - z0)))⁻¹)) := by
    have hdiff_zero :
        Tendsto (fun c : ℝ ↦
          |jacobiCn (brightOneModulus α β c) (√(√(α ^ 2 + 2 * β * c)) * (z - z0)) -
            jacobiCn (brightOneModulus α β c) (√α * (z - z0))|)
          (𝓝[>] 0) (𝓝 0) := by
      have harg :
          Tendsto (fun c : ℝ ↦
            |√(√(α ^ 2 + 2 * β * c)) * (z - z0) - √α * (z - z0)|) (𝓝[>] 0) (𝓝 0) := by
        have hsub : Tendsto (fun c : ℝ ↦ √(√(α ^ 2 + 2 * β * c)) * (z - z0) - √α * (z - z0))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using (hw.mul_const (z - z0)).sub_const (√α * (z - z0))
        simpa using hsub.abs
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ harg
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact abs_jacobiCn_sub_le (brightOneModulus_sq_bounds hα hβ hc).2 _ _
    have hdiff :
        Tendsto (fun c : ℝ ↦
          jacobiCn (brightOneModulus α β c) (√(√(α ^ 2 + 2 * β * c)) * (z - z0)) -
            jacobiCn (brightOneModulus α β c) (√α * (z - z0)))
          (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_zero)
    simpa using hdiff.add hcn_u
  have hprod := hA.mul hcn_var
  rw [← singleBrightBreather_def α β z0 z] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [brightLatticeOne_def, brightOneFreq_eq hα hβ hc]

/-! ### Type-2 Bright Breather Lattice (`nd`, `-α² / (2 β) < c < 0`) -/

/-- Elliptic modulus `κ₂(α, β, c)` for the type-2 bright breather lattice:
`κ₂² = 2 √(α² / β² + 2 c / β) / (α / β + √(α² / β² + 2 c / β))`. -/
noncomputable def brightTwoModulus (α β c : ℝ) : ℝ :=
  √((2 * √(α ^ 2 / β ^ 2 + 2 * c / β)) / (α / β + √(α ^ 2 / β ^ 2 + 2 * c / β)))

theorem brightTwoModulus_def (α β c : ℝ) :
    brightTwoModulus α β c =
      √((2 * √(α ^ 2 / β ^ 2 + 2 * c / β)) /
        (α / β + √(α ^ 2 / β ^ 2 + 2 * c / β))) := by rfl

/-- Amplitude scale `A₂(α, β, c) = √(α / β - √(2 c / β + α² / β²))` of `\label{BB2}`. -/
noncomputable def brightTwoAmp (α β c : ℝ) : ℝ :=
  √(α / β - √(2 * c / β + α ^ 2 / β ^ 2))

theorem brightTwoAmp_def (α β c : ℝ) :
    brightTwoAmp α β c = √(α / β - √(2 * c / β + α ^ 2 / β ^ 2)) := by rfl

/-- Spatial period `L_b^(-) = √8 K(κ₂) (α + √(α² + 2 β c))^(-1/2)` of `\label{BB2}`. -/
noncomputable def brightTwoPeriod (α β c : ℝ) : ℝ :=
  √8 * legendreK (brightTwoModulus α β c) *
    (α + √(α ^ 2 + 2 * β * c)) ^ (-(1 : ℝ) / 2)

theorem brightTwoPeriod_def (α β c : ℝ) :
    brightTwoPeriod α β c =
      √8 * legendreK (brightTwoModulus α β c) *
        (α + √(α ^ 2 + 2 * β * c)) ^ (-(1 : ℝ) / 2) := by rfl

/-- Type-2 bright breather lattice solution:
`ψ_b^(-)(z) = A₂ / dn((2 K / L_b^(-)) (z - z₀), κ₂)`. -/
noncomputable def brightLatticeTwo (α β c z0 z : ℝ) : ℝ :=
  brightTwoAmp α β c *
    (jacobiDn (brightTwoModulus α β c)
      ((2 * legendreK (brightTwoModulus α β c) / brightTwoPeriod α β c) * (z - z0)))⁻¹

theorem brightLatticeTwo_def (α β c z0 z : ℝ) :
    brightLatticeTwo α β c z0 z =
      brightTwoAmp α β c *
        (jacobiDn (brightTwoModulus α β c)
          ((2 * legendreK (brightTwoModulus α β c) / brightTwoPeriod α β c) * (z - z0)))⁻¹ := by
  rfl

private lemma brightTwoRad_pos {α β c : ℝ} (hβ : 0 < β) (hc_lo : -(α ^ 2 / (2 * β)) < c) :
    0 < α ^ 2 + 2 * β * c := by
  have h := mul_lt_mul_of_pos_left hc_lo (mul_pos two_pos hβ)
  have heq : 2 * β * -(α ^ 2 / (2 * β)) = -(α ^ 2) := by field_simp [hβ.ne']
  linarith

private lemma brightTwoModulus_sq_eq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) :
    brightTwoModulus α β c ^ 2 =
      2 * √(α ^ 2 + 2 * β * c) / (α + √(α ^ 2 + 2 * β * c)) := by
  have hrad_pos : 0 < α ^ 2 + 2 * β * c := brightTwoRad_pos hβ hc_lo
  set R := √(α ^ 2 + 2 * β * c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hS : √(α ^ 2 / β ^ 2 + 2 * c / β) = R / β := by
    have hid : α ^ 2 / β ^ 2 + 2 * c / β = (α ^ 2 + 2 * β * c) / β ^ 2 := by
      field_simp [hβ.ne']
    rw [hid, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hβ.le]
  have hsimp :
      (2 * √(α ^ 2 / β ^ 2 + 2 * c / β)) / (α / β + √(α ^ 2 / β ^ 2 + 2 * c / β)) =
        2 * R / (α + R) := by
    rw [hS]; field_simp [hβ.ne']
  have hnonneg : 0 ≤ 2 * R / (α + R) := by positivity
  rw [brightTwoModulus_def, hsimp, Real.sq_sqrt hnonneg]

lemma brightTwoModulus_sq_bounds {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) :
    0 < brightTwoModulus α β c ^ 2 ∧ brightTwoModulus α β c ^ 2 < 1 := by
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  set R := √(α ^ 2 + 2 * β * c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_lt : R < α := by rw [Real.sqrt_lt' hα]; nlinarith
  rw [brightTwoModulus_sq_eq hα hβ hc_lo]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

lemma brightTwoAmp_sq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) :
    brightTwoAmp α β c ^ 2 = (α - √(α ^ 2 + 2 * β * c)) / β := by
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  set R := √(α ^ 2 + 2 * β * c)
  have hR_lt : R < α := by rw [Real.sqrt_lt' hα]; nlinarith
  have hS : √(2 * c / β + α ^ 2 / β ^ 2) = R / β := by
    have hid : 2 * c / β + α ^ 2 / β ^ 2 = (α ^ 2 + 2 * β * c) / β ^ 2 := by
      field_simp [hβ.ne']; ring
    rw [hid, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hβ.le]
  rw [brightTwoAmp_def, hS, ← sub_div]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hR_lt.le) hβ.le)

lemma brightTwoFreq_eq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) :
    2 * legendreK (brightTwoModulus α β c) / brightTwoPeriod α β c =
      √((α + √(α ^ 2 + 2 * β * c)) / 2) := by
  set κ := brightTwoModulus α β c
  set R := √(α ^ 2 + 2 * β * c)
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hk := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
  have hK : legendreK (brightTwoModulus α β c) ≠ 0 := (legendreK_pos hk).ne'
  have haR : 0 < α + R := by linarith
  have hrpow : (α + R) ^ (-(1 : ℝ) / 2) = (√(α + R))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg haR.le, ← Real.sqrt_eq_rpow]
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [brightTwoPeriod_def, hrpow, h8, Real.sqrt_div haR.le]
  have hsqrt_ne : √(α + R) ≠ 0 := (Real.sqrt_pos.mpr haR).ne'
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  dsimp only [κ]
  field_simp [hK, hsqrt_ne, h2_ne]

/-- Exact frequency-modulus equivalence in Sec. III (`DarkBreathers.tex:349`):
`(α + √(α² + 2 β c))^(1/2) / √2 = √(α / (2 - κ₂²))`. -/
theorem brightTwoFreq_eq_sqrt_div {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (_hc_hi : c < 0) :
    √((α + √(α ^ 2 + 2 * β * c)) / 2) = √(α / (2 - brightTwoModulus α β c ^ 2)) := by
  set R := √(α ^ 2 + 2 * β * c)
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hk2 := brightTwoModulus_sq_eq hα hβ hc_lo
  rw [hk2]
  congr 1
  field_simp [hα.ne', (by linarith : α + R ≠ 0)]
  ring

/-- The type-2 bright breather lattice solves `ψ'' - α ψ + β ψ³ = 0`, has
period `brightTwoPeriod α β c`, and has conserved first integral `c`. -/
theorem solvesDuffing_brightLatticeTwo {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) (z0 : ℝ) :
    SolvesDuffing α β (brightLatticeTwo α β c z0) := by
  set κ := brightTwoModulus α β c
  set A := brightTwoAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  set w := √((α + R) / 2)
  have hk : κ ^ 2 < 1 := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_lt : R < α := by rw [Real.sqrt_lt' hα]; nlinarith
  have hfn :
      brightLatticeTwo α β c z0 = fun z ↦ A * (jacobiDn κ (w * (z - z0)))⁻¹ := by
    ext z
    rw [brightLatticeTwo_def, brightTwoFreq_eq hα hβ hc_lo hc_hi]
  rw [hfn]
  have hw2 : w ^ 2 = (α + R) / 2 := Real.sq_sqrt (by positivity)
  have hk2 : κ ^ 2 = 2 * R / (α + R) := brightTwoModulus_sq_eq hα hβ hc_lo
  have hA2 : A ^ 2 = (α - R) / β := brightTwoAmp_sq hα hβ hc_lo hc_hi
  refine solvesDuffing_of_hasDerivAt
    (ψ' := fun z ↦
      A * κ ^ 2 * w * jacobiSn κ (w * (z - z0)) * jacobiCn κ (w * (z - z0)) /
        jacobiDn κ (w * (z - z0)) ^ 2)
    (fun z ↦ ?_) (fun z ↦ ?_)
  · set u := w * (z - z0)
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z :=
      (((hasDerivAt_id z).sub_const z0).const_mul w).congr_deriv (mul_one _)
    have hdn_pos : jacobiDn κ u ≠ 0 := (jacobiDn_pos hk u).ne'
    have hd := (((hasDerivAt_jacobiDn hk u).comp z hlin).inv hdn_pos).const_mul A
    refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦ by
      dsimp [Function.comp_def])).congr_deriv ?_
    dsimp [Function.comp_def, u]
    ring
  · set u := w * (z - z0)
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z :=
      (((hasDerivAt_id z).sub_const z0).const_mul w).congr_deriv (mul_one _)
    have hdn_ne : jacobiDn κ u ≠ 0 := (jacobiDn_pos hk u).ne'
    have hnum := (((hasDerivAt_jacobiSn hk u).comp z hlin).mul
      ((hasDerivAt_jacobiCn hk u).comp z hlin)).const_mul (A * κ ^ 2 * w)
    have hden := HasDerivAt.pow ((hasDerivAt_jacobiDn hk u).comp z hlin) 2
    have hdiv := hnum.div hden (pow_ne_zero 2 hdn_ne)
    refine (hdiv.congr_of_eventuallyEq (.of_forall fun t ↦ by
      simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_def]
      ring)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Function.comp_def, Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    have hpyth_dn : jacobiDn κ u ^ 2 = 1 - κ ^ 2 * jacobiSn κ u ^ 2 := jacobiDn_sq hk.le u
    have hpyth_sn : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
    have hc1 : w ^ 2 * (2 - κ ^ 2) = α := by
      rw [hw2, hk2]; field_simp [(by linarith : α + R ≠ 0)]; ring
    have hc2 : 2 * w ^ 2 * (1 - κ ^ 2) = β * A ^ 2 := by
      rw [hw2, hk2, hA2]; field_simp [(by linarith : α + R ≠ 0), hβ.ne']; ring
    have hpoly :
        (A * κ ^ 2 * w * ((jacobiCn κ u * jacobiDn κ u * w) * jacobiCn κ u +
            jacobiSn κ u * (-jacobiSn κ u * jacobiDn κ u * w)) * jacobiDn κ u ^ 2 -
          A * κ ^ 2 * w * (jacobiSn κ u * jacobiCn κ u) *
            (2 * jacobiDn κ u * (-κ ^ 2 * jacobiSn κ u * jacobiCn κ u * w))) /
          (jacobiDn κ u ^ 2) ^ 2 =
        (w ^ 2 * (2 - κ ^ 2)) * (A * (jacobiDn κ u)⁻¹) -
          (2 * w ^ 2 * (1 - κ ^ 2)) * A * (jacobiDn κ u)⁻¹ ^ 3 := by
      have hid1 :
          κ ^ 2 * (jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * jacobiDn κ u ^ 2 +
            2 * κ ^ 4 * jacobiSn κ u ^ 2 * jacobiCn κ u ^ 2 =
          (2 - κ ^ 2) * jacobiDn κ u ^ 2 - 2 * (1 - κ ^ 2) := by
        have hsn_expr : κ ^ 2 * jacobiSn κ u ^ 2 = 1 - jacobiDn κ u ^ 2 := by linarith
        have hcn_expr : κ ^ 2 * jacobiCn κ u ^ 2 = jacobiDn κ u ^ 2 - (1 - κ ^ 2) := by
          have : κ ^ 2 * (jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2) = κ ^ 2 := by rw [hpyth_sn, mul_one]
          linarith
        calc
          κ ^ 2 * (jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * jacobiDn κ u ^ 2 +
              2 * κ ^ 4 * jacobiSn κ u ^ 2 * jacobiCn κ u ^ 2
            = (κ ^ 2 * jacobiCn κ u ^ 2 - κ ^ 2 * jacobiSn κ u ^ 2) * jacobiDn κ u ^ 2 +
                2 * (κ ^ 2 * jacobiSn κ u ^ 2) * (κ ^ 2 * jacobiCn κ u ^ 2) := by ring
          _ = ((jacobiDn κ u ^ 2 - (1 - κ ^ 2)) - (1 - jacobiDn κ u ^ 2)) * jacobiDn κ u ^ 2 +
                2 * (1 - jacobiDn κ u ^ 2) * (jacobiDn κ u ^ 2 - (1 - κ ^ 2)) := by
              rw [hsn_expr, hcn_expr]
          _ = _ := by ring
      have hnum_eq :
          A * κ ^ 2 * w * ((jacobiCn κ u * jacobiDn κ u * w) * jacobiCn κ u +
              jacobiSn κ u * (-jacobiSn κ u * jacobiDn κ u * w)) * jacobiDn κ u ^ 2 -
            A * κ ^ 2 * w * (jacobiSn κ u * jacobiCn κ u) *
              (2 * jacobiDn κ u * (-κ ^ 2 * jacobiSn κ u * jacobiCn κ u * w)) =
          A * w ^ 2 * jacobiDn κ u *
            ((2 - κ ^ 2) * jacobiDn κ u ^ 2 - 2 * (1 - κ ^ 2)) := by
        calc
          _ = A * w ^ 2 * jacobiDn κ u *
                (κ ^ 2 * (jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * jacobiDn κ u ^ 2 +
                  2 * κ ^ 4 * jacobiSn κ u ^ 2 * jacobiCn κ u ^ 2) := by ring
          _ = _ := by rw [hid1]
      rw [hnum_eq]
      field_simp [hdn_ne]
    rw [show w * (z - z0) = u from rfl, hpoly, hc1, hc2]
    ring

theorem periodic_brightLatticeTwo {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) (z0 : ℝ) :
    Function.Periodic (brightLatticeTwo α β c z0) (brightTwoPeriod α β c) := by
  intro z
  have hk : brightTwoModulus α β c ^ 2 < 1 := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
  have hK : 0 < legendreK (brightTwoModulus α β c) := legendreK_pos hk
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have haR : 0 < α + √(α ^ 2 + 2 * β * c) := by positivity
  have hL : brightTwoPeriod α β c ≠ 0 := by
    rw [brightTwoPeriod_def]
    exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hK.ne')
      (Real.rpow_pos_of_pos haR _).ne'
  rw [brightLatticeTwo_def, brightLatticeTwo_def]
  have harg :
      (2 * legendreK (brightTwoModulus α β c) / brightTwoPeriod α β c) *
          (z + brightTwoPeriod α β c - z0) =
        (2 * legendreK (brightTwoModulus α β c) / brightTwoPeriod α β c) * (z - z0) +
          2 * legendreK (brightTwoModulus α β c) := by
    field_simp [hL]; ring
  rw [harg, jacobiDn_periodic hk]

theorem duffingFirstIntegral_brightLatticeTwo {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) (z0 z : ℝ) :
    duffingFirstIntegral α β (brightLatticeTwo α β c z0) z = c := by
  rw [duffingFirstIntegral_const (solvesDuffing_brightLatticeTwo hα hβ hc_lo hc_hi z0) z z0]
  set κ := brightTwoModulus α β c
  set A := brightTwoAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  set w := √((α + R) / 2)
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have hk : κ ^ 2 < 1 := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
  have hderiv0 : deriv (brightLatticeTwo α β c z0) z0 = 0 := by
    have hfn : brightLatticeTwo α β c z0 = fun t ↦ A * (jacobiDn κ (w * (t - z0)))⁻¹ := by
      ext t; rw [brightLatticeTwo_def, brightTwoFreq_eq hα hβ hc_lo hc_hi]
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z0 := by
      simpa using ((hasDerivAt_id z0).sub_const z0).const_mul w
    have hd := (((hasDerivAt_jacobiDn hk (w * (z0 - z0))).comp z0 hlin).inv
      (jacobiDn_pos hk _).ne').const_mul A
    have hd' : HasDerivAt (brightLatticeTwo α β c z0)
        (A * (-(-κ ^ 2 * jacobiSn κ (w * (z0 - z0)) * jacobiCn κ (w * (z0 - z0)) * w) /
          jacobiDn κ (w * (z0 - z0)) ^ 2)) z0 :=
      (hd.congr_of_eventuallyEq (.of_forall fun t ↦ by
        dsimp [Function.comp_def]; rw [hfn])).congr_deriv (by
        dsimp [Function.comp_def])
    rw [hd'.deriv]
    simp [sub_self, jacobiSn_zero]
  have hval0 : brightLatticeTwo α β c z0 z0 = A := by
    simp [brightLatticeTwo_def, A]
  rw [duffingFirstIntegral_def, hderiv0, hval0]
  have hA2 : A ^ 2 = (α - R) / β := brightTwoAmp_sq hα hβ hc_lo hc_hi
  have hR2 : R ^ 2 = α ^ 2 + 2 * β * c := Real.sq_sqrt hrad_pos.le
  calc
    0 ^ 2 - α * A ^ 2 + β / 2 * A ^ 4 = A ^ 2 * (β / 2 * A ^ 2 - α) := by ring
    _ = ((α - R) / β) * (β / 2 * ((α - R) / β) - α) := by rw [hA2]
    _ = (R ^ 2 - α ^ 2) / (2 * β) := by field_simp [hβ.ne']; ring
    _ = (2 * β * c) / (2 * β) := by rw [hR2]; ring
    _ = c := by field_simp [hβ.ne']

/-- Exact extrema ratio (`DarkBreathers.tex:347`, repaired):
`ψ_min / ψ_max = dn(K, κ₂) = √(1 - κ₂²)`, where `ψ_min` is attained at `z₀` and `ψ_max` at the
half-period `z₀ + L_b^(-) / 2`. -/
theorem brightLatticeTwo_min_div_max {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc_lo : -(α ^ 2 / (2 * β)) < c) (hc_hi : c < 0) (z0 : ℝ) :
    let ψmin := brightLatticeTwo α β c z0 z0
    let ψmax := brightLatticeTwo α β c z0 (z0 + brightTwoPeriod α β c / 2)
    ψmin / ψmax = jacobiDn (brightTwoModulus α β c) (legendreK (brightTwoModulus α β c)) ∧
      ψmin / ψmax = √(1 - brightTwoModulus α β c ^ 2) := by
  intro ψmin ψmax
  set κ := brightTwoModulus α β c
  set A := brightTwoAmp α β c
  have hk : κ ^ 2 < 1 := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
  have hK : 0 < legendreK κ := legendreK_pos hk
  have hrad_pos := brightTwoRad_pos hβ hc_lo
  have haR : 0 < α + √(α ^ 2 + 2 * β * c) := by positivity
  have hL : brightTwoPeriod α β c ≠ 0 := by
    rw [brightTwoPeriod_def]
    exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hK.ne')
      (Real.rpow_pos_of_pos haR _).ne'
  have hA_pos : 0 < A := by
    have hR_lt : √(α ^ 2 + 2 * β * c) < α := by rw [Real.sqrt_lt' hα]; nlinarith
    have hA2 : A ^ 2 = (α - √(α ^ 2 + 2 * β * c)) / β := brightTwoAmp_sq hα hβ hc_lo hc_hi
    have h0 : 0 ≤ A := Real.sqrt_nonneg _
    rcases h0.eq_or_lt with hzero | hpos
    · have : (α - √(α ^ 2 + 2 * β * c)) / β = 0 := by linarith [hzero ▸ hA2]
      have : α - √(α ^ 2 + 2 * β * c) = 0 := by
        exact (div_eq_zero_iff.mp this).resolve_right hβ.ne'
      linarith
    · exact hpos
  have hmin : ψmin = A := by simp [ψmin, brightLatticeTwo_def, A]
  have harg :
      (2 * legendreK κ / brightTwoPeriod α β c) * (z0 + brightTwoPeriod α β c / 2 - z0) =
        legendreK κ := by
    field_simp [hL]; ring
  have hmax : ψmax = A * (jacobiDn κ (legendreK κ))⁻¹ := by
    dsimp [ψmax]
    rw [brightLatticeTwo_def, harg]
  have hdn_pos : jacobiDn κ (legendreK κ) ≠ 0 := (jacobiDn_pos hk _).ne'
  have hrat : ψmin / ψmax = jacobiDn κ (legendreK κ) := by
    rw [hmin, hmax]
    field_simp [hA_pos.ne', hdn_pos]
  exact ⟨hrat, hrat.trans (jacobiDn_legendreK hk)⟩

/-- Uniform-in-modulus `1`-Lipschitz property of `jacobiDn k` when `k ^ 2 < 1`. -/
private lemma abs_jacobiDn_sub_le {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    |jacobiDn k u - jacobiDn k v| ≤ |u - v| := by
  have hlip : LipschitzWith 1 (jacobiDn k) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_jacobiDn hk t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_jacobiDn hk t).deriv]
    have hsn : |jacobiSn k t| ≤ 1 := by rw [jacobiSn_def]; exact abs_sin_le_one _
    have hcn : |jacobiCn k t| ≤ 1 := by rw [jacobiCn_def]; exact abs_cos_le_one _
    have hk2 : |k ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg k], hk.le⟩
    have hnorm : ‖-k ^ 2 * jacobiSn k t * jacobiCn k t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
      calc
        |k ^ 2| * |jacobiSn k t| * |jacobiCn k t|
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hk2 hsn (abs_nonneg _) zero_le_one)
              hcn (abs_nonneg _) (by positivity)
        _ = 1 := by ring
    exact_mod_cast hnorm
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hlip.dist_le_mul u v

/-- As `c → 0⁻` (`κ₂² → 1`), the type-2 bright breather lattice `ψ_b^(-)(z)` vanishes pointwise
at every fixed `z : ℝ`. -/
theorem tendsto_brightLatticeTwo_nhdsLT_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z0 z : ℝ) :
    Tendsto (fun c ↦ brightLatticeTwo α β c z0 z) (𝓝[<] 0) (𝓝 0) := by
  have hlo : -(α ^ 2 / (2 * β)) < 0 :=
    neg_lt_zero.mpr (div_pos (sq_pos_of_pos hα) (mul_pos two_pos hβ))
  have hev_dom : ∀ᶠ c in 𝓝[<] 0, -(α ^ 2 / (2 * β)) < c ∧ c < 0 :=
    eventually_and.mpr ⟨nhdsWithin_le_nhds (Ioi_mem_nhds hlo), self_mem_nhdsWithin⟩
  have hR : Tendsto (fun c : ℝ ↦ √(α ^ 2 + 2 * β * c)) (𝓝[<] 0) (𝓝 α) := by
    have hcont : Continuous fun c : ℝ ↦ √(α ^ 2 + 2 * β * c) := by fun_prop
    simpa [Real.sqrt_sq hα.le] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
  have hw : Tendsto (fun c : ℝ ↦ √((α + √(α ^ 2 + 2 * β * c)) / 2)) (𝓝[<] 0) (𝓝 √α) := by
    have h1 := ((hR.const_add α).div_const 2)
    rw [show (α + α) / 2 = α by ring] at h1
    exact (Real.continuous_sqrt.tendsto α).comp h1
  have hA : Tendsto (fun c : ℝ ↦ brightTwoAmp α β c) (𝓝[<] 0) (𝓝 0) := by
    have hsub : Tendsto (fun c : ℝ ↦ √((α - √(α ^ 2 + 2 * β * c)) / β)) (𝓝[<] 0) (𝓝 0) := by
      have h1 : Tendsto (fun c : ℝ ↦ (α - √(α ^ 2 + 2 * β * c)) / β) (𝓝[<] 0) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := α)).sub hR).div_const β
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    refine hsub.congr' ?_
    filter_upwards [hev_dom] with c ⟨hc_lo, hc_hi⟩
    have hrad_pos : 0 < α ^ 2 + 2 * β * c := by
      have h := mul_lt_mul_of_pos_left hc_lo (mul_pos two_pos hβ)
      have heq : 2 * β * -(α ^ 2 / (2 * β)) = -(α ^ 2) := by field_simp [hβ.ne']
      linarith
    have hS : √(2 * c / β + α ^ 2 / β ^ 2) = √(α ^ 2 + 2 * β * c) / β := by
      have hid : 2 * c / β + α ^ 2 / β ^ 2 = (α ^ 2 + 2 * β * c) / β ^ 2 := by
        field_simp [hβ.ne']; ring
      rw [hid, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hβ.le]
    rw [brightTwoAmp_def, hS, ← sub_div]
  have hk : Tendsto (fun c : ℝ ↦ brightTwoModulus α β c) (𝓝[<] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun c : ℝ ↦ brightTwoModulus α β c) 0 := by
        have hfn_m :
            (fun c : ℝ ↦ brightTwoModulus α β c) =
              fun c ↦ √((2 * √(α ^ 2 / β ^ 2 + 2 * c / β)) /
                (α / β + √(α ^ 2 / β ^ 2 + 2 * c / β))) :=
          funext fun c ↦ brightTwoModulus_def α β c
        rw [hfn_m]
        refine ContinuousAt.sqrt ?_
        have hdenom : α / β + √(α ^ 2 / β ^ 2 + 2 * 0 / β) ≠ 0 := by
          have : √(α ^ 2 / β ^ 2) = α / β := by
            rw [Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le, Real.sqrt_sq hβ.le]
          simp [this, (div_pos hα hβ).ne']
        exact (ContinuousAt.mul continuousAt_const
          ((continuousAt_const.add
            (continuousAt_const.mul continuousAt_id |>.div_const β)).sqrt)).div
          (continuousAt_const.add
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id |>.div_const β)).sqrt))
          hdenom
      have h0 : brightTwoModulus α β 0 = 1 := by
        have hS0 : √(α ^ 2 / β ^ 2) = α / β := by
          rw [Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le, Real.sqrt_sq hβ.le]
        simp [brightTwoModulus_def, hS0, two_mul, div_self (by positivity : α / β + α / β ≠ 0)]
      rw [← h0]
      exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    · filter_upwards [hev_dom] with c ⟨hc_lo, hc_hi⟩
      have hsq := (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hsq)
  have hdn_u :
      Tendsto (fun c : ℝ ↦ jacobiDn (brightTwoModulus α β c) (√α * (z - z0))) (𝓝[<] 0)
        (𝓝 (1 / Real.cosh (√α * (z - z0)))) :=
    (tendsto_jacobiDn_nhdsLT_one (√α * (z - z0))).comp hk
  have hdn_var :
      Tendsto (fun c : ℝ ↦
        jacobiDn (brightTwoModulus α β c) (√((α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)))
        (𝓝[<] 0) (𝓝 (1 / Real.cosh (√α * (z - z0)))) := by
    have hdiff_zero :
        Tendsto (fun c : ℝ ↦
          |jacobiDn (brightTwoModulus α β c) (√((α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)) -
            jacobiDn (brightTwoModulus α β c) (√α * (z - z0))|)
          (𝓝[<] 0) (𝓝 0) := by
      have harg :
          Tendsto (fun c : ℝ ↦
            |√((α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0) - √α * (z - z0)|) (𝓝[<] 0) (𝓝 0) := by
        have hsub : Tendsto (fun c : ℝ ↦
            √((α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0) - √α * (z - z0)) (𝓝[<] 0) (𝓝 0) := by
          simpa using (hw.mul_const (z - z0)).sub_const (√α * (z - z0))
        simpa using hsub.abs
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ harg
      filter_upwards [hev_dom] with c ⟨hc_lo, hc_hi⟩
      exact abs_jacobiDn_sub_le (brightTwoModulus_sq_bounds hα hβ hc_lo hc_hi).2 _ _
    have hdiff :
        Tendsto (fun c : ℝ ↦
          jacobiDn (brightTwoModulus α β c) (√((α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)) -
            jacobiDn (brightTwoModulus α β c) (√α * (z - z0)))
          (𝓝[<] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_zero)
    simpa using hdiff.add hdn_u
  have hinv := hdn_var.inv₀ (one_div_ne_zero (Real.cosh_pos _).ne')
  have hprod := hA.mul hinv
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_dom] with c ⟨hc_lo, hc_hi⟩
  rw [brightLatticeTwo_def, brightTwoFreq_eq hα hβ hc_lo hc_hi]

end Papers.arxiv_2112_04341
